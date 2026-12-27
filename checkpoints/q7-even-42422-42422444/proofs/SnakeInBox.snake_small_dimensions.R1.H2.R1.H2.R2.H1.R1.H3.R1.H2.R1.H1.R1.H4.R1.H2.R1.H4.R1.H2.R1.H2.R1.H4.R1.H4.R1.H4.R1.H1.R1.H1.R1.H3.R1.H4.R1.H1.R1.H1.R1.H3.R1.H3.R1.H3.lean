import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37090 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 7453223270889304653832) (lf 57349)) (node (lf 11476967587) (lf 8633941001194523066392) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8043744285419708792884) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 1026938371241181270) (lf 7449927719) (lf 7449927719))) (node (node (lf 352267) (lf 3473791) (lf 972881982512627724) (lf 352267)) (node (lf 1053937981793255562) (lf 981883680853491740) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62128917192783) (lf 9150548930943806783542) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090855) (lf 134702926200840) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403094675) (lf 1026919680415924276) (lf 7453250300183650320406) (lf 10403094675)) (node (lf 12953460881) (lf 1035945568885194780) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603593) (lf 131949851967546) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 1103472079396962336) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280490633) (lf 1080992560946429959) (lf 8191264186018032074788) (lf 119307280490633)) (node (lf 172627285393450) (lf 963864886713696300) (lf 172627285393450) (lf 172627285393450)) (node (lf 69825364451407) (lf 8486511190180933402696) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 134703329296452) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3473749) (lf 7453367386077380771848) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1035911484024717336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 1008905281033994292) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121098341) (lf 1035947769519194202) (lf 8121098341) (lf 8121098341))) (node (node (lf 139271) (lf 3892543499) (lf 7969687075554907602964) (lf 139271)) (node (lf 97318390243469) (lf 1035927976698888220) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 8855491097756464660534) (lf 16174948497) (lf 16174948497)) (node (lf 62129856716849) (lf 1103472078054785036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810731505810817156) (lf 105562444922938) (lf 7453205266386399789082) (lf 810731505810817156)) (node (lf 819754100241744018) (lf 123153758814236) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287234073) (lf 1053947873035190336) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105533) (lf 1130496975964553252) (lf 2105533) (lf 2105533))) (node (node (lf 14631002250) (lf 1053925882802176024) (lf 7453367404769078444074) (lf 14631002250)) (node (lf 21475368992) (lf 1116987274044571692) (lf 21475368992) (lf 21475368992)) (node (lf 6510338081) (lf 9150666034429723279432) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 1130534361507938372) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 6272559594774731063308) (lf 4630683653)) (node (lf 56628540137507) (lf 8486511163792654336024) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027415749) (lf 981884780365168694) (lf 14027415749) (lf 14027415749)) (node (lf 131407411962059) (lf 1117015861346893920) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 113261375783050) (lf 128649974218763) (lf 7453250299084138692628) (lf 113261375783050)) (node (lf 7449468971) (lf 900825483422728220) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1035937872303685690) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1103475377126588436) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 1026926277485690944) (lf 6493992592248802672672) (lf 118207768879251)) (node (lf 65424633159703) (lf 810742496564248620) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117012018962432152) (lf 9150593972437638709312) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162371) (lf 1103492970520854566) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 6715425574329711493144) (lf 909834889619652676) (lf 2080595991)) (node (lf 13624713411) (lf 1026919677798334516) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 1117012562409111636) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195179) (lf 6493884492663606050824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3391859) (lf 7969687071156861091852) (lf 1122313)) (node (lf 1450149) (lf 1116976278928293912) (lf 1450149) (lf 1450149)) (node (lf 7449731147) (lf 8265042165009354391606) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 9150666053121420951658) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 981879282806915079) (lf 8781623037976501747732) (lf 10805715081)) (node (lf 62126769446957) (lf 1053952271081603100) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 1117012562409111610) (lf 52232641470487) (lf 52232641470487)) (node (lf 2040053) (lf 138001461198870) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233365) (lf 136348770959444) (lf 1071961175657136160) (lf 48930482233365)) (node (lf 12282405017) (lf 8412580083304722071596) (lf 12282405017) (lf 12282405017)) (node (lf 1126020317460381850) (lf 981894675970031688) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227913) (lf 1103500667370799146) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919787536) (lf 8855256894083166552088) (lf 7969930299621600002122) (lf 87046201075363972919787536)) (node (lf 13490495621) (lf 8043681235024925491252) (lf 13490495621) (lf 13490495621)) (node (lf 15504007331) (lf 126452293746772) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7453160220494521352200) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3178821) (lf 6494019600652427411464) (lf 548869)) (node (lf 12013854883) (lf 900803493995544600) (lf 12013854883) (lf 12013854883)) (node (lf 4899512329) (lf 8855401024664405458996) (lf 4899512329) (lf 4899512329)) (node (lf 15504007335) (lf 1080981566769725526) (lf 15504007335) (lf 15504007335))) (node (node (lf 1400971) (lf 83564762955787) (lf 7969903243938975268876) (lf 1400971)) (node (lf 24741897609229) (lf 1053941275965161500) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 981884782781349942) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192058031) (lf 1103492968507588616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 98964502642699) (lf 909831588400414742) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 1008926169741606940) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 8043681241621995257920) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 1103478676466827296) (lf 2039929) (lf 2039929))) (node (node (lf 14563942553) (lf 774702701744455704) (lf 909831589474156582) (lf 14563942553)) (node (lf 1414162721943142426) (lf 981879285223211052) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424395685918) (lf 1008916276150272072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211543) (lf 134704134602832) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3408215) (lf 7674755336560062316552) (lf 1597587)) (node (lf 15369281699) (lf 83571340115992) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 1026919679543509044) (lf 1663051) (lf 1663051)) (node (lf 1621361844068073572) (lf 1080983765792981082) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 385035) (lf 5637373963) (lf 855771900062990356) (lf 385035)) (node (lf 130303739076749) (lf 100064014286876) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 1116992771602710582) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837104) (lf 1103478675124649996) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 98966046916740) (lf 119852807700491) (lf 7453250302382673575962) (lf 98966046916740)) (node (lf 1387137825643986964) (lf 1117018059967332380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509769) (lf 8043744292016778559552) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058959936815292) (lf 1103489671851704356) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 2214830107) (lf 6641602569237720039448) (lf 8781559999676346351658) (lf 2214830107)) (node (lf 12953575601) (lf 819754093865517108) (lf 12953575601) (lf 12953575601)) (node (lf 6510288977) (lf 1008923970718318676) (lf 6510288977) (lf 6510288977)) (node (lf 3244321) (lf 1130525565817438282) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 7453151215494289850380) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 8486529178191163850776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027366541) (lf 100064014319670) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023324234498218) (lf 1035953267077333092) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288473613) (lf 131950724382748) (lf 7969786154746709934100) (lf 3288473613)) (node (lf 12819243183) (lf 1008911876090232860) (lf 12819243183) (lf 12819243183)) (node (lf 5973385299) (lf 119852807913530) (lf 5973385299) (lf 5973385299)) (node (lf 2007219) (lf 1103496267847827476) (lf 2007219) (lf 2007219))) (node (node (lf 117657945956498) (lf 119856096297044) (lf 6494019613846566944800) (lf 117657945956498)) (node (lf 11437512780695877238806) (lf 8855247897879028072492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087627) (lf 8855464081656258527296) (lf 6376087627) (lf 6376087627)) (node (lf 3227907) (lf 1103503965637296166) (lf 3227907) (lf 3227907))) (node (node (lf 35736342749209) (lf 8043591147639215128600) (lf 972888582937837642) (lf 35736342749209)) (node (lf 1728707) (lf 98964502691892) (lf 1728707) (lf 1728707)) (node (lf 1153045214162190496) (lf 1053965465221333076) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326251) (lf 5903624711100845686792) (lf 3326251) (lf 3326251)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 7453205258689818394636) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 94563637493788) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 900819989488533558) (lf 1712335) (lf 1712335)) (node (lf 69826572574827) (lf 1103463281693196296) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027071633) (lf 1116987274916986924) (lf 7231844335302459260950) (lf 14027071633)) (node (lf 11216124835161333678096) (lf 117653516222492) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564384979) (lf 1080987063388209210) (lf 14564384979) (lf 14564384979)) (node (lf 8523817079) (lf 1103500666028621846) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573015638421454856) (lf 1008926172627337306) (lf 7969903254934091546656) (lf 10330573015638421454856)) (node (lf 1499289) (lf 8486403088396713525292) (lf 1499289) (lf 1499289)) (node (lf 794709) (lf 1053952271081701448) (lf 794709) (lf 794709)) (node (lf 3178765) (lf 138001461411888) (lf 3178765) (lf 3178765))) (node (node (lf 123156108083344) (lf 900803493190123544) (lf 8781623070961850581072) (lf 123156108083344)) (node (lf 14430052547) (lf 8855337974269622157364) (lf 14430052547) (lf 14430052547)) (node (lf 1876069) (lf 1117024657037197396) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7453178234893030866952) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 855780695350837256) (lf 286739)) (node (lf 1351717) (lf 8486403077401597247512) (lf 1351717) (lf 1351717)) (node (lf 5973286921) (lf 8486484157588052852788) (lf 5973286921) (lf 5973286921)) (node (lf 16577781927) (lf 8855446081551400173658) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 83572212531224) (lf 6493929535256949604372) (lf 9887580933094851559428)) (node (lf 1351106279510409228) (lf 100059450884124) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16174948559) (lf 8486529194683838267446) (lf 16174948559) (lf 16174948559)) (node (lf 1080995317913796782) (lf 1130522262853320712) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 100064886947894) (lf 7453367393773962166294) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1080983764853276700) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 8633977051981774651456) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410315284696) (lf 1130514567882424352) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 32437673631771) (lf 864774695634042904) (lf 7969903258232626429990) (lf 32437673631771)) (node (lf 106115691372719) (lf 1026915281496997932) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099727) (lf 9150611991234194735176) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326231) (lf 138003609010270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3178845) (lf 7969930263337716285448) (lf 872488965)) (node (lf 15369347237) (lf 8486466127796380549144) (lf 15369347237) (lf 15369347237)) (node (lf 12175328519692063694858) (lf 8855491096656953032756) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1925227) (lf 8855464099248444571744) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 119852807454731) (lf 7969714097152671875092) (lf 647215)) (node (lf 8707709976289488486540) (lf 117653516009500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 981890277923356730) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011597390000) (lf 1130514566540247052) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 30238650343447) (lf 125351036928011) (lf 882809990904578074) (lf 30238650343447)) (node (lf 12148170901) (lf 126452293746716) (lf 12148170901) (lf 12148170901)) (node (lf 119311441666201) (lf 8265123235300205346880) (lf 119311441666201) (lf 119311441666201)) (node (lf 210015244632158) (lf 1103512761596231716) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 18143888187405) (lf 774702704428941336) (lf 7453367408067613327408) (lf 18143888187405)) (node (lf 12953559201) (lf 8412535051706494795828) (lf 12953559201) (lf 12953559201)) (node (lf 123710025179345) (lf 1080981565829988436) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 1130534362313244752) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3457387) (lf 8781316788803793485836) (lf 13221601413)) (node (lf 15503646887) (lf 8855473066865280729112) (lf 15503646887) (lf 15503646887)) (node (lf 129756332376204) (lf 8265006136212335362102) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177963) (lf 9150666049822886068324) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957257) (lf 8455946251) (lf 972881983049498644) (lf 5435957257)) (node (lf 16040452267) (lf 1116998268757737500) (lf 16040452267) (lf 16040452267)) (node (lf 5973385237) (lf 131948912214074) (lf 5973385237) (lf 5973385237)) (node (lf 2023603) (lf 1130488178931875862) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 126450682986507) (lf 855780696961450016) (lf 1253401)) (node (lf 12819292311) (lf 819749695819005996) (lf 12819292311) (lf 12819292311)) (node (lf 52232909905947) (lf 9150620994035402981440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 1103478677137915946) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 8855247886883911794712) (lf 999913479236993104) (lf 53330676293661)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1035953265466703956) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 855765302187819016) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10268778629) (lf 3539321) (lf 7453232280287582666764) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 1035922479140667420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1026920777310175286) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324327) (lf 1130491476527284232) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 864790088797028363) (lf 6272631657866327261206) (lf 1543675923)) (node (lf 16174686383) (lf 126450682986524) (lf 16174686383) (lf 16174686383)) (node (lf 14564384919) (lf 1080989262411497530) (lf 14564384919) (lf 14564384919)) (node (lf 8523800679) (lf 1130491477735243802) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 1026943867054456839) (lf 7453277329477995986980) (lf 10268893333)) (node (lf 1482905) (lf 981879282807242796) (lf 1482905) (lf 1482905)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1130514568956166192) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 1080947480969297944) (lf 1335331) (lf 1335331)) (node (lf 15503909065) (lf 981883680853753908) (lf 15503909065) (lf 15503909065)) (node (lf 125909316706469) (lf 8855419057754612645974) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 6493974564656153624584) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 909831587460890632) (lf 1138821)) (node (lf 55528894341157) (lf 963853888913047576) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 8412724202890844700724) (lf 14564335817) (lf 14564335817)) (node (lf 6913040457) (lf 9150612001129799385178) (lf 6913040457) (lf 6913040457))) (node (node (lf 11611021453) (lf 98959536390151) (lf 7969669061156398088212) (lf 11611021453)) (node (lf 103915460059301) (lf 963870381587218460) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206729) (lf 1026920779055136822) (lf 15101206729) (lf 15101206729)) (node (lf 1076488969238724782) (lf 1130484879725854732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801155093) (lf 1026920777309929479) (lf 8781559988681230073878) (lf 46732801155093)) (node (lf 12148170915) (lf 1035951066443415580) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 981890277923520576) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056429) (lf 1130522264463933472) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 981868287690506264) (lf 7453277332776530870314) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 1035922480751755308) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269340878) (lf 1035937873914544200) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162395) (lf 1130514570298343492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 5682263784414951669772) (lf 1409392645)) (node (lf 125906229502117) (lf 8634058094784834912280) (lf 125906229502117) (lf 125906229502117)) (node (lf 15772246211) (lf 1116991672091082804) (lf 15772246211) (lf 15772246211)) (node (lf 1630363545429098538) (lf 1035951068054077536) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 125351036682251) (lf 7969732111551181389844) (lf 1695889)) (node (lf 3288719403) (lf 126450682773532) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 1116998268757737530) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 1103464382010146836) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 8456192011) (lf 7674728324857902694426) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 131949851967516) (lf 103915996881045) (lf 103915996881045)) (node (lf 136904298930329) (lf 981890280339488832) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248952545) (lf 1130500274633703462) (lf 17248952545) (lf 17248952545))) (node (node (lf 10477894764999764770828) (lf 8633850929201975492632) (lf 8781560002974881234992) (lf 10477894764999764770828)) (node (lf 1597507) (lf 819754096684089396) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1026940568519524436) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7453160222693544607756) (lf 7231862348606289805445)) (node (lf 1368229) (lf 9150638986443679940632) (lf 1368229) (lf 1368229)) (node (lf 5436465227) (lf 864791192469504054) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 9150639029324633423974) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940489) (lf 94561892663307) (lf 7674755343157132083220) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 981894675969933340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1080981565829988410) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 1130494776001740822) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768329) (lf 131948912214023) (lf 909831589071503392) (lf 18143619768329)) (node (lf 135802505322647) (lf 981879282807029804) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 9150666030031676768320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 1103492970789290026) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 7896026202248525037592) (lf 7674755369545411149892) (lf 53330676293649)) (node (lf 13490495683) (lf 9150449850652492824628) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 125352782102612) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 5903633718300100444168) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13490135177) (lf 3359103) (lf 8781415867995595816972) (lf 13490135177)) (node (lf 783720904639398026) (lf 864790088797028380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 1116992771199762486) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291503) (lf 1103475376321282056) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3422740499) (lf 981883680853491723) (lf 7453232285785140805654) (lf 3422740499)) (node (lf 16174686381) (lf 8456405020) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 1117019159478976570) (lf 14967038103) (lf 14967038103)) (node (lf 7986798647) (lf 138001461231642) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877015) (lf 1117015860944044043) (lf 1071961175925571620) (lf 14563877015)) (node (lf 16711688345) (lf 1116987273641623596) (lf 16711688345) (lf 16711688345)) (node (lf 69825498701911) (lf 963880279876485192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 1130522265537675312) (lf 3293455) (lf 3293455))) (node (node (lf 3422871587) (lf 7896071238244798824472) (lf 3422871587) (lf 3422871587)) (node (lf 126457663258818) (lf 1053941275965423668) (lf 126457663258818) (lf 126457663258818)) (node (lf 9003074083391570215076) (lf 9150593984532266614870) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 7674566185375712411656) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 7674584199774221926408) (lf 90117)) (node (lf 12013838499) (lf 8855301930079440338968) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 8265105214304626065460) (lf 5436416069) (lf 5436416069)) (node (lf 61029808365607) (lf 8855473100950141190230) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 614411) (lf 3506559) (lf 1071961174314958860) (lf 614411)) (node (lf 1417261) (lf 1008905279020367900) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771784) (lf 963870384271835190) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192090831) (lf 138001461084168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1035926879670681652) (lf 7969759134248457289750) (lf 12013707411)) (node (lf 16174817457) (lf 1080981565829988380) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882133) (lf 136347898544186) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 1103473178908606496) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1117021359777448042) (lf 7453250308979743342630) (lf 14563877013)) (node (lf 172627285393434) (lf 8412697176895033917484) (lf 172627285393434) (lf 172627285393434)) (node (lf 69825364418639) (lf 8634085142770878251080) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277077) (lf 138001864179780) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3490133) (lf 7674728314962298044424) (lf 1335435)) (node (lf 10773348927599370608644) (lf 1053925882802634776) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 119310502109321) (lf 8486529193584326639668) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584129097) (lf 8855491117547673960538) (lf 7584129097) (lf 7584129097))) (node (node (lf 253969) (lf 9328607260) (lf 6051252713483388846100) (lf 253969)) (node (lf 103915728511117) (lf 1053942375476805660) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353737) (lf 9150639002936354357302) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 1103473177566429196) (lf 7583965233) (lf 7583965233))) (node (node (lf 83572884127876) (lf 109955995090951) (lf 7969714100451206758426) (lf 83572884127876)) (node (lf 1482805) (lf 1035953265466703900) (lf 1482805) (lf 1482805)) (node (lf 66526963769369) (lf 1080969471202066496) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007277) (lf 1103478676735262756) (lf 2007277) (lf 2007277))) (node (node (lf 119857170497674) (lf 1080947480969052184) (lf 7674755355251759988778) (lf 119857170497674)) (node (lf 175926222913568) (lf 819754092120686644) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018385) (lf 1080973870188331080) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 1103496271471706186) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 6493920523659648335884) (lf 4630814725)) (node (lf 56628540203047) (lf 8855446045267516456984) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027415693) (lf 1008906378532044854) (lf 14027415693) (lf 14027415693)) (node (lf 131407411765419) (lf 8634112179761805312100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 128652189450268) (lf 7969759133148945661972) (lf 1187857)) (node (lf 7449468967) (lf 105558753935388) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1080973869248479290) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 1103478675661520916) (lf 2056437) (lf 2056437))) (node (node (lf 118209782161559) (lf 109960491597896) (lf 7453223284083444187168) (lf 118209782161559)) (node (lf 1396146124410372118) (lf 7896017206044386557996) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1117015867454455960) (lf 1008911878103760960) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3187075) (lf 1130514568285077542) (lf 3187075) (lf 3187075))) (node (node (lf 6375596059) (lf 810731499703140376) (lf 972885284402954308) (lf 6375596059)) (node (lf 14161584323) (lf 1035926877187293236) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 119855223881812) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244331) (lf 7453115184498247565320) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3424627) (lf 6051252709085342334988) (lf 13745036271621)) (node (lf 1351817) (lf 810742494416699420) (lf 1351817) (lf 1351817)) (node (lf 7449862223) (lf 8412616117599299239990) (lf 7449862223) (lf 7449862223)) (node (lf 1941677) (lf 1117021358905032810) (lf 1941677) (lf 1941677))) (node (node (lf 11879456905) (lf 981879286095626284) (lf 7453178242589612261398) (lf 11879456905)) (node (lf 62126769446929) (lf 1080973869248479260) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856315822162) (lf 119855223881786) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2007269) (lf 1103489670912180246) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 8456405003) (lf 7453367399271520305184) (lf 48929945329673)) (node (lf 1581239) (lf 8855301941074556616748) (lf 1581239) (lf 1581239)) (node (lf 794715) (lf 1008916274136907848) (lf 794715) (lf 794715)) (node (lf 3260681) (lf 1130525563669954602) (lf 3260681) (lf 3260681))) (node (node (lf 123705863905425) (lf 9150404799263056248856) (lf 8191291228506517274698) (lf 123705863905425)) (node (lf 125907571875973) (lf 8265042163909842763828) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 1080992560946430036) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 7674521149379438624776) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 855777396815904776) (lf 286727)) (node (lf 15235080355) (lf 7896107267041817853976) (lf 15235080355) (lf 15235080355)) (node (lf 5973352521) (lf 963869284760207412) (lf 5973352521) (lf 5973352521)) (node (lf 16577847527) (lf 8412724223781565628506) (lf 16577847527) (lf 16577847527))) (node (node (lf 1663115) (lf 83572212072472) (lf 8191264172823892541452) (lf 1663115)) (node (lf 26941055082509) (lf 1080962874132037660) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 8412724203990356328502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407411994831) (lf 1130514566271811592) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 100059450884107) (lf 936853186164686870) (lf 14161207443)) (node (lf 1466419) (lf 1026940568519524380) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8265042170506912530496) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147481) (lf 1130500274231050272) (lf 8121147481) (lf 8121147481))) (node (node (lf 14563877001) (lf 810731499300290584) (lf 972881984257458214) (lf 14563877001)) (node (lf 12953559213) (lf 9150593961442522431532) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 8486529204579442917448) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 138002669486160) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3424599) (lf 7969903241739952013320) (lf 1597603)) (node (lf 125905692565667) (lf 8043744270026546003992) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 8855473082258443518004) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445350457416) (lf 1117012562812010586) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 647179) (lf 9328820252) (lf 7231844334202947633172) (lf 647179)) (node (lf 6936768500368374268044) (lf 105557411708956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855446076609906933904) (lf 900825483422728250) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367919390896) (lf 1130500272888872972) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 98966248267908) (lf 123151745236999) (lf 8781415875692177211418) (lf 98966248267908)) (node (lf 169328347742228) (lf 125352782102556) (lf 169328347742228) (lf 169328347742228)) (node (lf 136904298930391) (lf 8265105220901695832128) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563640414) (lf 1130514568150859812) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 6715389545532692463640) (lf 8191327239711350259754) (lf 15944730714125)) (node (lf 12953575585) (lf 7896026217641687826484) (lf 12953575585) (lf 12953575585)) (node (lf 6510288929) (lf 1026938369496236116) (lf 6510288929) (lf 6510288929)) (node (lf 3277089) (lf 1130534361910591562) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 7674512144379207122956) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 8855464059666025971736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15906513037) (lf 7379562420672666271798) (lf 15906513037) (lf 15906513037)) (node (lf 9224444023324234301610) (lf 8855491123045232099428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957261) (lf 136347495137287) (lf 882809990501924884) (lf 5435957261)) (node (lf 16040468655) (lf 1026926274868150300) (lf 16040468655) (lf 16040468655)) (node (lf 5704933445) (lf 123151745450042) (lf 5704933445) (lf 5704933445)) (node (lf 2056439) (lf 1103500665894404116) (lf 2056439) (lf 2056439))) (node (node (lf 963870386017198226) (lf 123154631229524) (lf 855777398426517536) (lf 963870386017198226)) (node (lf 1396180759362191382) (lf 9150395803058917769260) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6376087579) (lf 9150611986836148224064) (lf 6376087579) (lf 6376087579)) (node (lf 3252619) (lf 1130525563401519142) (lf 3252619) (lf 3252619))) (node (node (lf 18143888220177) (lf 8264952076524132401176) (lf 999910180702109770) (lf 18143888220177)) (node (lf 1859779) (lf 7379562419573154644020) (lf 1859779) (lf 1859779)) (node (lf 1859683) (lf 1080987063388209236) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 6051198663690790535176) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 7969714092754625363980) (lf 9740205138888510980100)) (node (lf 58827831877675) (lf 981879282806915100) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 963870381587464246) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 1103464381204840456) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14027202705) (lf 819754091852234763) (lf 7453205264187376533526) (lf 14027202705)) (node (lf 11216124835161333661712) (lf 119852807913500) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14967054551) (lf 1117015860944044090) (lf 14967054551) (lf 14967054551)) (node (lf 8121147495) (lf 1130522263792844822) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421438472) (lf 1053962168901124186) (lf 8781623044573571514400) (lf 10330573015638421438472)) (node (lf 2039991) (lf 8633977040986658373676) (lf 2039991) (lf 2039991)) (node (lf 794653) (lf 1080973869248577608) (lf 794653) (lf 794653)) (node (lf 3195149) (lf 1103489672657010736) (lf 3195149) (lf 3195149))) (node (node (lf 123158188531864) (lf 83568521330712) (lf 8781650096957661364312) (lf 123158188531864)) (node (lf 15503794371) (lf 9150485879449511854132) (lf 15503794371) (lf 15503794371)) (node (lf 6778806309) (lf 131949851967572) (lf 6778806309) (lf 6778806309)) (node (lf 3408183) (lf 7674539163777948139528) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 7453277314084833198088) (lf 548883)) (node (lf 29140078338083) (lf 8855337958876459368472) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 8855419039062914973748) (lf 14027399365) (lf 14027399365)) (node (lf 1108016365720846502) (lf 9150593986731289870426) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9887652990688889487364) (lf 1026904284635267083) (lf 855766402504769556) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 864791188308672540) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 8634103147273783115830) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855513644349823500462) (lf 1103512759717183496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 981884783653765174) (lf 7969876227838769135638) (lf 1220629)) (node (lf 3691405347) (lf 1117012562409111580) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332425) (lf 9150485886046581620800) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056427) (lf 1103496268653133856) (lf 2056427) (lf 2056427))) (node (node (lf 32437539397651) (lf 900803493189877784) (lf 8191264187117543702566) (lf 32437539397651)) (node (lf 105565935550638) (lf 8634112148975479734316) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708973774) (lf 1026930674659786824) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408153) (lf 134706147868782) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3293533) (lf 8191291192222633558024) (lf 1409359877)) (node (lf 12148056197) (lf 8855401009271242670104) (lf 12148056197) (lf 12148056197)) (node (lf 14698537163) (lf 9150639001836842729524) (lf 14698537163) (lf 14698537163)) (node (lf 61030076604459) (lf 9150612004428334268512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 119856096296988) (lf 8781370836397368541204) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 119852807700508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 1008911876090232890) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 1103496267310956556) (lf 974947) (lf 974947))) (node (node (lf 47832447000599) (lf 128649974464523) (lf 909831588668850202) (lf 47832447000599)) (node (lf 12685058213) (lf 1080992560946429980) (lf 12685058213) (lf 12685058213)) (node (lf 136903762043033) (lf 8412697187890150195264) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249018097) (lf 1130534359360454692) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830101) (lf 7895981166252251250712) (lf 7674755358550294872112) (lf 2214830101)) (node (lf 12953460897) (lf 8486322028001467220020) (lf 12953460897) (lf 12953460897)) (node (lf 141302345490649) (lf 1117010363385823316) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 1103503968992739416) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 6051207673089068548108) (lf 11074183301)) (node (lf 127005875298467) (lf 9150620972045170425880) (lf 127005875298467) (lf 127005875298467)) (node (lf 129755929673868) (lf 8412580088802280210486) (lf 129755929673868) (lf 129755929673868)) (node (lf 15906726117) (lf 1080989263351119972) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288604689) (lf 9329164316) (lf 1071961174851829780) (lf 3288604689)) (node (lf 12819226791) (lf 105561572507676) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 136347495596090) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 1130491477466808342) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768341) (lf 126453166162004) (lf 7453277327278972731424) (lf 18143619768341)) (node (lf 12282290327) (lf 8412535047308448284716) (lf 12282290327) (lf 12282290327)) (node (lf 52232909840411) (lf 1035933475868033088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 1130500274902138922) (lf 3318163) (lf 3318163))) (node (node (lf 35736342700049) (lf 9150395792063801491480) (lf 1071971073275052112) (lf 35736342700049)) (node (lf 55531042054213) (lf 8412580087702768582708) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 1053967664244621396) (lf 6913024067) (lf 6913024067)) (node (lf 3211569) (lf 7453151213295266594824) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 7969741114352389636108) (lf 13490004101)) (node (lf 90068884532267570048622602) (lf 1080958476085461020) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1035927976699134006) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 1103472077786349576) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812111379) (lf 98961684070411) (lf 6493992586751244533782) (lf 1812111379)) (node (lf 132504104607919) (lf 128649974677532) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038163) (lf 1117018059967332410) (lf 14967038163) (lf 14967038163)) (node (lf 8523800663) (lf 1130494776270176282) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954929289) (lf 1026943867054456843) (lf 7969786163542802956324) (lf 88520954929289)) (node (lf 2039989) (lf 1008900880974118956) (lf 2039989) (lf 2039989)) (node (lf 53332690034775) (lf 8412679177889687191624) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 1103496269726875696) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 1116976278525132824) (lf 2617548835) (lf 2617548835)) (node (lf 15503909059) (lf 1008905279020630068) (lf 15503909059) (lf 15503909059)) (node (lf 1099008066820260036) (lf 981902374967394390) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391803) (lf 855771899257683976) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 936853185225162760) (lf 1204357)) (node (lf 55528894275589) (lf 981868287690965016) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399305) (lf 8486511179185817124916) (lf 14027399305) (lf 14027399305)) (node (lf 8121098343) (lf 1026940570264436826) (lf 8121098343) (lf 8121098343))) (node (node (lf 11610988677) (lf 98959536390155) (lf 8781325800401094754324) (lf 11610988677)) (node (lf 95119232770189) (lf 981884780365135900) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 8855473083357955145782) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 1103466580496564236) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 1026920777309929483) (lf 8191327228716233981974) (lf 46732801187861)) (node (lf 12148170899) (lf 1053965465221333020) (lf 12148170899) (lf 12148170899)) (node (lf 48933972287513) (lf 1008911876090396736) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056381) (lf 1130534359092019232) (lf 2056381) (lf 2056381))) (node (node (lf 85232590831888008332066826) (lf 1008889885857382424) (lf 909831589742592042) (lf 85232590831888008332066826)) (node (lf 12819284142) (lf 8855491092258906521644) (lf 12819284142) (lf 12819284142)) (node (lf 122610177982670) (lf 8855491107652069310536) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195163) (lf 1103496271069052996) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 5903624713299868942348) (lf 2483134469)) (node (lf 125905692565637) (lf 8855419023669752184856) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772377291) (lf 900819985864540214) (lf 15772377291) (lf 15772377291)) (node (lf 1630363545428901930) (lf 9150639026026098540640) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 125353654517788) (lf 855775198597922836) (lf 1433739)) (node (lf 3288719399) (lf 131948912001052) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 105561572507706) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 1103469879568367636) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 105558753935371) (lf 7674755346455666966554) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 136347898544156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117015867454570696) (lf 8412724209487914467392) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248952513) (lf 134702926446630) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214846491) (lf 8855211858086892765208) (lf 7969930285327948841008) (lf 2214846491)) (node (lf 5033730115) (lf 900818886352912436) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 1035947767908483156) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 5460866824533992112136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3342703) (lf 7969669056758351577100) (lf 73735)) (node (lf 1450151) (lf 1053925884144992280) (lf 1450151) (lf 1450151)) (node (lf 6376005711) (lf 900819986669961270) (lf 6376005711) (lf 6376005711)) (node (lf 1974509) (lf 9150666050922397696102) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 900814488306286599) (lf 7969903248337021779988) (lf 10805715085)) (node (lf 1450033) (lf 1008916274136809500) (lf 1450033) (lf 1450033)) (node (lf 52232775721043) (lf 1008926169741606970) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859763) (lf 1130496975025029142) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 131948912214027) (lf 936853186835775520) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 1026915279751823404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 1080969472141819968) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3383707) (lf 1130514568553513002) (lf 3383707) (lf 3383707))) (node (node (lf 87045020344130017658339344) (lf 8264961083723387158552) (lf 7969930296323065118788) (lf 87045020344130017658339344)) (node (lf 125907571876035) (lf 864790092957876276) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 1053968763756265556) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 6051207670890045292552) (lf 3326257) (lf 3326257)))) (node (node (node (lf 900803498022609028) (lf 3383707) (lf 7453277316283856453644) (lf 900803498022609028)) (node (lf 8633859947400709554314) (lf 900818886352863260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 100064014532662) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834670) (lf 1130496974085505032) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5570224147) (lf 981883684142137396) (lf 7969741119849947774998) (lf 5570224147)) (node (lf 106114751766673) (lf 981902372551442460) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002144061571222) (lf 126452293746746) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 1103489671180615706) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954912905) (lf 1080989262411497479) (lf 7453367401470543560740) (lf 88520954912905)) (node (lf 2039961) (lf 94566456393772) (lf 2039961) (lf 2039961)) (node (lf 69825498701903) (lf 8486484168583169130568) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 1130525564072607792) (lf 3326223) (lf 3326223))) (node (node (lf 6644097059) (lf 8265006119719660945432) (lf 6644097059) (lf 6644097059)) (node (lf 126458200129730) (lf 1080962874132299828) (lf 126458200129730) (lf 126458200129730)) (node (lf 1099008066820014244) (lf 1008923972731666518) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 7969714090555602108424) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 7969732104954111623176) (lf 155653)) (node (lf 15235063971) (lf 9150449835259330035736) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 8412679166894570913844) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911075) (lf 1035945570495938646) (lf 16040911075) (lf 16040911075))) (node (node (lf 1155211) (lf 3539327) (lf 7453367388276404027404) (lf 1155211)) (node (lf 26941055131685) (lf 1026919677798285340) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 8265123229802647207990) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507192090799) (lf 1103489669972656136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 1080962874132037643) (lf 7453277321781414592534) (lf 14161191059)) (node (lf 16174686353) (lf 1117010363385823260) (lf 16174686353) (lf 16174686353)) (node (lf 48934106603545) (lf 900825484228100160) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 1130494776672829472) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 1117024658312331376) (lf 7969759143044550311974) (lf 10805780617)) (node (lf 172627285327898) (lf 8634058105779951190060) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825364418591) (lf 8855446071655795523656) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326229) (lf 134703731949642) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3539285) (lf 7969876220142187741192) (lf 1597579)) (node (lf 11611185315) (lf 1080947480969510936) (lf 11611185315) (lf 11611185315)) (node (lf 119311039013001) (lf 8855464075059188760628) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121000009) (lf 1053962168028708954) (lf 8121000009) (lf 8121000009))) (node (node (lf 385041) (lf 105557411463179) (lf 6272613642368306118676) (lf 385041)) (node (lf 130304007577741) (lf 1080963973643681820) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 9150666024534118629430) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 1103475376589717516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966248267922) (lf 5637619723) (lf 7453223280784909303834) (lf 98966248267922)) (node (lf 169328347856932) (lf 1053967664244621340) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426767385) (lf 1116998268757901376) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007229) (lf 1130500274499485732) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 1116976278524887064) (lf 7969903260431649685546) (lf 18143888236565)) (node (lf 106115691421873) (lf 7084369478396991160372) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018337) (lf 1117002667207360584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 1130517869235929162) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 855765302456254476) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 9150593950447406153752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15906463941) (lf 1026920777309962294) (lf 15906463941) (lf 15906463941)) (node (lf 129207851638955) (lf 8855473108646722584676) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1140957193) (lf 131948911755271) (lf 855780696156143636) (lf 1140957193)) (node (lf 11879702699) (lf 963875879145439260) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1117002666804314170) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 134702926299156) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 117653516222471) (lf 7969732118148251156512) (lf 118209782145171)) (node (lf 1396180759362289702) (lf 8412526040109193527340) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1794139) (lf 8486529200181396406336) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1103496269055787046) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 7379508360984463310872) (lf 1071964476205285444) (lf 6375596055)) (node (lf 15235326147) (lf 1080962874132086836) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564909216) (lf 1026943867054456916) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260715) (lf 7969624018563054534664) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3539315) (lf 6493974566855176880140) (lf 40133852274697)) (node (lf 1450121) (lf 819749693805658140) (lf 1450121) (lf 1450121)) (node (lf 12322920488879407095882) (lf 8633977046484216512566) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1957999) (lf 1117024657439916144) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 7969687076654419230742) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 1117002666804314140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1026943867054456890) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 1130514567211335702) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233353) (lf 9329164372) (lf 7969876233336327274528) (lf 48930482233353)) (node (lf 12953510041) (lf 9150449846254446313516) (lf 12953510041) (lf 12953510041)) (node (lf 745557) (lf 1026930672914825288) (lf 745557) (lf 745557)) (node (lf 3293449) (lf 1103512761998884906) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454617) (lf 819738703521300504) (lf 8191327257303536304202) (lf 123708011454617)) (node (lf 15369543813) (lf 8412616116499787612212) (lf 15369543813) (lf 15369543813)) (node (lf 15772442787) (lf 1117021358502264916) (lf 15772442787) (lf 15772442787)) (node (lf 3506485) (lf 7969669054559328321544) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7453250292487068925960) (lf 155659)) (node (lf 12013887651) (lf 8265042148516679974936) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852041) (lf 8265123228703135580212) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805726941351) (lf 8486511200076538052698) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155085) (lf 810731505138958360) (lf 8191327223218675843084) (lf 1155085)) (node (lf 1351106279510458380) (lf 1116991671687872540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716473473078722576) (lf 9150593966940080570422) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 131407411994799) (lf 1103496267042521096) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 100064886734902) (lf 972881983183716374) (lf 12013756563)) (node (lf 3691421747) (lf 1035947767908483100) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 8412616123096857378880) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307161176) (lf 138001461280800) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7969714099905612644488) (lf 819738698689249304) (lf 7453367402570055188518) (lf 7969714099905612644488)) (node (lf 12685058221) (lf 8855464070661142249516) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195727) (lf 8634103157169387765832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 134704671473752) (lf 3277079) (lf 3277079)))) (node (node (node (lf 873787397950750852) (lf 3490135) (lf 8191264170624869285896) (lf 873787397950750852)) (node (lf 12148121765) (lf 8265105198911463276568) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 9150620987438333214772) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621361844068073544) (lf 8486529217773582450784) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 385055) (lf 117653515763723) (lf 7453205263087864905748) (lf 385055)) (node (lf 8707709976289488486564) (lf 109955995090972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 105558753935418) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 138001461116940) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 123151745237003) (lf 7453277323980437848090) (lf 1237015)) (node (lf 12685058227) (lf 1080990361923141660) (lf 12685058227) (lf 12685058227)) (node (lf 123709622509721) (lf 9150548936441364922432) (lf 123709622509721) (lf 123709622509721)) (node (lf 210015244697710) (lf 1103496268921569316) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1946378261) (lf 7084324427007554584600) (lf 909831590145245232) (lf 1946378261)) (node (lf 106115691323553) (lf 8043600170231632674868) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510223393) (lf 1035945568885194836) (lf 6510223393) (lf 6510223393)) (node (lf 3178789) (lf 1103500669920936016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3391851) (lf 7969660049559096819724) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 9150611964845915668504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756332376260) (lf 864791189650931766) (lf 129756332376260) (lf 129756332376260)) (node (lf 9224435015574619766954) (lf 9150639028225121796196) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 2214731785) (lf 136347495137291) (lf 909831588266197012) (lf 2214731785)) (node (lf 11745452199) (lf 1035933474257109020) (lf 11745452199) (lf 11745452199)) (node (lf 5704933397) (lf 125351037141050) (lf 5704933397) (lf 5704933397)) (node (lf 2023651) (lf 1103512760522489876) (lf 2023651) (lf 2023651))) (node (node (lf 117659959230615) (lf 125351037141003) (lf 7453250305681208459296) (lf 117659959230615)) (node (lf 12282388631) (lf 810742499382820908) (lf 12282388631) (lf 12282388631)) (node (lf 6107586635) (lf 1026926276613275712) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 1103512761730449446) (lf 3260675) (lf 3260675))) (node (node (lf 35736342732825) (lf 8412526029114077249560) (lf 1071967774740168778) (lf 35736342732825)) (node (lf 14161633475) (lf 864790090139303988) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1117015860944044116) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 6272559592575707807752) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 7453223273088327909388) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 1008900880973791260) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 981884780365381686) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897103) (lf 1130485978969063432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7674638256168252833928) (lf 98959939239947) (lf 7969714098252183502870) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 123151745450012) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 123153758814266) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 1130534358420930582) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954929301) (lf 1117012563684425818) (lf 7453232293481722200100) (lf 88520954929301)) (node (lf 16711606425) (lf 900814491930394668) (lf 16711606425) (lf 16711606425)) (node (lf 696349) (lf 1117002666804412488) (lf 696349) (lf 696349)) (node (lf 3244301) (lf 1130511270421233712) (lf 3244301) (lf 3244301))) (node (node (lf 123158188531856) (lf 1008889885857628184) (lf 123158188531856) (lf 123158188531856)) (node (lf 14430101705) (lf 900818889976905780) (lf 14430101705) (lf 14430101705)) (node (lf 6778560549) (lf 136347898544212) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 6051252706886319079432) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3440975) (lf 7969786148149640167432) (lf 548899)) (node (lf 55528894275619) (lf 9150485864056349065240) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564270277) (lf 9150566944242804670516) (lf 14564270277) (lf 14564270277)) (node (lf 7584145509) (lf 1008926171754922074) (lf 7584145509) (lf 7584145509))) (node (node (lf 9887652997286160605194) (lf 94560953008139) (lf 7453160227091591118868) (lf 9887652997286160605194)) (node (lf 103915728511147) (lf 900819985864507420) (lf 103915728511147) (lf 103915728511147)) (node (lf 132505178595529) (lf 8855464076158700388406) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913600174) (lf 1130534357481406472) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 29139004497941) (lf 1008906378532012039) (lf 7674755344256643710998) (lf 29139004497941)) (node (lf 3691405331) (lf 119855223881756) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769429) (lf 900825487046672448) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 1130517866417356832) (lf 2056411) (lf 2056411))) (node (node (lf 50031738724379) (lf 83568521084952) (lf 8781559997477323096102) (lf 50031738724379)) (node (lf 12886466742) (lf 8855473077860397006892) (lf 12886466742) (lf 12886466742)) (node (lf 123160269373654) (lf 8855473093253559795784) (lf 123160269373654) (lf 123160269373654)) (node (lf 3424537) (lf 138004682752110) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 8191327221019652587528) (lf 2483101701)) (node (lf 15369412773) (lf 9150548914451132366872) (lf 15369412773) (lf 15369412773)) (node (lf 15772278987) (lf 9150666023434607001652) (lf 15772278987) (lf 15772278987)) (node (lf 58830516477995) (lf 1026943868799320160) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 123151744991243) (lf 855774099086278676) (lf 1187979)) (node (lf 8707709976289488437388) (lf 123151745237020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1026926274868150330) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1130517865075179532) (lf 974931) (lf 974931))) (node (node (lf 47832447049751) (lf 131948912001035) (lf 972881983452151834) (lf 47832447049751)) (node (lf 12685058197) (lf 1117021358502264860) (lf 12685058197) (lf 12685058197)) (node (lf 136904298930377) (lf 8486484164185122619456) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018081) (lf 1130496976098770982) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830093) (lf 8043555118842196099096) (lf 7969903263730184568880) (lf 2214830093)) (node (lf 17248559265) (lf 8855256909476329340980) (lf 17248559265) (lf 17248559265)) (node (lf 123710025179297) (lf 117656200593492) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 1103512765085892696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 6272568601973985820684) (lf 13221666949)) (node (lf 1035927981531652258) (lf 1035911485635477528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129756332327052) (lf 8855301946572114755638) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941739) (lf 1117018060370149476) (lf 1941739) (lf 1941739))) (node (node (lf 5436088337) (lf 810742494416699403) (lf 7453367392674450538516) (lf 5436088337)) (node (lf 16040452263) (lf 109956800512028) (lf 16040452263) (lf 16040452263)) (node (lf 5704818709) (lf 8456405050) (lf 5704818709) (lf 5704818709)) (node (lf 2056403) (lf 1103472078725873686) (lf 2056403) (lf 2056403))) (node (node (lf 13745439023113) (lf 128649974677515) (lf 7969786161343779700768) (lf 13745439023113)) (node (lf 16577388695) (lf 8855256905078282829868) (lf 16577388695) (lf 16577388695)) (node (lf 122610245066955) (lf 8855491103254022799424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 138001461362730) (lf 3416479) (lf 3416479))) (node (node (lf 53328528744465) (lf 810731504266543128) (lf 999917877283504216) (lf 53328528744465)) (node (lf 11953940559313576148996) (lf 8486367063997741006900) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023779) (lf 1080989262411497556) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 7674512142180183867400) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10268844169) (lf 3219847) (lf 7453250294686092181516) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 1116987273641295900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 1053942375477051446) (lf 1827023) (lf 1827023)) (node (lf 69826438324271) (lf 1103473177297993736) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570207763) (lf 98965375320116) (lf 7453223278585886048278) (lf 5570207763)) (node (lf 12953460909) (lf 131948912214044) (lf 12953460909) (lf 12953460909)) (node (lf 14430134423) (lf 125352782102586) (lf 14430134423) (lf 14430134423)) (node (lf 8523800631) (lf 1130496975293464602) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1080987063388209163) (lf 909831589339938852) (lf 10805780631)) (node (lf 1581209) (lf 1035922479140995116) (lf 1581209) (lf 1581209)) (node (lf 53332690034767) (lf 8634040106774604464200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 1130517867491098672) (lf 3244303) (lf 3244303))) (node (node (lf 2885984291) (lf 7379562404179991855128) (lf 2885984291) (lf 2885984291)) (node (lf 15503909071) (lf 1026919677798547508) (lf 15503909071) (lf 15503909071)) (node (lf 1099008066820260004) (lf 8412724221582542372950) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440955) (lf 7231844327605877866504) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 972881982244192264) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1008889885857841176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270217) (lf 8855446060660679245876) (lf 14564270217) (lf 14564270217)) (node (lf 7584145481) (lf 8634112174264247173210) (lf 7584145481) (lf 7584145481))) (node (node (lf 774698310208405636) (lf 98965375057948) (lf 855768601528057876) (lf 774698310208405636)) (node (lf 103915460059277) (lf 1008906378532012060) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399313) (lf 9150620988537844842550) (lf 14027399313) (lf 14027399313)) (node (lf 7584211025) (lf 1103469879031496716) (lf 7584211025) (lf 7584211025))) (node (node (lf 83417800140907063963435012) (lf 1080963973643681803) (lf 8781623039076013375510) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 1080987063388209180) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 1026926274868314176) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105589) (lf 1130494776941264932) (lf 2105589) (lf 2105589))) (node (node (lf 10403070090) (lf 1026904284635299864) (lf 972881984525893674) (lf 10403070090)) (node (lf 1581121) (lf 9150666019036560490540) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9150639012831959007304) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 1103500669115629636) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 6051198665889813790732) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 981868290106933272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314768067) (lf 100061195747382) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 9150666047623862812768) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 126450682527755) (lf 7453232284685629177876) (lf 1695883)) (node (lf 7449485359) (lf 136347495383068) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 109956800512058) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1103472078591655956) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 981890281211904064) (lf 7969903251635556663322) (lf 84023517546408279848181766)) (node (lf 1499191) (lf 6715425585324827770924) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 8486511185782886891584) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248821441) (lf 138001461329958) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 9150359763266782461976) (lf 8191327243009885143088) (lf 2214846487)) (node (lf 5570650179) (lf 98961684119604) (lf 5570650179) (lf 5570650179)) (node (lf 141302345441441) (lf 1053962166686400596) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326247) (lf 6051162634893771505672) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3482023) (lf 855768600991186956) (lf 188423)) (node (lf 11879637129) (lf 9150666008041444212760) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 7896107283534492270646) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 1080990362862747750) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456909) (lf 94563637493771) (lf 8781559987581718446100) (lf 11879456909)) (node (lf 35737416622125) (lf 1026930672914726940) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106587159) (lf 1035947767908483130) (lf 48934106587159) (lf 48934106587159)) (node (lf 1728691) (lf 1103478675795738646) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346057) (lf 131950724382804) (lf 972881983854805024) (lf 48929945346057)) (node (lf 12953510069) (lf 7379562415175108132908) (lf 12953510069) (lf 12953510069)) (node (lf 1126021967331868826) (lf 1116998269160849472) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178761) (lf 1103496269324222506) (lf 3178761) (lf 3178761))) (node (node (lf 87046200935750735069642768) (lf 8412535036313332006936) (lf 8191291225207982391364) (lf 87046200935750735069642768)) (node (lf 15369543875) (lf 900818887158333492) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 1080990361923141716) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 6272568599774962565128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106507) (lf 3408255) (lf 7969786150348663422988) (lf 106507)) (node (lf 1053937981860438154) (lf 98961684070428) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 53331750412361) (lf 8412679167994082541622) (lf 53331750412361) (lf 53331750412361)) (node (lf 110620845065368920025317422) (lf 1103478674856214536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570256915) (lf 1026919677798285319) (lf 6494019608349008805910) (lf 5570256915)) (node (lf 132504104607917) (lf 1008923970718318620) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 1080992560946430010) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 1130514567479771162) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 1080989262411497483) (lf 7674755351953225105444) (lf 10805780629)) (node (lf 1116998272919437464) (lf 8486466138791496826924) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 69825498701855) (lf 981894678385999944) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178773) (lf 1103512762401538096) (lf 3178773) (lf 3178773))) (node (node (lf 6644129827) (lf 8412580072309605793816) (lf 6644129827) (lf 6644129827)) (node (lf 126458200178888) (lf 1116991671688134708) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892455) (lf 8855464093750886432854) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 6272631650169745866760) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7453232278088559411208) (lf 286725)) (node (lf 11476983971) (lf 864774699795087384) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 8486466143189543338036) (lf 5973286981) (lf 5973286981)) (node (lf 131407143526567) (lf 9150666042126304673878) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 83564762955783) (lf 7674755338759085572108) (lf 1269899)) (node (lf 26941055131661) (lf 1035926877187244060) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540187664) (lf 9150566945342316298294) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192058063) (lf 1130511267736879112) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403111059) (lf 1116991672963498036) (lf 7969786155846221561878) (lf 10403111059)) (node (lf 132504104607889) (lf 117656200593436) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287348809) (lf 7896107289032050409536) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 1130496975696117792) (lf 16577650871) (lf 16577650871))) (node (node (lf 119307817394313) (lf 136348771008632) (lf 7453277330577507614758) (lf 119307817394313)) (node (lf 1414162721943142426) (lf 9150566939844758159404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 9150593976835685220424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 138002266832970) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3359063) (lf 8191237149027105013768) (lf 1335443)) (node (lf 12148056227) (lf 1116976278525345816) (lf 12148056227) (lf 12148056227)) (node (lf 972891882211803272) (lf 9150611980239078457396) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121098313) (lf 9150666044325327929434) (lf 8121098313) (lf 8121098313))) (node (node (lf 647185) (lf 109960491499548) (lf 6493974571253223391252) (lf 647185)) (node (lf 103915460010125) (lf 1116992771199516700) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178546321) (lf 1080963974583681078) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731837136) (lf 1130496974353940492) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 810731505810817156) (lf 9328820282) (lf 7453232287984164061210) (lf 810731505810817156)) (node (lf 169328347856916) (lf 1080989262411497500) (lf 169328347856916) (lf 169328347856916)) (node (lf 103972048137830297449857048) (lf 105561572671552) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1941693) (lf 138001461313572) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236557) (lf 83571339657240) (lf 8191264189316566958122) (lf 18143888236557)) (node (lf 106115691421857) (lf 7379517383576880857140) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 981902372551442516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 1103500669518282826) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 7231790286609372577804) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 1008889887871205400) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713357) (lf 1080963973643714614) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234498250) (lf 9150621013826612281444) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 2214731789) (lf 131948911755275) (lf 7453277320681902964756) (lf 2214731789)) (node (lf 11879702695) (lf 981890277923356700) (lf 11879702695) (lf 11879702695)) (node (lf 981902380672499858) (lf 117653516222522) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 1103489670777962516) (lf 2007251) (lf 2007251))) (node (node (lf 100065759912082) (lf 119852807913483) (lf 7453232291282698944544) (lf 100065759912082)) (node (lf 1396180759362289686) (lf 8486313016404165951532) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6376087635) (lf 8634103152771341254720) (lf 6376087635) (lf 6376087635)) (node (lf 3219847) (lf 1103500667102363686) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 810731501447970840) (lf 936859785918808138) (lf 1318945)) (node (lf 1663171) (lf 1116991671687921716) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 1035951066443415636) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309867) (lf 5534689829625983565832) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 855771899526119436) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 900814488306286620) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027448523) (lf 9150485880549023481910) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 1103458883646619656) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 1080958476085460999) (lf 6493974572352735019030) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 109959619084316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557713788950) (lf 1035951066443415610) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 1103496267982045206) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454868) (lf 1026938369496236043) (lf 7674755349754201849888) (lf 10330573015638421454868)) (node (lf 16711688375) (lf 900814489111822380) (lf 16711688375) (lf 16711688375)) (node (lf 745501) (lf 1035937872303784008) (lf 745501) (lf 745501)) (node (lf 3326217) (lf 1130534359763107882) (lf 3326217) (lf 3326217))) (node (node (lf 105563922038928) (lf 864774695634288664) (lf 8781623067663315697738) (lf 105563922038928)) (node (lf 1026930679425286276) (lf 8486403092794760036404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8634112179769926238370) (lf 128651317035092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 7231817306008113594376) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3162443) (lf 7969759126551875895304) (lf 286731)) (node (lf 15235113123) (lf 8412616101106624823320) (lf 15235113123) (lf 15235113123)) (node (lf 5436416009) (lf 8412697181293080428596) (lf 5436416009) (lf 5436416009)) (node (lf 16040911015) (lf 8634085152666482901082) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 83568521052171) (lf 5903633724897170210836) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 98964502642716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448521) (lf 1008906380545622070) (lf 14027448521) (lf 14027448521)) (node (lf 1080995317913796814) (lf 1103500665089097736) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14161240211) (lf 100061195714571) (lf 1071961174986047510) (lf 14161240211)) (node (lf 3959857203) (lf 1053962166686400540) (lf 3959857203) (lf 3959857203)) (node (lf 48934106505241) (lf 8486403099391829803072) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130777) (lf 1103489671583268896) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269787) (lf 83566776254488) (lf 7674755353052736733222) (lf 1269787)) (node (lf 105565801316524) (lf 9150611975841031946284) (lf 105565801316524) (lf 105565801316524)) (node (lf 123710025162959) (lf 8855464086054305038408) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 138003206357080) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3277145) (lf 8781559980984648679432) (lf 1089541)) (node (lf 11611185285) (lf 8412679151501408124952) (lf 11611185285) (lf 11611185285)) (node (lf 12175328513094792527882) (lf 1035926878798266420) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1621361844068057160) (lf 8634103170363527299168) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 647199) (lf 119852807454727) (lf 7674566191972782178324) (lf 647199)) (node (lf 8707655931444491223180) (lf 5637619740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 963875879145439290) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731607728) (lf 1103489670241091596) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 30238247673875) (lf 125351036928007) (lf 7969786158045244817434) (lf 30238247673875)) (node (lf 12148170917) (lf 1117019159478976540) (lf 12148170917) (lf 12148170917)) (node (lf 136903762043081) (lf 963875881829974080) (lf 136903762043081) (lf 136903762043081)) (node (lf 210015244697694) (lf 1103500666968145956) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1946378253) (lf 7379472332187444281368) (lf 972881984928546864) (lf 1946378253)) (node (lf 141300197744801) (lf 8264961099116549947444) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332287299617) (lf 1053959967663112276) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195173) (lf 1103512764549021776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3441003) (lf 8191020978444014092300) (lf 11074117765)) (node (lf 15503581351) (lf 1026904286380720152) (lf 15503581351) (lf 15503581351)) (node (lf 114362766885004) (lf 8043645207327418089526) (lf 114362766885004) (lf 114362766885004)) (node (lf 9224444022773874507946) (lf 1053967665586847844) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288473609) (lf 136348770959388) (lf 936853186030469140) (lf 3288473609)) (node (lf 12819226795) (lf 1080969471201902620) (lf 12819226795) (lf 12819226795)) (node (lf 5973385285) (lf 126450682986554) (lf 5973385285) (lf 5973385285)) (node (lf 2023635) (lf 1130534358286712852) (lf 2023635) (lf 2023635))) (node (node (lf 117659959222418) (lf 125353654517844) (lf 7969759139746015428640) (lf 117659959222418)) (node (lf 12819292327) (lf 7379517379178834346028) (lf 12819292327) (lf 12819292327)) (node (lf 6107521051) (lf 8855473088855513284672) (lf 6107521051) (lf 6107521051)) (node (lf 3285391) (lf 1130534359494672422) (lf 3285391) (lf 3285391))) (node (node (lf 53328528777241) (lf 8486313005409049673752) (lf 972891881472720976) (lf 53328528777241)) (node (lf 15235375299) (lf 8043645206227906461748) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 123153758814292) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 6493920521460625080328) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 7969732107153134878732) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 1026915279751708700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 1008906378532257846) (lf 1695947) (lf 1695947)) (node (lf 69826572574767) (lf 1103469878763061256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1204243) (lf 98965375107124) (lf 8781370837496880168982) (lf 1204243)) (node (lf 12953460911) (lf 125351037141020) (lf 12953460911) (lf 12953460911)) (node (lf 16577667287) (lf 1053967664244621370) (lf 16577667287) (lf 16577667287)) (node (lf 8121147447) (lf 1103469879971020826) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 119856096591962) (lf 7453250307880231714852) (lf 84122774184073)) (node (lf 1581237) (lf 963864884029325356) (lf 1581237) (lf 1581237)) (node (lf 1567305452923551772) (lf 109959619182664) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 3293453) (lf 1103492971191943216) (lf 3293453) (lf 3293453))) (node (node (lf 1008911880453030032) (lf 1026904284635545624) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503843529) (lf 963869282075836468) (lf 15503843529) (lf 15503843529)) (node (lf 1603336999258325028) (lf 8412697199984778100822) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 6272613635771236352008) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 882809989696618504) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 900803496814116888) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490495625) (lf 981883683269722164) (lf 13490495625) (lf 13490495625)) (node (lf 8121016421) (lf 8855464095949909688410) (lf 8121016421) (lf 8121016421))) (node (node (lf 9731940485) (lf 94567328481308) (lf 7674521155976508391444) (lf 9731940485)) (node (lf 97318390292621) (lf 100061195714588) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 9150611981338590085174) (lf 132506252353743) (lf 132506252353743)) (node (lf 1080995317645164718) (lf 1103463281961631756) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46731190542357) (lf 1008906378532012043) (lf 7969903249436533407766) (lf 46731190542357)) (node (lf 3959840803) (lf 1026943867054456860) (lf 3959840803) (lf 3959840803)) (node (lf 53332287332377) (lf 963875879145603136) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105595) (lf 1103500666699710496) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 963853888912588824) (lf 855780697632538666) (lf 50031738740763)) (node (lf 12886466734) (lf 9150620983040286703660) (lf 12886466734) (lf 12886466734)) (node (lf 123160269373646) (lf 9150620998433449492552) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522841) (lf 1103492972534120516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 5534689831825006821388) (lf 4630585349)) (node (lf 15369281669) (lf 8265123213309972791320) (lf 15369281669) (lf 15369281669)) (node (lf 14698504387) (lf 1080962875072053300) (lf 14698504387) (lf 14698504387)) (node (lf 1630363545429098570) (lf 8855473106447699329120) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 123154631229468) (lf 7453223277486374420500) (lf 1433745)) (node (lf 1433647) (lf 125351036928028) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 1080969471201902650) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 1130534357749841932) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 136348770959418) (lf 1071961175254482970) (lf 84022336846697872777953286)) (node (lf 12148056213) (lf 1117024657037197340) (lf 12148056213) (lf 12148056213)) (node (lf 123709622395033) (lf 9150566950839874437184) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249018049) (lf 1103478676869480486) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946329101) (lf 8264916047727113371672) (lf 8191264192615101841456) (lf 1946329101)) (node (lf 9445602264933595480224) (lf 9150404814656219037748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 1008926169741606996) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 1130534362850115672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 6493929530858903093260) (lf 13221798021)) (node (lf 11879637157) (lf 8855491081263790243864) (lf 11879637157) (lf 11879637157)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 8855491124144743727206) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436219409) (lf 819749693805658123) (lf 7969876226739257507860) (lf 5436219409)) (node (lf 16040583343) (lf 963880277192015900) (lf 16040583343) (lf 16040583343)) (node (lf 12544182333624451366932) (lf 1026938369496236090) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056371) (lf 1103473178237517846) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346069) (lf 128652189450324) (lf 882809991307231264) (lf 48929945346069)) (node (lf 105015642742935) (lf 9150404810258172526636) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 9150639008433912496192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 1103489672254357546) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 819738700702728216) (lf 1071978769856446558) (lf 53330676293657)) (node (lf 11953940565910847266820) (lf 8855301945472603127860) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15772459235) (lf 1117018059967332436) (lf 15772459235) (lf 15772459235)) (node (lf 3260721) (lf 7969660047360073564168) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490069641) (lf 3416479) (lf 7969759128750899150860) (lf 13490069641)) (node (lf 129204361732267) (lf 819754091852234780) (lf 129204361732267) (lf 129204361732267)) (node (lf 1958095) (lf 1080963973643927606) (lf 1958095) (lf 1958095)) (node (lf 69826438291535) (lf 1130494775062216712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812127763) (lf 963869282075574283) (lf 7969732112650693017622) (lf 1812127763)) (node (lf 11879686289) (lf 136347495596060) (lf 11879686289) (lf 11879686289)) (node (lf 16577716439) (lf 1080990361923141690) (lf 16577716439) (lf 16577716439)) (node (lf 7986798679) (lf 1130500273828397082) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893321) (lf 1117015860944044039) (lf 972881984123240484) (lf 10268893321)) (node (lf 2040001) (lf 1080958476085788716) (lf 2040001) (lf 2040001)) (node (lf 69825498701915) (lf 9150548940839411433544) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 1103500667773452336) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 864774696976515096) (lf 2886000675) (lf 2886000675)) (node (lf 117661570236610) (lf 1035926877187506228) (lf 117661570236610) (lf 117661570236610)) (node (lf 1099004218327990436) (lf 8855446079352376918102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473723) (lf 7453205256490795139080) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1071961174046523400) (lf 1597573)) (node (lf 10773348927599370608674) (lf 1026904284635758616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 119311039013061) (lf 9150593965840568942644) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121016393) (lf 8855473103149164445786) (lf 8121016393) (lf 8121016393))) (node (node (lf 139275) (lf 100059182235659) (lf 7453178241490100633620) (lf 139275)) (node (lf 103915728511141) (lf 1026920777309929500) (lf 103915728511141) (lf 103915728511141)) (node (lf 16175079633) (lf 1035927978309894198) (lf 16175079633) (lf 16175079633)) (node (lf 7584210993) (lf 1130491476795719692) (lf 7584210993) (lf 7584210993))) (node (node (lf 83418980732527781374738436) (lf 105557411708939) (lf 855771900465643546) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 1117015860944044060) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 1035933474257272896) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105581) (lf 1103475378200330276) (lf 2105581) (lf 2105581))) (node (node (lf 119857170497674) (lf 1035911484024258584) (lf 1071961176328224810) (lf 119857170497674)) (node (lf 21475369008) (lf 1080958477025542188) (lf 21475369008) (lf 21475369008)) (node (lf 6510338137) (lf 1053952272424058952) (lf 6510338137) (lf 6510338137)) (node (lf 3277083) (lf 1103512763743715396) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 6124985642184786214924) (lf 2483200005)) (node (lf 1368103) (lf 8412724187497681911832) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 963870381587251254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 1080987064327864416) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 126453166161948) (lf 855777397621211156) (lf 1695919)) (node (lf 3154468903) (lf 8456192028) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 1008916274136809530) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 1103473178103300116) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279781031942) (lf 1008911876090232843) (lf 8781623041275036631066) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 7379508371979579588652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570648) (lf 8855446067257749012544) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1157561459784024256) (lf 1103489671985922086) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6375612447) (lf 774702707247513624) (lf 8781623053369664536624) (lf 6375612447)) (node (lf 1614019) (lf 1008905279020417076) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1080983764853276756) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 6272523563778688778248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3359091) (lf 7453178237092054122508) (lf 319495)) (node (lf 1368201) (lf 1080947481909264408) (lf 1368201) (lf 1368201)) (node (lf 6375989323) (lf 8043681236124437119030) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 1117019159881777254) (lf 1941733) (lf 1941733))) (node (node (lf 14026940557) (lf 94567328809004) (lf 8191327227616722354196) (lf 14026940557)) (node (lf 35737416605713) (lf 1035937872303685660) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775720983) (lf 1080983764853276730) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 1130500273559961622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619751945) (lf 136347495596043) (lf 999903581619077152) (lf 18143619751945)) (node (lf 1499317) (lf 864785692092792876) (lf 1499317) (lf 1499317)) (node (lf 1126021967331803290) (lf 963880277192114248) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211529) (lf 1130517867088445482) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919820304) (lf 8486322012608304431128) (lf 8191327254005001420868) (lf 87046201075363972919820304)) (node (lf 15369576645) (lf 7896107282434980642868) (lf 15369576645) (lf 15369576645)) (node (lf 15504007363) (lf 1117019159478976596) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 6493929528659879837704) (lf 3391797) (lf 3391797)))) (node (node (node (lf 221195) (lf 3441023) (lf 909831587729326092) (lf 221195)) (node (lf 1053936882281627786) (lf 963869282075574300) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 8855401025763917086774) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332299202606) (lf 1130500272620437512) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 1026919677798285323) (lf 855777397755428886) (lf 10134659219)) (node (lf 132503030833297) (lf 1026938369496236060) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 1117024657037197370) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 1130534358689366042) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876937) (lf 125352782102539) (lf 7969903257133114802212) (lf 10268876937)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 8412724213885960978504) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 1130534360165761072) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 8486367048604578218008) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178882) (lf 98964502904884) (lf 126458200178882) (lf 126458200178882)) (node (lf 6913024039) (lf 9150611998930776129622) (lf 6913024039) (lf 6913024039)) (node (lf 3408193) (lf 6493992579054663139336) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p37090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b440d0829b1ece0bec38a81931e3609b41d592b3017e079c776818903824b047db84d909be3ee20c9d2d103420a847bf82631d2a033c14d8f671e9e07dc02f87d7255e3bfc15c808105064aac94d8395073a0b9494e87d11f621d0c22484430e821efc7d08fab04de00dc1dd8193002d26d64da87b28faf4b1c0a892d1255e3bfc953833d04c63a5402d81a105423dfc14d8f6705721f5c3a187870f664aa47a783571dda4a34767c1c1026d1f5e963815125a206841508f7f04c63a54067805b0fae3c6c3ae8067006605f476752c78fae3c6c17d81e70fae4b1a953c7d725623c6a3ebc7d704c63a527dcc59b1f711f5e96881a105363d9c96c82d31e9e07dc1508f7f0572020494d8395073a1f5a94dd2d103420a847bf829b1ece07dc15c833d25364a9a91dc2e52476091296dc8730f654b661cd8363072d4b5e16492d587520e5a969c8750f354b460d092cf05920e5c0d083a9259f1c6c38c871305620ad404482cf25a10bee0d0871b0e321c4c05a80b7072e0bec96782b1056a4b461008280a59f02640d052cb90ea1dca94bc2c9075a0e5a75bc7a503b9068695b8f67259609b478d81a11efe0ea41ca833d06a20d3c7768f4f00ba07dc15f826104ca09147998e950f6600d406681590e861d74033426d87560e5a0d0d2b71ece09b41428f33050e3adc027808505721c5478d92ab04c63a5404e929303420cf41a8834f1dfe3bb47a780f703ee4a5a966c0f701661dc43b987750e861d1c3a587a50f361e2c0ee819b0ae604e2965c26d256e3d9c05b80bb05923dfc14282871e663adc961c04f01391f5e3eb815102be05647678eed256b03fc0a347d781a64aac02f81db0f4a1ea43d587430e961d3c3b887b30ec21f5c059824700de019c17485fd08fe00dc7d892111f414a6e02f82450f661d0c3ae80cf25564a5c0ac800500cd4a5e02f8159026e09145c3c78d10ae1ee25c2c13700ce2d663c389b590e61d72471c8750efd09b6136839506a21c5494b8b8904da0e5495a92b71ece3bb4960836b06d21bcc5c389b50e5a47e48fa4173808a05cc470c41b00f509b6961839d256e3d9c38a929716b21c4c5c2826d11c6238495a8081016e02fc1648f7f25364b1e1d58f1aa52f4adc94b8f66a58b11a406052b78e26022495b5297a5960e7496292b50e2a020494b8fb9259202dc05d80bf056e0b4c1648f4f1efe017c963529781024b2c1ce92c5256a4a5c964c35107354a5e94b80bb056e0b4c16481a31e9e3dfc77f805f254a154c94e80c925923eaa965d2b925894b267d884431d6d4b1695a87151dda4b147dc92c9072e02fc167859b1ece1364960d2c1251b03bc07b928ca5934b147dc8eed00ba4ad438a839d258602dc05d80bf056e0b241678f7f1ece0204963d29b253a3c6c9068fb0a45f022c91752c5a52a154c9578efea5870d8c1cd52c180ba0e541cb833d056e0b4c09f8f4f0f1e07dc12292bf8ea61eea94ac7150e264a5295ec87d109b21dc42652bb8f7602cc3a98778a5730d441ca41a38e2a068a95bc2cf04f94ad69558f1b255e3bfc0e08eed25670d44958c3ab07294abe38a92ad810e0682955c715037606f477f8eed010e068a954c1f704894a9e1a88eec8347041c0d152a585ca4a8e05992a18fa24a7e4398770a53b1c5438980d705ca1f443a187710166116494a529b8e2a034c17287d10fae1d0c3a787710f5602cc94b8fb90b2e16740ef929b03423bfa94dc1a5034e3b3c75b9299809a027294bc7150e26117c94ad2411f554a4e05b839aa52315c42e3528f8da61b2c1288612a51b4a2477f528b96f215945c352898e2a4a1e04381a2a50b11d42e0528389321a9a3f7c2d7072d1d663ac87eea4c349843f842098412082c36f5281a4da1d6e3ad8878a4ff1ba43975257a4ae1fc293ec30f24f71c34193927990d649de43b87dea4eb20041cf4827904e1d6e3ad88690e1949ce37087330e2149c6374870ca4df1d6c3fe526d8dea1cba935c1d7074149a63ad87fd0741499e1d0834724cb1ff43f4c87b0fd11f86096818c8eaf1f841d087571001498e43c926190f61f7292fc30d064d4976099834690c7218c35f525b821e496608686dea4af21ec43452558e4e0eda929c6e10e2149463ab87ed068d493e43d8826860f21bc3f042f3860e0bcc060524d859e09e2171c2e303a60e8a925c2cd04f5492632a843b0899491e37a8344a48b080414c8278a48713e42798110a483022c23783c7087d48fe00380010576091c91ec2e724771ecc91cc8730fa148de1c58728a46b0fe438183f682f703840bd807a840b215c3c642038406081436f52338e0611bc1fc523188de0fda917c471087d48b60be922b866e0482914c0e102e6079a913c6a70d620b2c912c4790181131e08284c6a4471b3436c84faa44311ac2c9521f82fa0cdc095521d88d612aa90dc0e70611486643988168b7f16fc39452178dca08d42fd521583ce07a4909c73d0e5148462348413241f0efc1fc520388d2480a906c5b7241711ac2cb520988d2106c1fc520781ca1086210807aa40b11a420d83f6a407106c2555201840e09e2420c877108147fe30791eca3fb124c25280c0a3f71cb48fcc86923ef21ec43c51f58dda1444386419f821e067a8f9d1f31b96140c6fb51f38a1214546d851f18dde1c328f7c311070147b610382cd04a9) (ReplayFast.packedGroup 6 0x7c49448d5b1dda034c77886a90c261a7c3008e7e9ab706f40e08ef099fb068c0568461010605cc06587d70e2633f476d8089059e09f4140826d0506009c0f88ed32512034c76881bb1dd933f631987de98631f0494c82e68fbf1c6438b87130da61b2c35486130d3e180472b417b808e05ea3aac03300cd068e05687d7019605cc0d18f350c6639dc78283ab072a0dac1af87190e2e1c4c36986cb0d861aa4309869f1cae33f47308c311ab6185c18783a11c961ffc2fa875504221f7c1924e77815a1f5c065817303463cd43198ed900ba118404182bd0e321c5c38980d3037a02cc3b887430fa21aa434f898105d20a141ce8f1d072a098c1b48e7702b2295a0d1ced900ba118404182bd0e260224167827d05020a0c01392891de607041368f0501a64a9a0b9ceb10fae05cc0d187471e851dae43a876a93034a8c17347478e261c5492041a3815a18044c04173834626043eb80ad02e618047794173815a05cc31989810a9e1d1a0cbc7710f7e02cc0cb82748e8f1c6438b87150e26389433586a91c4505ce0d18fb1130202b406582bd0fae1c543898f351dea017c92092c702e63d6c7b184610386154c05987710ee61dd43a187470e961f4440887b71e96091419e8395073a0ba433586671c493d2e389871524823d6c2308efc9303068c05680cb057a1f5c38a871324824b1c4c08eb11e6a3d8c77a8f5b08c6020c0b9805f258e3d8c0e18f4b01664a943ba839d0e960e543db833d049505ce06180d301ae033c0648f071ebe39ec0b98ea69e974b1c7b185530386020c02f82831e9602cc06180cf019239ec76f8ea69e97020c02f87730eea1d1c3a588110f6e091c77ec01508593ac616792c893034b1c0d180ad01960af43eb89811d6218cc7b88ef31dfa3d2a7b8c08100be07dc3a782710f6a3db643a87c09dfb02b43eb80cb13023ac431987150e261b4c36585531c3b184c70e4eb181024b1c38987152482068c77e8f431f52070c0fb84631dda030c06980d7019e03247888fa51d1605cc7584f53808a23824c0c69f13013cae7db87b693034b1c0d182bd1e561184319867d10aa1d2c3db89811e963ce602f874e93031c6438b86a90e2a1c4c4c08e230e9e154c7794f2b850e0a141418081258e1c4c38a924103460af47588efd1e863cac7d4805f0e9e013c23181c30f6e1d2c3ba80b301ae3e94792c08501be027277bc7131eda395a5cccf431d161d3c067923c97271c4c5c98b990cd22e6a76fc085008a027273fc7151c3e33dc0ca8b2c9c871dd405947b38f661d3a5bec75305cd1d3e0fb824681971f5c05680cb03464b3477b8f53258e3dec79c86010e2a1c4c36986cb24823dc430986330aa63872065cb7d0186028c05687d71e720b0c02f8edf259a3d4c0fb80cb1cfe033478592af07223bdc12280f70f721d3c3c6813702a22e561d581e681971f5c05680cb259a3ce47a981f724520b0c02f871b0e321c5c36986cb0d86098c35486131e4a17d41568601048e1edc3a588551c863dd434e8b950cfa3db61358cf69c871c4c22484431eda3dc42f686331c852df606580850fae3ce40568f79259a3d4c96c80bf25823eac5be52c183ee0b0c02f86d503463bdc91482c300be1edc3a587750166070c9608f7aa59b0b3c96c4f798e2601fc0408ef71ea64a24167802705012df691482c300be02cc3ba874b0f6e2df419e839b059e3d4c0fb86d496fb017c3898245255207c47a982cf05010e4619e92b0819702b491487d71e720b0c02f92cf1d564adc03e8f5301960e445be80b3073602fc7d5871503463bdc0e192ab1ef52df60fb82c300be1dd43a587b70dab1804123439181960e5475580c707563c2a065c7d7015a1b4c365861301963dd479c92cf256e3d4c0fb82c300be0cf412287b70e961dd4755807d24521c5436a86cb259a02cc06180c7018a3c2c73f920d07223dec76f836906c6098c0f78f250b760a243008f7909f6137c5be52298e2a1c4c23092411ee10e46755807d0e2a48340748f7b08c602cc0628e7f08d248a41c880c1004a4822966c7151f56068c77b81c303763dec9068f0a81973ce496792b71ea607dc161805f067a09143db874b0eea3aac03e80cb08ba02cc7d581a31dee070c9638f7a8347021c0d152c788ea4b0638a92ab89f2166a7d5d2af1f552e6e3898b95173619c45cf52a781661dc43a187d10d3e0b9a94fd2411df94a760338005026d4a6e3b5929990ea1f4a946c08b08ce03023ecc7d9016548ee433878a9ab71c4c6ad8d550ce2353a7dcc78b1f6f219c3ba47d98eee081409b47538ea61f627d8c07f01023bd27d5cef703823b7a7d0cef503823b6a7bfc08525313d9e43987869e9f01749664f3380ba00d406681591e37019c77fc0b3253e1d720d0c69f05d1064e42b879e815b1c6c38c871303424b440428193015a0b4c96b82ad040e0a0217dc3a9069e0e52056c1931e663d3c0f9805f03420a0c38d871905f6028c05692ab1e364a5c7bf82ad059e0e6c1cb833d073a48ea17dc1a105f63dfc16482f5072d0bee0c98f331e9e07cc968808503420a0c38d87190e260b6c15682cf0502009c9448eff00fe0bec77680d304da3c6a17dc2cf25a2021417d845701813bb615d805f01664a943ba839d0e960e543db833d04893a5619e83948327064c3ebc2d3069e0e6a0c9d2af1dfe)) (q (ReplayFast.packedGroup 6 0x3ab49668f548faf3ea43eb80c3019a033c06280d11ab63c2c74f82c9252e021478a8e6d88d603023ebce6d0fae3bd47368e7126821c543899241265e4b9c78e92f49deb39b417d93411cda0b1c97293291e3a4d32736ce6d1dea4d1497d534b81ee4c429a2d2d71deb39b433287150e264d2c778d2411e3939b60568e6d1dcb3b940564e6d9f524d0438a859b0b2e3bd49a2859d09b201fc03087131e7a3e2c7b493471ab64904963932d241a3bc473681bb1f0e3b847aa92f5085603dc0fb93110f0e1e3443988570f4a1f140ee819504e94d1638b871305964d1427586950d4a172277ad3411dea4cbc056845d269e1f5c7b482bd25e94d3e9a08fa90e2a166c2cb8ef508f61c5c163934f252e4d4627585c8a69f4d0477a932f015a11749a6d31925e93bd677a80ad08ba4d2c96b80caa6974c0497acfa90e2a4d042cd84d900fe016c7c7d2c709d63b847c780f7038205747dcc0b31f7204e277ac47b26823ea438b87190e264cc497a82b71de94bd67d49341266211ec38a871326924bd492084591f0d4d2638b87190e260b5c77a52f59f521c549a0859b00fe016c96384eb1dc23e3c0e0815d081a4bd2998c47b0e2a1c6438982cb24824cc404284509ab71c546ad53479f1616c47c74d5b9f1648347864357831e06ec6ad8f0d06ae0e6a9a2c715241a4a5c7c553438e2a1c4c21fc08b087d4d0623a8fa8a67f0b1c0604e9f8e2a3ad49068e9e9e171c54785920d1ee94cf616a8ef4a653022c38a8713087e0f0438c82c71f2a4ca4060533b893e1ac23aac06f0eaa078299cc05b263d4cde3508486a66b016c004806aa667167424553318e2a1c5c23a859b0b2e030427580eb01ce1722997c2d525c94cb638b87190e260b4434a93210d614b3616292cca6570cf41cd4f9581163e52994c0dd08a93e5623380eb018102b60568f94a64f00c40494fa98e2a1c4c9208fa8a64b1d2c3e14fa98a96153c7d44eab819e031475553218e361c64389808904fa0a04060820126414c8e25080c0a643037c15a531f8bfa4aea98ed2411f0e4c6e31984308ef71dec0595319a62e0b049728f94a62f39c47aa53159eaa0b047ca531381661dc4439875d00d54c4602d815902714c3e2d39218a61b21cc40b8486a5cb1c4c972530b850a3d52984c77101654b9e9738f54a60f26047aa82851e4d4a8695082e8a60b1c54389845f260749047c353019f2a0b0c79e52ffa4823ea295dd2bb048d4bf63198f54a5f7199406552f990ee218435f52eb80b64baa97bc74b0fa94bd677f806ea5e70efc1fb52f182b20334977c05b00dd4bb627f81dca5d700d403352e982b2033415d8b84a5cf0ae47b452e58c1e1a62971c05b006e102403452e18b4e122a5c2c05b253a20ec3dd82450022001c5c2529d80b61d943c7929c9e573cac12552dfa4761e72965c01701664b2c3a252dd90761f1a96cc3511ec54b461658698a59f03fc76d52cd810a1c4c14b827ca5931dcc05952198166122c90c8770a5830b2c3534e71811239c295bced307454a9e3aa81da9dd739b477552a58e961db2951c2c9072d09be040826e9ce31c4c7385299838a49fc1c1928990fa49e643b87f2a4df48ec3d4526990ae1f1291cc271011e48a63e3883b0edd3ede04280dd05424b0a78cc1e50b913b4e43688009ce3081c16682809cdb39c476981651cd939c60ae815b1ce13bae7758f1902b23a427d8c6a50d291fc693487f090db21bc43647798ef202ca7d5c82d107e220a40fc877103d3e860a983269f330c3c19347bf8f7e48e41724f7b81b6079a7bcc0c303cd3d8e1d483949ebf0e7c93787f09e0f4abc7834f4ba4f20c92783cf071df13cd637985790e5d3c1e78392d89e430c3c1924f1d9f0e11847ca4f1183e209fa783c2d70592032a782c31107053bde06d8f7e90f321ec43c927e9deb1ac434a4ef388da0302778c2b905763cd2776c0d91dbd3b9616b92d89db70d440a34ed1830a0eac07081e69d4f0c3c7534d5b9ab63b440dd8ed29db321cc3df4b99873a0ba25c9c8670f6d1d563d4874b90ce1d823a3c05f0ea91b560ac81da834701740598fb9027d032e3eb87150e26068c06586d482e7035c05940cb80be068c0b980ad01960af43eb87190e2e1b4c365874b1726098c35486130e8e3b94745869f0c0229440ac8f1104da0b3c7ad8ef717313a9e192926107052e6e43d87f09727068c06587d7015a1c6c38c87170da61b2c354861317364b3434f8601055a3c8477b8b9297371b4c36187190bea099c3a587150e264904753869f0c022e6c72292cf0bda03640228f991d63105c03d4ea785060a1495b8f5a9cf703a473bc5bb03dd395e1e0845499fb01f414580928fbf1c4c92046d5a4823d0a0d1c0ad0daa18cc0d180cb0fae1f7a3a5c3750e870da41ca46d599fa068c02f80ad08c2020c06582bd1cae4adc73b8ea71e0e06f405987750e961edc36a8e7b04c63c8430081f3048d1b5602f81bd01661dd43a587b70ee21d0c3ae815900ce001c36a4ea784da0eac05b83951cff0da40f34e77a56e030c06980d7019e03247838f5f1cf63a9c1d58185008a01ec24c81ee9caf068c02f80ad08c2020c0b980cb057a1c6c38c82831cae0ab41318e7b0d3e033c4c092af1f41395e9678085050633f40d180ad08c2020c06587d70e321c5c38986d30d960b3c140826d004e) (q (ReplayFast.packedGroup 6 0x17e431a808905a20a0420d801d00f518d67938f690e361c5438c8f55055a0a142f68b828a9f012c90342fb9ed2002474182631e4e07cc15d805f0e2e1c643898f8b01ae4aec2fe854f05a20bea2a7cf6901ae3c9c7aa82850d46260218bce1d1f0e0c5c2a786348d973e442a98635815a3da436986cb0e2e1c6435486130d3e25aa18bcf691e1a3cf415d805f00123a0c18b84790c6a11ec07282631e4e07cc3a7869b0ee91dde16886988eeb034c0dd80091d061c542cb859b258e16749a384d91dc203dc0ad81390f0e21cc3d287d103ba0b9c0d382831dbe3ab23a7c47b08f206ec02f87150e261a3c90585fd268e166c963824709b23b843dd80f702b620ec3c781388c6b11e438a871725f50c5e78681bb00fe3e4422f831708da39c40048e8308da3da4069805f057602cc3ba88670f6e3d5431a8263260d18d615d805f0e261a6c34785fd0e9d0c5e78681bb00fe3da4069805f05763e4422f80b30eee215c41c877510ce1edc3b888731062154c33287170e2a3e2c2e38e0f0b4e336c70a85870de61cb443e88770fe6218431a838123de0c5c12246358c6a0dfc35f81a9095e15ba94bc60125754a5672986171cb93ec605986a125413dd602f82469e0f035c22d80b29dfb0114074818511c13bc63bb80b282e711640b94eeb8a5a14a403d4ee58a6e172275ac0eb25893aae0758e6c9d3f4b1c7704e0f9f223c3438a87170e26171c7c585a71c1d0bbe17780c09c470bc40604e1d84ca1f5e0048e828f07215c3c1435785ee0302004c0091e0d032e059930d0ee1002600480c3019e03441ab87d71d563dd404280cb10230b5c77947d7a5ae0d5e00480cf1ed21f5c00480d110223e2c70e82c708d20d5a70ece9f0fae002406280d110223e2c06187150da61b2c3898ead015a02142218f870c66389423480c105e2388c3358e1c9d3f00240678f690012031474f48118012033c408846d1f623da24b7c17503cd204600480d1018a033c0618f751d6a0b2c042878d88ee0302004c0090f1a032c772878d90221e3438a87131de11e364088457265e4a5c77e8811015e02c422b896f00b6018438a93051e7a3e442cd8d5b241a13e427584d91dc23bac07b93110f0e1e3443988570eba1ee4033874f006e17f49554fa583ce171277ec8110e2a1c4c94a8ef09ce30b449904811801220440658ee5102325bc00487d700fe016c38a87131f4a3bf473892e701661dcc43a881125ca4aa498b8efca5cb25bc77e8f8b08da4cba955d2111f053bf64b78fa500fe016c97a930101661dcc43a88110fae1c543898f8b1e7a49047c38efd24223e0c1dd842c9dfb02cc3b98875102217f477e92baa52f25bc7c5529588ee00249968f549f4b06ec6ad8f8e9dcb19947724f118eba01ba4b7c00908f625bc22b845d08b24a549a484590e2a1c4c981496f80123e94065847b00121c5c38c8fa50d5a1f5c972931525fa1c549558fa526024b9423d80090e2e1c6435687d700fe016c38980ad1e7a25bc3509297011217f44c092bb05063c4297ed2e508f6002438b87191f4a1ab43eb92fd262b39c44b7c7150e2602b47aa86a1248225ba97ec4751f1e1c4c38a87d71f4a11ec00487170e321ab49729241260202fc05e807f00b602b47c386a11c462604319828304fa3d527d2c47b1f4a002423b93489f4b11ec00492f508ee3e9297ac71508ee4bd4955c1c125554bd69728477001201fc02d87131e7a4cb415d8f5503ee4ce434c868f017602dc34d898105060a1c1428ead25863c9a972c0091ed14a5e350896a9f4b1c5c38c8713267925be7c386331c4525ae38a87131c52388c3388e1e85f71ac434840098fae1c543898009058e0bec22b929725ca02b42308fa501d603044b7867312d53e969948fa4a52f115c22e8459265e4a521abcf8b015a03ac7ca92f501810bee00482c70e2a4bf417d81c106ae4a5c955cf8f25563b8297dc59b26a2165a17dd2fb05f6002297ad2f51f0d4bee03f805b25fa0024163931901661dcc43a88111ce21f5c38a871325f64bf49978008a5ff022c22852fd80120bec97e84751f1d4bf60048e7108ee4c543eb807f00b61c5438980b30ee621d440892fb9eaa4aa698e80ac9f1f070c7c84009a5ae0022795cf2b01653c5615f92a880131c5438980091f163c5422b8fb11de13c560048f8b00fe016c38a8f151f22356c23581bb1f62166c98084d901661dd496388671dc21e2c9a54f1580123e2c07587d700fe016c38a871303863e3c7d89301015a02cc3b98875102249047c392f501820b1478a52f58e2a1c4c04492fd12d53ec638982cb1f613e3e00484691f1500260048f8f08ba116499892949f1f002403f805b0e2a11d42cd933109b24c047c74fa990ea20423b4c089058a0302004c7d700fe016c38a871300124bd47c88f3d038649047c38769260202cc3b8877310e621d43ae8811085a0ee400a933508023ea23b4c71305961a5434c87690bfa3d5420782bf1de94bd638a871308b6116497f52cd81ce03027d4d31f07f13c2e0738f0a9deb016c059877110e61d74035800725751da6389808904fa0bfc06040098fae01fc02d87150e2602f405f84571f22070c92084771f0e4c0405680b30ee21dcc43988750ed2204421680091dea3c5698d8f549deb1c4c966827d1dea3ab2785c3b303cd3bd614180929d3f) (ReplayFast.packedGroup 6 0x20b2411c83f1045212642e885090872174421475190f61d423fdc7fb10b520f63fd884a90771fec41e481d8ff62072406c7fb101920e641d8858906720ec424482f90ae20e240ac857105d1eae42b87aa8e8b21d43a2480b90ea202a3d7c8750f5d1afe43286be8ea3217c35f456f906615ba232c81508c9005e3a880168e9b1d3400b47498e92005a3a2c745002d1d063a080169f0f033402d91929f0b016c0dd80cf02be00cc0d291929e2b017c78a4ecf81ee01747674199837606627c1c08924953c1e044924c9d2302249224e8b81ca480a2fac6e30be90cee372833a8c931c4c324428181120a0213cc08904f109ee044827a84fb022413e4e878112480213fc08904fd157638a855c8c9b1c4c326455f8e2a157a2b0c7150ac1156e38a855a813b021404e45f38dc617ca2fdc6e30bf517de37185f68bf31b8c2fc464b8e26192a327c7130c9d191e3898646833f021c0cf419d810e067270ec171259d383e37e927290270f1c91847c780123a423e0c0091d151efe0048e868eff1a7c35191951022463a3b9c45701820b5c8ca845d102501be0379189235a44cc8cd82bb00fe07dc7c1915901a61dcc83f8287034e09c43e3883b0ede023c018803b1c3a40623b9d1ad1f064564899877320321d1c7c390cc8ec31efc138474781a606ec079815f034a00cc3a3875f0ec221d4433877f0f52047c2b481dc8ee705dc7c192b5008a036403d8147029a04248ac919b235a1e2c89981bb03ee01fc15d805f04e21f0443a87731c1e490c8e54e0f9e0e383a7c1d19b03ee44cc03f91ad057605b48668f8320fe03241438039035648e27c1c1751f0a3e0a905c4f12391481e32f8728a3274a9c0334f9182c613c48d24f8f82ea051a7c5cfd303563f0a0b6c16d2569066603f80f3034a06627c3c17125691d562d7840d0ea93e0e0a3801b03d13da622491a09eab159408f4f3d851e1f8c3e7c85d0f9d3c9e2fe83b908020fe278ec0cf0e8d3c4622585be9e1b1ce435841e981b6021404e81e703d23be63318ee187160ab20f4c0db010a02740f481e70cc60a9c9094edf84c645c2756c38d1d3f198c15647118a5e1bfc38846cb80be1f0c36587c09d073a0c0d381a520913a0e83481ab215939c6131906c9ab7106c8b34861850e09c43e088750fa621825c1c287050a41b2059c5a7232501be0379189235a44cc8cd9109057601fc0fb8b8322b2034c059907f050e069c13887c710761dbc047803b1c3902ce8998b8322b203dc0e0807f0f16011406c80d3016605440ad807b083a47223c5c2851c3902ce0fb82bb00be09c47b887c30f8217f443388750f161dcc3e9813901660b9c26c845707fa106c35191c6970701fc6ad907f17063876131917497070aec03f81f7050e09c43e088750fa61f0c43387b1019200ec5c18f709ab7038402281851ab601ec06b8e0f8836471a6adc04501c207dc15d8263030a45d403d828504e21f0420d8875238e1f4c35182e697070b9c30a822090c30b941ce81e69027106c8c747f38cc611323ddc28504c64492123c5b72441065e131916c80df1eec8c491ad2266466c80c910900be0aec03f81f7019e0704037815102b205740aa91592392433406d886080df091c07b81c1019e07dc03f82bb00be065c86687f300de45623f9cf8501b605f47bf86630f6f48541c581e68f0f0704067876110ce1ea423ec56303b9065e07b81c1019e07dc03f82bb00be00cc3a3875d10e61d043c38197002e04e422b83b909b21eca123c0f70382033c0fb807f0576017c5c1915902b2091c0d290cd00df11f47b882710bfa1f0c3e0886710ea1d843b987d300ce01bc05982e7006e204a23ec159019e0aec02f808505060a148ba804f013a02e406f8337238e11f48e587b70f661364275813923921e1c20688731e211ece02f879b07fe1d742fe88730f651ede01481288f37019c037803708024bcc8e047718bfa0ff223ecf0708b6169c3b888730f4a205c0f082e10911091e0ac80f7038201fc02f819b0f3a1e6c43388750ec21edc3b987a700ce01bc12380b303ba00dc2fe847d0fe52e0e0e080cf03ee01fc15d805f01b62e0c0a8815d02aa472486688619efe218414191cb04e21f0443a87730fa63c1c17291c7073a39ea5c1c1c1019e07dc03f82bb00be2e0c7b882710bfa1f0c3e0886710ea1d843b9874725d6019c03780b3219a45d4017840108ae48b401483f89707036c4b5c08505060a14961917490c316d40f44831877213642fe845707fd1eee8c491ad2266466c80c907f057601fc0fb80cf00620a1c3dd8270902711fc3f9d1c12422471a2cbc5970b3212f42b0479fa4d21e7a3ddc7c710761dbc04947998ff6204a3bac8730f311d3e23684508e2f01f4064828b0076023a365c86710ea1ec43db87d30442091c31ac61505cd0bee0788153026d02b695780ad00120bea18bc353028d0bee12f8e8282e70efc1f340ad9df2387403f8f871e7a3da418b81c702e602b478e82fb1ab6035c31a80091d06098c79381f30576017c94b42fb8d9605ce0e38f3d1ed2002474182fb1ab605cc1318f2682e711e403f81730c6b070474f417383e6035c22c82bb00be1c4c0b992bb0ee217f4439868f0d321f4434d82d126160b9a17dcf3d00fe3e3c7c8845f0aa6002474180e10d861b4c38c8713030a098c17d854f1f06)))) (q (q (ReplayFast.packedGroup 6 0x7dc15c885104e217f43e1923b1d121f041d5922b1fa603cc4dc817503123f84815813909b2137c816846b048e48541ff49b9a58e26e42df81ee9ef33a243e081f700be400414288511ef248ac7e94f798572400414282710f8648ec2fe80d72052028c04080f3007e1d241dc8f7902ea3f8409c84d925cf11a41ff4f7987563de2901ced100dd3c3632a876189323c3201ec197057201bc3b0803d20d23fdc1438f8ba4064aa201ec1f700be0ae40408ed11f860a1c42882710bfa1f0c96e923b17261dbc122833d055e05b47f081c101ee04e43bc84d908ae0ffc1dc83bf002e00f481042af9f863e2c1578fd2a5cb07dc5c18c31057209c43bf884b0d961a8c02190870a9e4212955c2d70f1948e6918864a855f00e404742ab855e1c9c1554761832e01bc91c87611fee4aa40fb82b9050a46b4138839d25561f0a914c663055a0e34914476183ee020406d8ef705061d841ce92cf82fa079a91cc19724724b3c7fb52e189361ac2618c2b9186209c2967d0ad231a4aa61319142a31b07dc15c8285231a09c294ec081073a4a743b05239832e01bc91c92a8a58f013c06d82a701394aa606d92a905060a14795cf2b20014b0e32a8728a577116c72192ab97263a5412252a9875607dc02f82b90102214413887c31eda4b745c987d3048a0b9c19e8f7b02ea3f840e087790cda48c4817518d83ee0ae48c65239a53a48e2953cf15170e3b3a950c2d701814a761418eeca473065c0fb82b904e207dc15c8f6d0fa60b9c02280db04c6061403d87730efe463601f86ca8eff1a8c20d917c8ee71a8c20d90d883fb0e741c941978efe451c069806f032e401c0fe9071050e069c018808f0eda1d2c3b98067217a056470e90f89f0f1d2c9774755837606940198f8683fb034c15c8773217a013470e90f902b246340c1919103fa1d547a1c41125dd1d56141815901a606ec3b3881d013a037c8c7840d0b5e1d54170848c83fb05640dd8f4303fa1d7403392ef006e103491c41fd81ee3d9c76c885b04e609c437d84dd06fe07f41a292698eb21afa8c6d18d050a45b4919c33724511e1e07b815903761d743ba8787033548a6026812aa31b056402d80d303760ae404081a92452001c01b8271231a1f0c7b6874b0fa64b2497782e708fe48ca914c1bb01a6056407b847d80ce1d743b187750f5611f40cd496b83ea00d4138932500cd1dce06981bb034a057c079803312d6019a0cbc77f228e034c15c806f0ee641c414381a7032e212e01d81f50f03023c91482708ee7451c3b98151037605dc0bf818b21f242f48c880f7034a065c06982b9050a07d401f82710f861f143c0923b0f56047c97681388ee7011406c80d3037601ec4258773217946b6040828503ea1d823b9c0d9010a0ae404082631c3a45b487c828503ea01741388f6d0ee64b22425c0d30572098c8b6828503ea00fc13887c31eda1ec43e9822105ce17b48d6477f80de1dfc83880c9050e49a48b6884b217a06ac01c808f0eda1d2c131900700ce05440aa816321f2464494cc35109e205328d6c6a32359212e8389269109645b294bd32500d549a606482870572480e01d81f504e24b743b79202a49720141d0477fa45a1dfc03743c5878a0f0c36f49b98552492c32a89b905c22802926c1c3101d492e32d865514ad3d0e94e8ecf25ba08141388763000e019a3bfc33d1e863d041a8922b21f242f43bf9007019e0554019924580ce2d647675239a31a48ce224918ea4630b5c1cc522da56201ba915c17d03d148861a2921f8fd21f7290ac4c30ac1484e3d887c28eff036c04282b9030a098c8b6828503ea00fc3bf82710f863db43d887d304420b9c2f680d7235b46342a7918e80df46b4037919a9dff3bfc78e5203835e023a900c3372327014c0934f718ebe1dac048487b88021e2e26c83fc80df46243c580ad00de0cf443d4f558f862e4c78a487b83ee0aec43d8271050e41fa3c5d1ad0f16466a7a7c5b50b76469c22d91a29e673c744b5c75d0ebe1dd4471879b9eaa066a0f4c04d03d11e2e8c482bb0f16017c056806f067a02040fb896b203244cc8ac80cf10b206ec3a38f15221243343da92bf1eda1d943bc827108ae0a148ba8f3302a2050c3cd4f3381fe013c915496b83ee0aec19e80db1e2a1ed47b6896b04e13cae027809c8f1746b48c480ad00de0cf48cd81f705763c543da8f6d0f1609c243dc7c31726091243bc6a3091921d620083f690e7070c7a7475580b61d523b0c2b90ec121be02f92ba90cf017c795486583824a62431c1bd1e65217e91984fa90bb116c97042fb837a0bea42dc1bd262121660de92e890af01f49934851857e3dc2425c053243d01ae02d806a80cf016c033406d80b601b2034c05b00d1091602f8244812701f40494271810209c20cdc07f0335023e03e808e885f020c217424980be0922126c05f0499092e02f824a827f017409f413980ba04e209dc05d027504f602e813c826f017409b442d810610b2218c0830861024603e8090812b01f404a4275810209d2139c08104e51c463708710908f21bc431482b90de20aa3f6c86f0fd91e5643787948f9721dc3e5474990ce1d2241fc867108d1ec643387b08f03219c3c0480f90e64c223a0c8730e81201e439880e900b201c40247f9900e1fe23f3c8070fcd1e8e40387a28f2f201c3cb482d907e) (ReplayFast.packedGroup 6 0x9c42cd82850ac240040828337025115d60378197007a066402680d3037607dc02f82b9010215d4795804d25d2115c0fb866c9e230214788466d90a230c42fe869b0cd93c460408f111e571de496e92ec9e23115c22e92a1205d15d60bf82630ae9091e142824690c30a146184575a4523bb20ccc19902a215d406c88608aeb06640a880d303ee0ae42ba8fd30efe06948c69001009e076c9764e9582724b7c0cd45938b6213ac20c8593242a0fda0edc1bb0f8a1eac0ed457582a2021406981f705724a740bb818b0aea09c414282631d2a43d22bac0d30376017c15c80810f861f147b6923b1726064c3d592c91e72115c2fe85751e5603cc2fe80c105ae3c4430091189e57425407b8f118272136420d83fc8aeb06ec78881a501e607740cd85450aea167422b80c105ae3cac22e85af23cd3cae88a91e3027213642c94f1188ae436422e92a121b906660cc80d91fa621840a981611fc24a648154861816e0e6c3bfc33d06a24a9c7f0426d8ea62e6495d419983ee0ae41368861010a034c0dd81f700be0ae404087c31eda4b745c992c9048a0cf43bf81991fa6054c0b08fe1205605342768f11205a118c8174199808a01ec1318425033245fc0b090b68eff07dc15c87c31726091419e805f01a602040dd8f6d25921dfc7e9902902a6058422d8fe120561dcc816477f83ee0ae43e18b93048a0cf43e4881d01a6011403d8263080206643bf90b722fa054c0b0885d21ea45fc8c0877389da05320ccc2b90f862e4c79c81f7048a1be43e281930f62034c0dd805f01020a148d68c31039a1dcc0798153033200fc0cd837f04421d241a385cd097649a2136c1f7057209b4430c271050a21823c1c11f0f061d32430c2831dda3caa2f2c64d0bae179411e426d83ee0ae43e18b93048a0cf406981bb0f8a1eac1368fd3034a076e0ed839d072909b60fb82b90f862e4c122833d01a64a741ca41e9877e0ffa01ec19703ee0ae401e80cf03d209b497a906884db01bc43080b704d94bd6143827125ba1dbc42b52bb83ee4b6c901c24521170cf41c9486183d200f40cb806f240605f406781f70572218497a81f700be02041d58e1d03de41640e0815d211216ec2da90872576422a97ac1f710c20eac70e90591d2b3a5495352c78822103c84485bb210d3e1e06781f7057221441388c310f8618747c3520383d200f40cb920302a2033c0fb805f057202040ba8189245a0a1c824905901e600cc78e81c1106148b60fb82b910a209c42fe87c30e964b1a901c06f03d200f40cb81f710c24124916833d1e2a4afc3b28f1d02aa0d4482c4861819e0ae4040886083d300f40cb81f7057201bc0f4920302a24bd485692fd016e0e6c19e8f150f6a3db4138828525f54bf60f4806f032e00f490192f5215a054402680cf03ee0ae404e92330506450c13880350d954bd60a8815502c643ac94c9168a40707a401e819700de4bd491c9143009e033c15c8e1d21d6070407b92a7067a480c97e53038892458a980c06710631d747b392db101e1d0409c88311e714bf60fb805f0102214413885fd0f863db43a5923b25924bbc09c887b88ae21ea97dd23322854bd60f4803d2472450c027819703ee0ae403790ad1e3a1d7496d8ed9048a09c419e920385064a4c04e41e9807a065c03781e902a2480a907c74b00d5435623b920e83d307a49014f79823a3de408f41e983d2013c067817d03124bd495f87651e3a4bbc86a90db081a112486c52f581b607dc15c8f390bfa4b1c3ae8ed925db09c4974c28301394b1e0678f1d25de435486d840d242243620f4d23901b6033c02f82b9010205f40ba81e9216e43d414180f31e3a070404e875d101e007c7b392db08ae04e479c92a989b217f41ff50d5819e3c74033803721a948e606782b9050a25aa901c0db1729421637286e106f93e2e0fb805f057202040f48285216e03cc78e80330eba1d7c96d8ed90e82238c1228f3904ea174c08e811f0df20dfc7bccf2109660abe3a887dc83d3033c0fb82b912d609c485b87c30e963c7201ec197057201bc01e81e9055e41a47fb828701923e2a157c151055e035c0648fc3210e153c84281f70572098c5c1906d04e2010c3e187b11ea717b411042af83ee017c15c80811da23f0c143885104e230c42fe87c31eda4b7434d8b930ede0914157833d02da3f840e092c908ae19b6336902f1ab70b5c34b49b9a5ca01ea244d087109645f20f4c03d02a2065c0f48ff701b2011403d848901ae356a244c15101b207dc1319143050a30c47a986a322cd07a601e815100de122406b92030f823a2481481e91fa6036c0a883ab03de16ec815815713711226037803d02a2065c90187c11d1207a47e9918d09124002788c2d70182115c23c8779038640b2244d2c71d121f0406d8151075607bc7889029091226e695c8fe08913167402f82b9010207040ab902b0b6a40b422d880f102e1a8c24442478d9609c201ec06f007a032412390691da23f0a123c03d01ae028c0618197048e3fdc8b392a903ee0ae4040828504e21f0c91d805f1ea605fc0bb90ad21d603cc01f81390e9213641dc9204848f035c061819700de480c3e08e8920523de4963824705060b7c77b844b08921ca41d789b9075e40847e9817503123f8481592a709a60cf491c8d20848f01bc0cb92031ef2035c81480a30186)) (q (ReplayFast.packedGroup 6 0x5648638e1d220909b606681bb010a120c8828e1d218e00cc06681bb00fe0afc3aa8067073a1d7413680b72575120e07b807f1dfa00dc8d88483057e017c7b392db101e04e479c845709b217f40f44efd857e07dc02f9300855344b48cc8f6f256648ac88290c702aa00cc154486382722036102874c855301fc0e082a901b60afc042880d00da1d7496d918d1e71203620485ad889246c2154c0db010a46cc136c0d1057e017c033875d2372203a0ccc0170f8201bc0cc91831eb244a4806805f057601fc067826d2182387488081c101ee48ac8a6815910b20cf42d691a3101a45bc19b804d1c3a440406782bb00be218c3ae875f0eca3d9c407880b0ea604e422b887b03e2005400382a9047a11242f491a108120f52154c28305520b9c34d869f23520b5c6ad8ecf8d2a1814326487b89b2115c96d805f1eea17f41ff92110772468401b874090c74b8c7b4480d82b2017c0f992eb006a218c3ae875f0e8a115c7b392db077204e43c5d2a91ee916b670e91012252070403f80850b5a4a4c8bf47858ac2166a2d6c159101e120e3ae840f25dd09b689480f3006609b48a681bb034a057c799426d84da468c06f80332252033c03f82bb00be0eac9599101038205549228f1d067a1d7440792312352118c8d3847f8b6e07b2136c0cf225201fc15d805f010a09b48a681bb02be3e1478e839d0eba203c8bf83d7816e0e5a136c0cf225201fc15d805f010a036c8bf92b3220207040aa8efe83bf0aa4153872883b71f0c0ed923b067a3b3a0ccc1df01be3d4c00b806f04da06647f48f8b213e013470e90e302b206f497484828333077c06f826d01a63d4c037819908fe0f5c0ac8e1d009a037c97481f7057209c44288c310f8617f430e874b00d6484401b91108907034c0fb805f0572020413888510f863db42fe874b24764b2403392ef08ae001401b8401089244443c5885a87af01341eb447f88fe05443c2447f9dfa013c1ebc0df090509b686e83d683bf203406d8f53002e01bc43d847f1fd244ec0ef909f1c3a438c0ac826c83bf030c05b81f70572057c78e875d0ec64b6c76c92bb0f56091479c8275073a1be418883830fea1fb41a385ad036606f40ef447f901a036c43d80c31ea601bc0cc847f02a23e1c70e818304da06ec15c911523c203dc42c8341067e119602f808108224bbc3ae8f6725b6203c42d8f3909be137430085ff108e11927c3c15104da44625cad2bb0eb911fe0dd80c303ee017c5ca8e1d1f0e056488a847f246643d27c3cb952472387405b923321ea4cac42c4b95a2321e14136c0c3016e0ae420786a325de1d74136876490f700f4890480d901a05447a981f700be005c03790dd01a621ec7f4913b1f16427c0268e1d21c606f48b8487b901a43740a88f5300de066443d804d009e3bf243dc15123023874974887a8f0f034c5ca80d323c21e1c7a1487b8376034c0fb805f0572020413888511f0e1f0c7b685fd222a1d2c91d92c901ee4bbc43d885aa30306ec069815103ee017c88c9171a5d23e1a88cc74721b143760a88f53002e00f47f49121247205f40c49125245a013c974480d9ea6005c03783d7101a3fa47c5909f1c3a438c0ac9239246644927c5c1f70572057c78e92390eba449476c804f25d920361eb8f5300de0664406801b009a013c76d8efd02be056484a447f85720204142803504e230c43e18f6d0e964b2423f806a9f0f0ae4040827118621f0c7b6874b259211fc9774efda4723e2c0d290b6901b203470e81bb01a6017c15c8081010a120c0ac9115081e1a8c065845708ba4a8488c4b95881e1e1c977480d89061e160af816502b2436c94c909489074ba47c343d780de00f45ca9120802f01bc2418017225a3bf40bf90c701e63b448a981a5031646d40a884492362101c02084d304c6047c8b887850bda20341eb4efd808a036447040178906011406c808500de005c8c191291dfa45340dd80d311c205440bf818b02ee43048d29101034a03cc131916f03e600fc86e91a708d6030416b91a90c020aec7ba87b511c6112408f84d3234143762d284df03ba49bc09c4a018576180434f87bba47a3dd200bc483008a036404082b91ea6017c0fb8a011dfa4484470815102fe05dc84f87bb21c603c413881bd0f864b7491d813909b2481413183b9224a00fc00b4f53832e449a241c0d9010a01bc7a99187225a46648d9805f057e01fc8dc848302a206140bf818b22a6431c8da81bb01aa4602241c08501b246e4896807f23320afc0fb848322a606ec06a918d10dd120e06c804500f610048cc82bf010a0eac0f7859d231a3ce43de881d2372120c34e90dca373115c22e80c105ae46e28c6c60121bb4aac8dc4f5381b2021403790dd230644a48d1805f057601fc06b917f1ea605440c2817f0316453486091a5037646060d285af1d6f203c75b4f5381ae011406c807b04c645bc35192e91ea545fe22b845d01820b5c8d44f5383e60aec17387d50f62105c8d080431ea543765009127227607dc06b8263224a21863518860940301840cc466d804e08f22baca0105c2295a240c48103b9066601e819700de06642ba80b70172036406f866d20513cae1ba83988cdb013406981bb03ee017c15c80810cda1de495f932b048919b670e8fe103ee0ae422d902d07360cf43bf8f1502b61ed48158f6d09d6) (q (ReplayFast.packedGroup 6 0x41fc8ac81a7057e066442b4191903a122a0b6c3b312dd02463bf80b3057e07dc00b87a7025a05b4136907f0062019c3ae875f1db21dac13a8191012109b613682bf03ee020402f884b1dee4334079803300ce1d743af92db1db21d044718f151e7209d42e986f906fe064408f84b308fb1afc3ac834682db005c059877f0f4e11f483f803100ce1d743af92db0ed63c5419e8831219a05b48ac81a7012111f600b80b30efe1e9c15f884b0f66456423e8f7f21993a0e32a864c92d749941cf447d81e600cc0d2847c8f67021415f81f70102017c77b90cd01e600cc033875d101e1d0422b83b901820b2c3d991cd09f2118c8e54831835602423d3d1090f4e03dc418885784c245d2418c2bf03ee020402f803510624baa425c283054225ac8ba477f8166005c425877f10ad39c61d483928eff09943bf4d5ba5b23f825c1c1a703320984800477f87520b243bf83929373175c2f948e1857e07dc040805f1c862e4c901487b875a0b24430c393067a4a9a42bc2651fd11a0e3528682909716b480c47a783824422136c1bb22b102ce00b91270b5a401c059907123121e9c062803104d91fbe2e685ee8f8b031401880668f4f069c0d59147217a039c3c0c3ad259d02ce00b80dd010a16b4803912723061e048a387a723120b2405980351f6e45b2059c0cd0376016c03f80670ec61d2c3d581dd0182115c72182c1232a20440ed80b3231d1e9e06680dd034a3edc85e916d009a0274141896b058246248ca82f50fdd1e1e1648eb48f03005c89385ad23120eb416490071f6e45b401a8085256643e43b780d11d6a463a3b7d08b24891d561648eaa8e8f196c39446cb83ea09c490982208d073b3c34b462f8bba19322f8c683018116b613280168aeb1fec3de4489829200a41fb4483867a3c52240c76b0f4d11961e283e6868311e46ad433f8576180434f867c83b70b5c91241978bae193208ecb87049501be23a83f6807b479c23191e4802f01bc00b803d230e44b48cc907b00fe065c8a981bb018e076c8098483006204748638e1d0eaa441208ec4830239076e83d9187057e44b48a981a7018e3b7c0ccc2891095065e8cc912d00fe41ec1d58ed1202603140188197218e38740be9105038203dc77e815d236a07dc15f805f03d6079c2dd85b5016e02e48d991b72576116c3ae8e4310de01ac7938748832f0eac08e81552572441208ec1ab01e600c406281f700fe0afc02f80670eba1d7c96d8ed90e82238c78a8f3904e209d437c85d305120dfc7bc403d802e01bc0cb82bb007a034c0cc912920be07dc14382710f861d2c08e909f1c3a438c0ed8fe90062056403341db81a644a40fb82bb20be0a1c1388263224a00ec365411d81a606c401c811c833306640ed9075067e057c0ac90c11c3a440219fc031034e034c136cf7100cd091e187838083b70aec0fb81db006209b20edc747209238740ed818321120aec06981bb20b203dc42c833f06820564232847b03521e1a0edc7472092387482c8159247241b419b90590e8e41240ac923920da014c095419981a6076c83a900d034e098c0cc803b22dd066615d826322de07cc145819883b7076c24081f701a60aec12384891f85091e01781f701a60aec1238489850e069c13892dd0ede0252240c15103ee0aec1368fc3090241641a88e1d029a41240b084f12111120615d81f704da054c8248047048f39c40a881f701a60aec1088285235a09c41ce81cd0f8626e45c980b721163c520edc1f701a6071c15d805f03b6091c0178489090203942ba8e1d02fe416403d81a704c64b92244cfc31fc200e470e8fd28903034c2408e1d20b20a1c0d3884b04c643d2240c0d3038e12020edc1f701a6071c15d8247005e076c24480e50aea05fc470457585763a0c2ba8e710072098c85b41db81a63f0c14381a703b609c2244c1f701a60aec1318b83186216b40d386a3091116b6843886120d912067418575090200e47384481838e3a0c0dd807f01a6412486c828704e230c43e28f6d0f5612049644575850a212c01f9048848f07dc06982bb04da3f0c73881f70576091a136c0d3034e04761438780807b065c15d801700de00f4894905f224207dc14380c904e24b743b78ed110ae3fa201ec1970576017c00b806f007a41d48a680c91da2403408e815104da44041a88e1d029a3e44860426d82a20eac03f81c102aa057486091a51cf641d401891a304da203c3ae806b080210148d08055077e0aa61f3865f08a109b67ad84571e9e116c2cb91a6823b3b448068031075603247ad8f590576019c3af87650ed6238c419826d22020d440ba8e1d1f1e05348608027003603bc085810903560474047832305060a2c1be916f0e121bfc11e86df0bd217c42eb91a10aea102434d862e84db00c4033875f11c61d747b383ab00fe017c0e080f7248a04e4407833d06820cfc13691a301d221ec0fd81f3055243040be81ef1e9e16dc8d284df234d0aa60d5811d023e0c9425782ae84db117491891a88333023c3b6876f0f622e4c3a982210c6a3dd20cbd127032e460a00bc06f002e1f040cc9187225a466480982a922a6120c13685ad23653c7623483f69dff0c943cdd2770ffe0e7a2d6c483019a06ec2d680670eba1d7c3ba88e31dfa441470e90c701e606943cd4efd80fe1d5607b8efc8b5b00dc2d6448382be) (ReplayFast.packedGroup 6 0x1fb493b8801064e0e840d290f8a20b00841b88146a203427487cc1b120b943d60d281a7208943ae0d5906aa1c700841bd8146841b083410786dea1bb16d42cc474180be07cc3a050d981ee3ee2866c08308be203a863c1f304394306378872ca17b11dc1fe4293858a0a4c85bc20104f10126024807aa15b1ce484fc65b0d51365631286211b2942562b28e209b1f186c30f86171b1d42262b28e2690f321e443450878b9e17ba83fc83123e1403637f900ca0f741340ae9036869703a406d904a86870d0c35b834aa0eb18cc00b47c98ff61f22838c60f04a94036295900c9fc300ec7f0408fa54a023a836c65f0be541a604482cf0181417e32a8648a0b303c407b9038a05f0eac1c9502d87761d143af5019816e0e4a7dcc05d1f71404e02b802ca01b1cd4929500781c2061c03d50018e0a1b7a7fbc0b9016e1a527f4c2b903ea0a141384fe18516024c94d82e69fa71a841744fc3820e053a7d1c4eb08ea0ff27b8c46f1ee13e4616783929f1f0c1c4004f8b84d619a48cf47378e6e1ca2095c4bd0ab90496095801b02493e1e334872c9f0b1b8439987469d230b447484f798ca21ca27b8c3c707f13dbe39987288d770ca435d85ee9ed319643584f5ba4a61b342fa4f598fce0c927aac1c70b8922f621d819890c3218445e4efd8dd2175c21d855b1dfa191a7a9c73b06061aa27a7c73d0b813cce07392270b813c9e39c87289e231ce425185c89dfb19942b8872a9dbf0c341a34ed188761582767c7f5060e3e6231dc6690c7539de04c84509caf175c3234e1d8876156a6adc5db005930c603c8426972b0b3c1cb4b8390d61c324b7c6e3240d2546116833a90f721ec19348e38bb61764016487b8d6e1c32430c56d12a120c676983a08f870b8414647c1861e0e1a3d9c083010218f23d3c86d109d1e06436870c88d711ac25480c08c7b173c31e438986220e22365c2cf073516b604280db0181164e393844c8b230efc20a83f68aaf395c21f447f81d211fa240c0e91cd9112e01b80cf081201aa1d9c5dd0c8d0eb62c884bd0ab50a96083819c833f155c0cf426d8a6e170a0eac08f090207720e5c10d0339066625e858b0ab5065e080819c82db0efc27c806e8123194c0cb4063833a4ab4087855a802f0a140fa8c308013005c048800904ca40340b6914d02be056486091011c3a466a004c091002e1e040cc80c3039603340688063018a00248b3906903aa013415f82612286027414184490d9617b48b141d58b5a4b648ac400983aa0ecc00483ad04da0a9482c8e1d20fd0a960a8815d1cee4222136c2bf03ee3bdc14182a5054609c413687a6875b05441d681ef0b764acc866816323910eb60a88e770b2507568438fa3001205441d981d5222a05540ae90d923c23bdc15282a303d616f439441d5a566471a0e5c3ad0332024400b88310f66030c1328ff7018e074c0e581d51f86112c7f08e1d2031112e02682651d121f040ad902b20320ea42258ac9013a16e43e147b384ca1eca418c3ad0332005c418826501aa40a2418c2651fed0d56278841902960d5478e4683806a01aa0ccc3ad002e02440cc92d710621a0a42bc029020604141ff884b8c0a182c36f483182a220c407f814922b205949054831a2b2056488446838b5a4b64866815f22b116b62d690eb02be42522d6c15502b242b22c9c59302aa058c88b4593a12a057486d41998f02024400b83ad0b5a3fdc3d98fe903320afc0dd90191c3a3f840ad902b10620b241d4844b11c2115c341902f08c6164c816468385921a0a3e1c2a30e5106668149019057e066406e883083330afc0cc81bb0f8620c65c18fc28f870afc0fb805f1e21066602680531f86066480047b39fee3f4c0a98d5b203106660d381988f0f0b241844781812216b480383ad228e057c0ac90bd21f238748c44355869a0d543bfc3cb07921b7a1d6c017012205b60a88f0a814b039c0f34091802e024405285ad201a034406291a320ea02143c3919a816726d47ba40a58122005c3bf80d1018a029489d905f010a1e1c89940a581221dfc06280cd014a030c059801702da41a41d6907f1c3a21ec82c43ada09241fc1d682c900664aec3ae806d075a4b1c20881ef031242220b6c0910efe034406680a5018602cc00b816d0f861e048b38261228600d43d947c382da02443bf80d1019a002405980a5002e45640fb8ef705060a9415182710f862e4c78a833d238e1e9e1d9817d03d642142df416d81221dfc059801702da03343d382c907524b6443090ea8f670b241d487b308124c0a3d9cb9500d91e9e06887a70592021475a47a7a56621ec88a416d81221dfc066915901221dfc0598017018605b406891c7219a03cc019910910ae028c05287a7003e01448e0840900da1d747b392db02723ce426c85fd25cd1e9e05280c3013a0a0c22486cb0bda47023b7c46907f1174e20c83fc89670cf40a3426d867a3d520b7c0ff02de048a048c017012209b425991290ba6430470e910107520b24130916f006a1dba2e9d12907520b242e992d92201174e019876e896702448cd437f883a01ea136c091002e099480640918166005c3bf809104da0b241d48261057e2e549758067006241b213ac0dd1efd09b6136875d25b63c5419e8f6284db4bac03392ef006e09848bd840f089245f2048d1330166005c04880dd01ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6e31086231b394c663fa87818dd21e0239bc38b0e6d0ca61868328a62f127406053158dc21cd439452b7a56e1c32988c7390b814c3617c82b4a6171bd439643cf879e10fa441c8830e5549869308246a6130a04015843e8f4f1bac3d383e29b07145428c8d82a60f498c396530587be244a981c0e909554c063ab925ea5fb12642e052fb9bc619ac6ed52f5860e0caa976c6690ce23772974c11b0232269a973c5090a3e357a8c1d18310d53e3e26086de87473e3c1d152e581ae032a7b7c6e11edd4b8639c85c68e6f1b8439b47c18f82498479052df8cce378243cc8790e1918fe2e886710c7d4b7624c85350b814b6624e83e108a946268c491f0a5af2124440872ca59f074483f52c9966e046c6f452c78232046c4cd52bba4f247ba95cc2310bf54ace572862115c54aa628985151b214a9e11885f4a54b073c4fe52a180f20632166c207059a0a0294fc0b70502009c0ce529d83a2356294dc5130a2a13fc6bb52998a122862949c2f705694a06782926fa5121cb2933c2d10d294976289851517d54536068914ca4a31bd494041d5818e075277ec6551df90d560bc8354a26701f48994fd381ae3f4a42bc47710ad33f601d8cfc8e8b017c3a249658e4e2592863c035218d365630b8d94a48b0b24966523d8cb64b8242ec0d510b920460748810a0e30b5483842fb80ba0bea91cc07f0e261c54041929e9caf194c72b4e87859a3a1a91bc931246701fc04087c0a45b11e4915c2d1018148a623a84eb0b21489610c828e8f4f1e9c38652198bae194c2fa521588e60b4432186928d5f07dc357505da0ba44d2875c995132614644d25061a0c243ac89146f78dee1bb43798e5ea427286c2b38994a41f03ac07385c2a417188c30e86271c8d481e50a861b1421480e30a86230c42365a6c7cd911b1e362a047c031011d05be023816ea3c7178401651e1877e3c72216c3bb08593e0e1038f82811f03140478066a39b010c20185ed07a91a4632a85e30872191a347c68f017e1a428e5c6a32431471e028809c8a17141428585111b9947063b687b104411d6e3ad872aa3731ed47ba51b7837a034c7dc51b38b721ca2830c1b1034a41828d8c2e10745209e376882709c51d1604081f70e8946b632d85f4a353196448951a78b0e20ec3c851a3903e135a8d0c26b23dd467e33590c0a3371bb43865199819e0aec4078fb90eba0014033519583ee21ba8c7c60122a53ce615f8f38a31b1ebc3e9518990d649dc92f41fb83f607e43a851878baa17d28c1d2770655460621d8646a2ff07cc8b150d9838243628bec7571f3145ee32c85f29dff0c3477f42af855e0c928bad2f705cd3f8e1268b87027d3f567f181531fa945c6936916f873e45b64028884a2cf49dc193509782b2057c84b5163857621ba8acc1c124cd454e0f982c31ee945362429147a41e2062022c04501b201ea8a1c47707f1193e2ee864ea27702e405b8698a2670af40648e428e3f01740e287788d5f0afc12646ab858e0a5c103827a88671aac38f86ae875b10cc1d64e95838203dc0d281531d2944b629491fd0b8144962148636a2334464892899d02322bba892c1150236287a88cc9cd150a045c5fa4f598e72127c2e449df93be185c4ee48258e0e1b7a410c73d246d1aee1e986bb09ae1ae435e85ef11660c9a35dc821104a210c3f386ba9d2312f47b8855a92cb175c0488e910c8d255e21d8452922717542f943e38cce174431b43db87b60f8c016462f8116022431748459eb2211244ec22d0555225e44b889c816702cc03542a98116021401280190552113a483c567119d234e483811b119d225e44b911911a602ec489856d12960e6c44689650c6202f405d8089224a2572489c8972232234c489856d1295244e896891312ad44b644b91190ada234a489c08b0112024404280250032244a469c08b010a009400c8089116e234c46180911227195448948d3911a232405e80bb011218c41cd88d3224b1a547c5511f8cb21ca288cc56b0ad222aa88ac3030d614406332872ca1eb1a0435448df846a17d244bc8df0ada225a854c51d124f046493d488d8cb62232489c45308a212641f348f590e21c32459c8430fc5228e1868115064d2276451856d124d224643592771e4122360458085093e1142445c88b113a223408d8890913b045c08a88f49117222c44e811911550e4e37d925c86f30e4c05d88b3073600840a383791226233a1c9c8b30042051c05d839312260dec467493d871a24f2489c17502e2244a833c663071602140449066a13b21243fb506785ea0ac249ec22d0565244e042808711df24f488048b38042051c0bc8021029e444405d9115223222cc477839b122525a63779124922700840a79111028e0214489893d03ca25a482ed0d10356420249ed0f5215206ac8334913810a021c89a909d20ba25a40d881e5223d23be47788b312261bbc188812d017602141c9893d12420d1c87a8383225349e43f55127a4a221fa880d101223d44868908346a24b0d1c38691218eb221c288cc5670aca22aa88ac02102e2051a888c08b010e442625e8560a20b1bbc188832721f3487c1a34969929214544b450e389321722490c6ef0622499a477c8ef11452436423887e91df23bc871893691df4414477890d061a00840a3812d0176021404386ef06ea0e4c49083470fd6) (ReplayFast.packedGroup 6 0xb2506ca0d1412148c6b14a0d8a3a145450651fb8dd247ea3adc6e90eb5466602f91989ae34f6c6b893fb1b995106a20944ca8bb1c1c260831f0dbd4f66a2f945d27b149be9378384a7af4f5c63c52e7a5ce344c69285131a814b9e97385190a2a342aa2fcda51bda144c720545d8a3214546c44a379a4e159469c4a2b945628dc2bf8a2ca8b70e049448730a8b31fb443f41038206041436f541f8dd2507a0f7c0b903dd515e9308f20a54f175c32b92a6a8ab1bac70254538ad2307aa26d44d1a495106a208503288214744fc54518a222892a20cd170a2227daa1fd441287e146c2828d76a89f37a452e85051c0d5136696850514095076a0e8450a897271c2928bdc935f512c28c851d135d512e5b385251361512628c85251431511ea2385030a3a26caa23cb6f0a2226c26bad4470a32140c6ba54479ad214346d754459a0a143468b54438e06184aa20cdb3144e143c6b6543f942a140451a543d96f22dfc28289bc96af04cc5ab543b9a0e312c09989f4a8731ba43768e08a86f1ba43778ca6a86b185c3108c2aa8670efc1fd54318b9e18daa17c6191cb54d26374887d26914a460e39290a85b1c14309542b973a086461a54238dea508aa14c70126b9509e24c942580f214dc21354238cd2508617093c4a83f1bcc37a8c80a83b11c42ab541ba2da1cb2a0cd32d2615505e37e94158e6a14d492950e38e6a14d4871541389323b929c4c523143d478e2848daaa22b18945e545df8bbe478a26ac21909a93eae1cf849b271113967d584e490f31ba443c50878cb6126c88a47819e6a1e0443f4845908a421aa08c227046600b2a07c30d0dea211aa06c65b08a9502e3e587fea57b19a49f792bd0c712e0e32d845291671bbc5c144d589aa133c26888b2a8130c142538432a80f14742818a2ca70319a49c054059de220bc2c342af861a0aba9cbd3971b9d45be170916ea4e70c3408c83268cdb15a46ec405380a619b2297c6ff0a5e49ca2f7c3d10bdd500e2bb85791be15006936926326a92eae37986f5175528ae2bb857914554b5e96b85cf0c714bd610c92f5051d4ffe70b85651ba94c5e2b18bce891f123c98b53fd817216628fdd1fb0e194fee2908d6ca7f3042c0a544bf897e1b7a9fbc66926154fd62b193f38ad2370a9f8c2df05ba3bc29f7c6690dea1caa9f6c4bd27854fae2ea85f6a7d319648c353e78cb217ea0c9c1930e994f960258266a0031b8c2ea9000a7c708dc2fd53dba7b635c29f0c5150a32147450653df8a3e371a642c5650ad232129eec3df0be54f6e28b851b1b0d4f666e7851f1add4f5e646851318cd4f5611f9339861a1bbc1a252e7a5ce346a619cc39185a4ce4619525da4ba2fac60f851317f949769ea925d0a3e2f729eacbe30a322fca973c51f1a094a6e637851918c135c65228a150a26289a283cd7125364b9c2834d71a7ae35c49ea53d79b5237342868d629ae3140c28c8d70939327242b289c6a7ab361c2808df88a0f36cc2838d6ca7a71ba437786eb193d4f46291851f13894f3e2e886670c714746313861d185930066008c170ae6302a600c5790aee30028afd3cf23a216bc8af53cf8b4a168c8ad531fa63e114a9e6c2e1073d4f2e11b85f6a7931ba493d53c78e0a09442ea8612a78b45bc39653c38c264f0623b83f6a60b197c98252f5a5ea1f32725c6690c6e1acc3964d9b9b3615a42b58af29b3737242b68b1a9b1b366c31086271b19366e72586251b354efe17093bd84323bfa9ddc87123e14ee633286a89bdf15dc6f753b78ad62a3a980c115039a4c029dac0dd0139384e9da8e130ace2c7a9dac5630ad62c4a9d9d3b31506159c60653b38ac615ac54053b1861a49ea9d7cac70ac62b226fac57f1be94eb62ed82290be922ce4599086a757307c2b58a8c8b3f4e9c2d5859f27530e848b6926ca74f47c483f88690b4247dc93653a58ace2fc29d1c671269a4af486053538cb24d4a88ac73b22294e86636856318dd36de6db85630ace2bb26dbcdb70ad62baa9cfc56d15954e762b68b28961315b42b2856916114e6e02b83e6a73319c4378872a97070c3497c8b82a72f15942b48e1493ab045c4ea532fa5824cba9cac56915394e4e18686f90ea14e4618286b0a71f309c30c8c2ca71b15ac6e64d5b8bf617d41f28d5aa717045450e53898cca4d6a459c8b306554e1e3128d62a70b15ac5f953838ad6373a960d2c10d614e068b7930aa5a34b44358537f8a2a2b6a9bec569164114ce29986ff24a54dee2ea8e90a6f315a46a053778232264a9bac569163d4dce07891b6a6e30864993d32723e14dbe2b48ac8908315a469d44d58e1a21ac4209277210e1354195536d8ad230629b5c56915054da6383814309f54d9e24f85c6a6cb127c2e05363893e1a9a9b0c51923e1388e1828e22a6bf126c353535d8a6a49ca9adc2db08654d660f285c4a6af08649aac30d06494d4e39986a6a6a308448c3534f8a0614546fa534d8ba219c431b534b84b61aa29a4d1010d4d4d1e3328f52a68b1ec410e534185fa1ac299ec2db0559119e23385c0a67319c4396533588ce11cc35653319c6613fc6ff532f88e61a62996d24b11094ca637486f11c8d4c9e1868f4aa61302dc05c9308a64b3e64193830d18894c860e881cd147d460e8c1870ca63f10fc2338454a54b4a945654def8af237ba98ec1cd20fd)) (q (ReplayFast.packedGroup 6 0x63424092cd01821ac40f18e3692c31b8c3728515023630621bcc6e30dc21b941bc847f9bae309c08d8b2886f3234c5b7837907e211fa469c6e10dca234c4b0447f8dc20304a04953c86f32dbc66384fd0d821c7439186c708ee11fc27d93692a8254fc24d86b1060a0de406055418dc2550430a95450182550c2538b36aa87551403c9542aa8b1b8446755438e3a1b8439180c12a8a551c0739542aa8f1b840768305166d551638e86e10e460374aa1c6b1166d55063708b2e88ff11dc03c81130e3a1b8439184f9031a0dd42d6847f25fe4b34358953daa7a54fe37086e52a7e18546f4811b186954fe37086e51bbe046c61652ff8e464bfaa9ecb2f0c2a2cda663c3f116df1b845b784d11b652dbe26886e30e3a1c8c3728dab17de188431286171b62357c6d6849b0d4e1ac434082f91b5e2dbc10c946b198d3c4638e87231e213cce96886a69e23128c3b08f331e2128be28e8a2eaa77046452e55398dc21b9452981191859078e38e84a503c617225bfc0d716fd54de382835a870f09ac1c355358cae17743245533a5761ffa99ed1ef073e09a499e455589d6204a1e6c3cd0aaa10faa98c1970ac154be06792ea8473198411c9186aa5b08c433085f4a95752ac01652d188f24b42a95c6590d4d54a6133807906f90b9606782b903ea00d414282e5231a0872a93c05b019e0ae47785091a1224baaa92c6211645548e38a872889cb1bcc272872eaa434a6c1e080ac9b6f17746db551f88ba4cdaa8ec7b50ed633f2a8dc65f0bf5546608081050ab9545e34083b2818b03140354f5f85a20a02777c46907f93a767af91ee90571fb441583470d7a139a74dc5c101d217120d5c1ab1dde06c474d41ab8356069474e5515a09a42840d390b0a38300ec14591c119f9544e16b8694aa2303dc09c550f88821722a86c0f70335542e1068278a5ef15149435091a5ee0b927efc41323c13ec68488fdf1f9d2dfe15e8fb08e8b0afc3a24b57937a2d5c5bf55098096153c03d84230b91541e7168dd10a2a391aa82c46f078e0ffaa81c60122a61ef441e862a839f540c6a18a07039e2b4aa81d50316420734523550383ae07444d355018cb23d4aa71c65329c546e602e805f06911d163a291b89dc3197477054ff876e53f639386b0a9f748ec3a484b7290153e607f814a8b1b04648b344678b1a119c2ad5175819e45d403554f7895e22cc2f59326a9eb11642435447849e03023c0c5090f012436486872e936f511c4db8515136153ce5bc8b8b0a2e26f2a23c5230a3a2dcaa1ed447287920d62c3819b25a620d2a78c5dd0c251086181873b27d21ac435485f50bf611b42eb869922760b54133837500961082a77c38b05fa1cec1db54ed80ae5212a36c6f528d953ae2b48d1ca24f1bd4893926ca66f035c99b474d8776010c3a6531380b64c4aa74c0d705ce121ca73c81d0fb553960e284df290139b60728e6c82db104c0b643af81e606ec0cd420f84fa09e41078646874f0ebc1d38728a4cf190c933509182be056484854e38bae1922a6ad4d50ffd5386067806aa9bf1bb493e54dd8ec601a2a6dc30f279153669318f98a9af084413354d5a4f25342a69c11b24bd53461878382a99f19943ad54cd831e3c12a65c15307414f762eb865327b953261888344a98b197439d82fd0d513f4e15e8fd2a93b054ca624db78ca25272584cb091b6d531e399923c99fb032467e49578caa255a115c66104551f6602e87d8a2b306ec8ac487380fe21caa62c1bd2901530e202803700d153063dc876300ce001c7ba50d980fe43621d1c3a31f3152fe023807aa97b093c30954bb8be64eb41ed54b9871a1ca2a5bc0e91de552d618793cb822a49ea968c2cb2599360e96886a691bf175446f4d759aea162c6c1431d863e0c742ea83eb07b64f2c9ed4d839b0635a428f8dc8a96715dc93654b1a5821e3435354af810a022c2295397810e022c2b04a2b94564e5aa56d25d27b250042ed54aba7b63e3aa54c2f10d1210caa53c6cf0da204421f2c65907ca4f8aa52c2f10d0a10caa2ac70504a24f0a9ebc26b048d3f7e0af81531fbd4c8e12d835a8c1b183436f4c618ae217122edcc6127ad08ae2ed822b0be912462489322897f1c1c25f46f78dee5152a51d13b0d594c1e9838f20a88b09ac1c24d07a88a140c28c8d06a943162c095549f850a0e7aa4ec6810c91526e1428246a9273a1ca495499a27610caa42c08b2909525e39086a8a92b1c549ed8824a7db1b3c9f65493a886204a162c2c504f9209625e8824a923510c1fb548f8b2e157aa46c2c505961922a45c2c504f1522602b85f2a90f041c0a35485878200b2a31d463197e146466554638a2a518aa3fd47f21623f5c0ac9098a90704e4006880ea90303c409c547fa6863f940af90eca687054c0aa8ffaa5374d0c0564c61a536147c63047578eae0c92a3ec4af25f151ee93c92f90aa20e0aa3cc2d70d3151de23a83f8a8bf517c5d054758dea3b7aa39c0bf07f151c63b79143086551be07b91b6a8db4d5490f8edea6e7020c230937298c3316c630851518cd4486374912124e151ae1359456a8d31c149ed86dea8cf0b1c3095379a6f23492a32c3bf27f5518e28f8cbca7eb46bc8bb828523394e5e9fa9396a8c3042c36f545f9cc609ac6814f8f8e0e3e3aa26c64d0d0a09e29fdc319063600b29edc31d063e) (q (ReplayFast.packedGroup 6 0x2e141c89044888b0b5c82243a79d323a5c222904505ae0e9c1cb45758aea3dd27e1c81d266d09be137903b1d9f4ac4822426f837606fc81c904f09f23f0a10ec1f5050a08741378ecf29a135c66b88a0d941a4f84292851f143955ce4ca899b0a2a2692aacc51d0a463712aa8c65d05f25562a8ac99521e715944cc44ef89de13a436f508f89e613dc1045057a3e232620aec15d02c6059484746d5819a1b52829d05305120a1482b5053a0a60a1c87954f39a4a2b4408d8bd8936f26dca7949df93be278aa78c96d1451523e38384fa935326a4a478a690232298aa47c115022e2d024d4c9b11312046c4d4514781a2451ca7a52e982b204f289bc04d025144ae1618ef4a1070144aa850798dfa418634094f093ab267c5788119150d25b697489d5151d25767d083a0929f15a471a494b81ca52fa4a1c1cd283124f60eb917c81c7038c06048df882617ca157c6ef055d23261708e9c917f197c46f48bba3e2495c8f748b7810a022449e48aba0c25452453c23527d106be0d788a70ada15ac446894a914f22ac2b4888d116d06be0d788c90c4e186c45d88a70ada15ac4a1894b093225b2453c8a7260a22fa45dc1af119218844a7856d117523264ae856d1191419e43691f492db022c04283df089d06be0d780bd0116021c5848715291d06be05e8025035e40341fb941707fd06be44681ae920f0be435441af835e23a48339082919f195c31741af919e24dc48381af12da260a0d7c985130e02f405d80850112021c318826b0cd21a5489581af20f1420e05d8397120e25b44c18985017a02ec0428087130e1a543349083226e06bc467496d8caa18ba483c0bd004a021c1ff94a1120e25b2327c08b0112193a9ebc26b1d3943e65cd93d69fff1bec7e0c13321f1108632c84209f7f197c2fa4fbd9f7e3ffc7de82851f813ffe14382891ffd55c632f9186aadf20f43de556d850a410a804d03d0bda411a7fec1a703b93efe7df8ffd051640226adc65f1ab555ae7b8876f08a10c860158029064155a6ab48ab50ad22abaab4c56b2acf15b466555658052130cab1c19d0ac1558668d856b15854dd69ba8af6aabf15ac2b48aeeaabb55742b38565155d55765598cc98ada332266dd55d19b615ac559555d8ace158c55a4d31a75e15ac2b38d30aab702240458090aab30e3411682aca837506c1d054d5a9aa0e82aabc71d0a5a1722a9dc6e10dca30d4a9d8de8938327044eb811b1319225e3928723011202141588896aaab1c7439186b0aaa7185c528553996b204eaa58d4351846186c612539381a2033c7b952a9a67e184a896c1f303f20c92888c2f9247935fe38e912d01812dbe15d8f748b5b116c8a643798b9a4e4a0d5cb130aca2bda03acd7f25523592038cb6f06f254e403880750b5a06ac250953900e216b40d591110dc61c74391846929621124aa983f301820bc435482d71f02134c6b286171acd554e0d5911108d2554aa58d11129620efcaa954b1a2221c8c22994b1086e554e38e872301820bc4354868907f152c6391845322220f1c39184530e3a4c7ca5886430ed21aa2a58c6c50e46192434280c0a2231b8c36287230112006401280850116444432683e7263d06ae38e87230d620c1418192ff010e021445381ed03554bfe38e8723296116b637185190c4a147c6e2407596de0de4a9c84fd0e3a1c8c24f85c12582172403a858f0b5a4bfaaa7c6172a97359c56fc56d15bd01d638e87230b824b042e486b10b1e4b32038d5390dc2552c2058411080e553c038849f1ae101c6aa7807500e1553e3718f9b1d1a234e025817280e3234c27e86c10e3a1c8c363954f00e255440bb84fb04ca1aa40ed8f80aaa31b8c0b9554f8e3a1c8c74284692422030434482f10d5101d603a84a11d19552e37084d11ad954e6a9c84d112071b8c3708902aa731b8c26895390c4a189c6ea55398dc6331e6b286211ad5240e6eb8de90c4635b21bccb6f0dc61b84372837907e2222c4a9890326d2331ca9c53698dc61b84a83490392064da2a9fc07307c2109a896c58f22594da61f8888b07da03049b4953ea71347f42e4495389fa1b8c9c4851d2a963c444a98a492a9b186c525554b8a3a1454aa38617147d4e2627e86e32a823c44aa4861727123712aa4cdc70a462882663ccc7184e185461a55478a2a1474520553f8dc61b84372911912a654fc4d2954595ee04645464953aa82188430b895291171b9444555438a2a147452155079bae37a430a8dde998f1b8c3709539023229744b0c6151499254e28e8a509203009c12a437996de0fc41bc86e11202254c2688dde92a7240c268954092071c74391890292030de4480847f12a61c7439189032a7d254e37084d115ed11fe37186e10dca11fa480c6170c36240438e87232a82240e24d92c0920302ec27e86e30e3a1c8c26985151202240c71892c105e2104c35482d71f01240e3718f11164d240627e86e30dca258408d8f1118490de65b783ed02261b8c372837907e2331c4818617129e240408d88ba92071b944a988bf0236240a663c3f109fa0fb437180c103c64da4aa085152a0e38c430b8cc6aa0f1b8c370861b0c42541aaa0c6e32a82186c3108dd0aa831b8ca9ecdd50c2e37729b4c71d0e464da2663c3f100f20fb438e8723198e03048968e3726d3129c9c84cc787e20fb438e872309f2) (ReplayFast.packedGroup 6 0x3bcc9558fc29f1f3e3c7585009804203949624fc388521a4c77982b7004e09548388fa38caa0eca349cef30d2641447cac2bd1f851a4e23b8ef3056e008401380c10502410415c90430c1e183618286928c0f181c3064ef3a07e2e0e15d9043208a0adc96a4877ab0209ba3fdc1bf261115f630082c31eea1ef440e87fb0af9206e22e846120963e548244809880216bc06888768f6b11dc16581af01c51c7e15d81872076034c23b81bd00be107427b85fd07f23dc47d183b9077e41248279047219a20248e644f78576034c0de81f31eea1ed43dc92bf101620bc27b904f08b61c7c2d38f070106410482486431026490426c85450b0d13de23b84eb24520fdc82383b92399113e1658ef2843b13dc1e383bf089e13dc00f80e500f608740bb9036843b13dc1df9047078e2e0c826840708ea009407280c1056e007c03d83cb04c60dec80485f71b2235948228503103608748284b838b622e0c745421d830e40ec0de825f04c640fc81e821d231d13de23a8187207651dc1fb84d909d613e4826903709ee40fc3079051035e561c82c904b01ca511a82cc45d20b1561e15b82bd2b1141660de805d01a216bc34e840b102e122a27bd58720b2412c23a8187207606bc27b82b705765626071904289ef51dc2fe847507ee136427c9037037a41140688f0721b2410427b9038ab0f41648258187207611d41fb84f9206e06f426c94770bfa02c422e9051208a0b5c995811ca0b311d41fb84f920b2414440d9044a0b3061c81d9037037a4162ac2c01f00f54b960ad904c81a3034406a92e4aadb2d64977512b858644aaa34c5dd0c86184a99bc0d3019e4b9681d81871f75068615e81a0a5570d3c822521d89e215028c6c46308ba1184827904b209210642aa4fe384be3eea7e1c25b20850f3e0d780c120d20adc16982c9208240fc821808103ee3f8c7ba80cf22c61ef41e787fb081e0cfc82586331f8641222bec2c308ae11d4234846f0cfe413c8259049081e034499b857d09153ac623b83fe8c530b5423b8692830f097c0c3904b08363ac20c3c629030e06bc0708477243a41040608187207e0b2c82180d70d46098c0fb82bf208e40f48048043050a48248c682209d6340fc0c3921d208207dc31480e1030a012403d903d2012007c01791430bfa3ce43da87af04420994ab64187830e18a60c2804b01c23ac20c3d03f20a2411c9558187209a101c131813c830f41449559047207e18040c392e5207a402409e91530802100c3de904b107a16ec31494618e12150a972c18701c2107402452ab8d3e55da09ed03d2012540a08ec11d0279437627590dca43b11dc070808924553f8e0d7860125564142006c00d001e3f8a707c08103ee458a6bac6a125c9144e82880b708ba118c230904b209e4124275904d0a26177482f451389d60fc4920858b243a383c9ec86731aea367471d85131bc94cce0849460a61f4ccc2cc509182a205640a3903683fb0ae414281fd21214c2622d930ea53f0594977528788ba412a92cc15b236d191612c903c89ef067c23a90691d323a5c94f90491026156498484f7250e191492c529fab0a067c23a906901860b3c02e8e991d2e020c22c877b0f324a7c826922909d6411c1fb83bb085e00ac3188280a53f030c02e845901063bc43d5808902b616bc0f0839d033a4a7c7c8801b00521774a345585a8ee00a40ce505989b20b0c0728469043a1804ac2421d8f6a1ee47b687af040a04e400280f720b24114043826320d240f40609041059208748215585a2a60056131903c8027004c00a8139170e3dd2a41c0111ee9205e40c88172476520a968c0a7015e116422d845d2092413c828808b2a0a4b441c89042ab0726d4125558186a24112809c3c724090f161e29012aaff0d4c81b557d806a55e2abdc45d20a155e6068806aaaef0994821557581ae1a8c2455209850a0b9a3e4c2c104e21f2433e519588e20f32783c081232939b67c8904097330a14428481b81ca19ee0d781da8903156492043cf8146180479c87bd0ff60f3c31886332092206c92043cf8d3e18040d782bb067e19ec22b845d08c61184825904f20920f3c00381f720820b3c2408e6d20763eec783806b04961d9419e875317320e621e7c3c7209e1a7c3008665057608fc7ba87bd107a18b4aba8fbb083648149048555288641342ee8d75079d55d63de883d0c5a49fc442880517261f5417483a11e0f1ef496d883d0eba18b4977816510f109f634f8601057607c4040800f208228047ba82cf05061ef413e87fb0c6219f20f8c2bb00be21bc4c081f103ee0a0c7839040a2571804059912a903710fc23d8fc3069640ec0dd81bf10353f0e237860120d241040fb8f3914024b6c142875d207a1104823844b04c63eea21fc0af20963f0c21f481ba09e156481c443f878e11bc34f843f0c62121c19f883910353f0e8258601015e0aecaba9039037607040e1903b206e413c27c8175029a0cf41258fc30f7955d62ac904f038a0a9481b53e1a09617f415d80b3035e018416d8ef508ba116c828904f072203b41d3c1db208902ce001800f01650e462fe84750c1e40fc15d81af088a1204060904b01c23eec207933720920e9c1c853378106116477a43a787e2038423a90dd074e109a1c8c475035e111406080e11f76183c81f82bb0aaa204c27c903720f6)))) (q (q (ReplayFast.packedGroup 6 0x40dc02e869301de15c40e2845b021e3eec0c3841d087e40ec82684fb0b863ee440b885d0b4a1bfc430861b12f1043e01480e307f210041ff84d9002a40dc34980ef021e04e47dc820500065372087c02901c60fe42008069067a005481b907b02b2105481d9047006e047481f810f0277411482883ab2461047634991ed2082020498940e380d20cf400a90370d2603bc00d8027017e02e422b847508de11a423b8255209e41248259051207e071404180d1208a038c7dc8151021e01ec9588fbb02b240ea087d037080210fc8958fba81c711a482580d1002a40dc02e845708ea413c0e2869308de4124041880f0eba01a401484d90266137c1fd904d082a107482394c31f7501a600a903700ba1a4c077802900d2115c23a846f08d211dc8279049209641440e2808301a21dec0d1881d09b2038c1fd84010d3a53d2071c06908ea413c00a903708ae0714234904b01a203bc349846f2092020c0d187d902a201743bd881d0ef220e423b90510172006c2fe83ef00f63eec207869d091615e433f4069802a40dc34980290036043c1fb83f909b217f4034904b01c63eec0c3900901ca40ec03d81bd049e054408e903e81c7038c8218069209600a408783f7098213641fc8015206e03bc74c8e97027613ac82781c5027e08140cf815102b240ec1a585bb1cf612ac1d883b50e8d067e99b85fd002a40dc3498e991d2e530481f8ef30c1e0434828903908c6436209dc0e320864cdc014810f07ee130491a8015209a13ec83d813b040a1d8c7a140e380d2412c014810f07f20fdc01080e301d63ad422787690a2501a6014810f07f217f41fb8015206e1a4c068819f209e13ac82683cd1f760d6409d907b081a410c3c78205058e4afc3b1903f00d2001c12643cd830e08740ad903a86b300a408783f7033e413c275904d002a04ec102907b081a1d8c1ac419f81a200a408783f90bfa0fdc26084d9002a40dc34980ef1d323a5c0e2845b034601fc0069039207e0434779410f802a100408782050ec618347dd819f207e0b1c821835920f61054225904686b34cdc977431f8832104c83d92e3208d044600a80271d323a5c22e845b20a2413c8388641063e12041e68110858f008474c8e9701c60b1c99f8eb510360d64825419f8c1a3eec08782050ec61e3c95f84010d2612240cf9043014e038a306c10f0f2220740c3841b083a40ec825904d1012410c07187b52af5067e2008693033e01aa244d4e1033f001c122410f8802005481b80291d323a5c8228489014602bc0e281bd0382413c81d9039030e04340878fbb033e40fc09d83ff0c1a212c1a583cf879e414209dc015206e03bc26c84eb20f604ea306c0e320861a4c0148e991d2e0ffc2fe884b049641443de86a1103a4c3a0cfc0a3033d12268228401002a40dc34980ef0052008409f813709b210fc1ff8fbb0bfa41ec0ac8591083240ec823904b248a00dc06892d120861224351903f2626183c1a78433123912260598866887f061c20e92e52075038e0b68015206e1a4c077802101823ad407180c301ce412c7dd903b02b206f409b87d9040a000c3b1840f00d1067e00a903701de00a474c8e97038a06f40e0904f207640e40c3819f021a3eec77983ff07f21364275840120f654e4977443184b640fa1acc45920a2412430786410c19042e073903b02b22e1200ac10b002a1114828401582160054137d04302db0b2482240158216005409ed03f020f0b4c8224015a66e09bc083903900fe04f4827846302da3eec300933722fe00520b6c26f00be041c81c807f0d26390c3a5810b017e05b48958401091213c41a9c411209905b60148151028221d4977413da66e1a4c014801b004e0d4c22e84611f2a412c82485fd09f23c740b690130802411c7dd869f089604f43ae876525b61d4c419824b05ce18ac19e82830bd205341b8823c86a709bc822933704f909be08580bf016e041c81c8021015e070c0dd904f207641140ed818720a207c61e78fba8217041c81c802900420d4c81f826f0182030c1ac905102164124218903b01d24b3482181f10386413c27c83f7080210fa0f8c02104de0304218903b06960d6482892cd20861a8422e80c3208a0d4c81f8107207201fc3c281f088630d648288f8f08611e161ac905106a6180481f4431820e40e40dd8353207e0d64828860106a640fc083903900fe1a4c010826f0182030c3cc90448217411408581450735042e1ac905108c210a4010826f0182030c8228353207e041c81c810b0d2600a41ff85fd1f861e148274359a08a042c08480291d323a5c8e683590dbe0e6c0a2843086b30d6482251cd84de411408581091d323a5c42594789f8701fc0e18799a656219a218c5dd1d610d661ac839a84df0d4c81f8fc304de410422b805f020e40e403f869308ea11bc23b904f209241440e185530c661dec3cc84309f8703447e1426fa08a47341a8826ea39b11bc083903906a640fc01382812092115c03f869300be1dec3cc86310862154c23a904e8863115c2184fc388d2412a7cac109020e118c230904f2092490ca824f8f8212041c014802108c61174827904b091e490c78e435386a6042c08480271d323a5c12a8ef38c12184436f46938d263bcc74c8e971f8641243208f9520a11906014802720e2183c320831f1f1d3e567ca8ef29f87) (q (ReplayFast.packedGroup 6 0x40dc09fc1c1038a40e48278087027d0936071904b0116041c81f80b3266e00347dd84f109f24134827840d0b46044440c848483e307c4820824d20d24112126c00d1f76016c0599337020e40fc15d846f209211d482790cd0fa2038c825847720a21a84174839d03e241045ca904483e3038c825808b0166041c81f82bb001a3eec99b805b01023c1c72185fd0e96047482383bf03e2450c1fc9051017e2dfc1ce88e1208907c60068fbb0166041c81f80e320961d2c08e904708021054088411d806e1014abc40e3823a41448228469011600340f8408b8166041c81f800d1f764cdc22b824d01c641ec82290692082022c825824f04de41449089047006e019c3ae92db027b180479c408b827a413c822845d08b24144824808b03b509be127905108c2412494684570166041c81f9337001a3eec126904520d241042fe85131e72204c96d875d063d093e09e904f0cf64112071d18d20a2038c827845b08be412c82484452519038e8c69051049a40dc05780b3266e003491484eb208e038c825841900d20e4485e40e3801a3eec05780b3020e40fc22c84052092038ca82424d802a56040a784f9209e04f622d84632096414408ec1af0279041e083811c843b0efc016411d823a412c0c3c469027706bc060411d81660b6c0d780c1027600347dd80b3002a183c23a846f07ea4144827904904a2053c0c3811c840f0ae4904419f90ee061e0e29036816702cc821416d880a451c1dd95790cce1d74403842e821f424481d40b3886202cc82881af021e05b4060410f835e00347dd80bf1d6a412c34e857d03ee410414981f3207902ce0d782cb0f190036abb8263030e41440d7800d2096039423480c1207a043c99b81f314020a140594187835e003482580e5027b11a422280c0801b043c0069037002a41140bb8eda801b04f40c3903b037a4cdc006904d083a067c822827d04c6414438f903c833f116422d90490aaa413a006c00d030e40ec0de82bb00be1a8c99b81af08164c2482783cd00ee067c22e83a720a1067e15d805f239500360c3903b037a0aec02f9337010602ac0079049078e11bc006904d0816056caba8819102e2e4c3c5400d810641240409041030e40ec0de82bb083a204c7b884d90bfa003419e86cb208904f60c3903b0b5e41342d3904f0b3a062c275841d0a7904ee82186a3266e11dc2379051209204ec0ff8207207a41d4820413b88de412423a904f08ee414412a813b1fc60476207811c82770714abf411d80b6020c15e84571ae9044615d9337002a1d2c5c992ef09120544259907a81c711ec99b93e081a3175c2fc40a78cae0ad2051c413208e029c82880a304de40fc3008fbb08961d7496d8f39016741041679044814f1114051c1af091d01b6075844e80d306bc03482cb1d5501a681d8fbb2086111422b80c100d240fc036846b0c1e1a5a036c445025a115c74c8e970b32183c275908f04aa1a5c826818d094e0dac6b84069888a216419e839b20890056822806d002a40fc127932b00d100560688fbb00da17f4034833d002a40dc01480a7208a028c0e281bd0262413c81d847507563e448208f3925b61d74977840107ee13ac1a940a780d24114349806d0bfa029c071833d016639c482140b3802a40dc82280d11f76029c03685fd0d2603bc0149337022211dc08e83ab20760564a608205027213641fb840101663bd208ec06d0d26029c2fe8069208a038c8454111a66e029c822827d20a1038e16482cf2086410499b8f0681a34114087806d014e005481b8187207606f40719009209603442fe8e991d2e09941319043207a45fc13e807f20a240e4305860524b5038e2fe82c9049e0b3c821903f20824cdc70740a781c6029c822410f84be40fa053c0a71f76115c03680290042043c060906905ae144c8289205250d043e03b80e5043a412c22d904e81c7029c7dd8187207601b42fe8015206e006c0a8843f02b601ec826826504be098c072918d208640fc81e904b09ee4142053c069067a005481b80a720f605648c6813b2075029e07180a7015e115c03685fd002a40dc34980ef00524bbc20083f709b204e410294c1207e183c828918d06a5038e03080af08ae01a419e8015206e03bc3ae8f6725b604e426c810f209611649689049022240fc07190451ec603b2087c02908ae03bc0578015206e1d747b3813909b20fdc20c904d09be413c08784a50b31043e3ae92db08ae0084060813d01c701b42fe8f39208a41a4820406d802a40dc077802901c60ffc1fc84d9023a412c20c841b1f7641ec03680af014e04e45ac831e80db00a407183f9023a412c20d8fbb0826411c01b8419002a41ec20083ff09b240dc077810f209e071409c82050ec601b2087c11d2096008408790430eaa4112087c02901c60fe408e904b08363eec00a903700424cdc08781bd207641141a5813f83b60f3a08ec02901c60fe41ff8015206e008408e904f09d604fc7dd907b033e02bc0de903b208a49148218fbb209a034420092ef0d461d9c40e85a90915067e01480e307fe047482784eb002a04fc7dd907b01a20fe420084d9206e03bcab68138827f00a407183ff023a413c275904d07f2136400a90370d2603bc0c3843f207606f482c813920a21e443da881d1012410a08ec0d108f600a407183f908020ffc26084d9002a) (ReplayFast.packedGroup 6 0x1e2e0e6883123e91e1639c936689c71bcc25784e3105a220a3bfc6910b911dee1f3805108a11dc6715819516751da63b48e5b0ce239823b4c6690cd63962333ce5f1cca199c731475584fe09e42ee947280c7018c2af4747803e3c723a2cf5f05551c7e21d9531098a048c02a804d12ad1b5632686470d970b4434b46938d261434a2446938d26144428e8d5e8d2728242818a0a8d233ccc358467f80aa0f9a240c48120a6415233dc36906be0492322c23f248d190616982548c7307dc3a2460da4ca0d12305c56b14d1034632980d08c0b0c4497c45f18b961acc88086488b57022c36c8ed08b5349c443c88710b42492a2d3c52324e1168e37485990e5e21e444285ab249515f6893887d110a49dc93c88050afa3e622ccc5710b4204ac0c794d48afb0e8474a83828ae7224493845139aca1474507450b9bd215a471e44f7837a0772259c11502322b0a247c733120d12161ef951a8903023482990f1051643f223dc77f07ed11ae00e80270245116e05b81e688af009c0158d5b07cd113e4ea844f022e046c4e7444f944204545fb444b9f9a3f3c1428fca888b09ac9e7443f8c7242741c044318efe0fea1cdc739073510be37293fb25361b7a1e7c64d088e0aca006c00d24160f3c312861f1c890f3e90583cf1ca10ffe6898cc529aa2faa1edc65523010f3e2f4920b285d0f36015827904fe0b4434843c591c617da1d3c65b1e4d0e8e32e822f26190e6e3898f78872352ec9d688e307b64f8a1bfd35524c64c2a1acc73b0cba4d021a9c6850be10c5e1c693fb06750b3e0e6811507450b1e16386e90dd638843768df307e21ba41678e1b0c4a35f2167c6e90dde322437593c71c410b1e37586e90d6e38841638c17062e1a0471282cf27d208440178b89064a1f7487c8ce2859f1ba470d86e90dd638843768df30c4a0b3a1a5c2f90cba4cea18bc6e9062e38a218fc5191b850c5e37486eb1c421bb46f98627059f0fc46be42c78dd21bbc1af8c888527198c087427d8ada2b1a137c56d15b1093e127811702322a2a127caf5022a2fea126c24515d604545f84245822e046454041fd8a1607f428e85231b510876aa3954883fb142c0fe8df883ff126422a41fd8a16145c6d941f18ae638220f0ce11280638a20d0c1a1148a289c27f8a3483430684a038a1c8343145494c419f857e3c1a0b6c18f0ac210a49d1414f861a4f2a09fc715021f1b94a5c410b8cca538a083c0d3130103b61a384df24d9038e8f78f0504e21e7c0cd40c3862204cc2889120816749c443891fb100a19949ad839e815f0c342c6886b23e9028e0a694a6811710ec7414069a6ea15b49c6402f8cc208c48c34015808e0dfa006cd8f1b2a480c6d040058d1e1a5c239864c8007000c81f825b0009000e5c18002800b410c00190450572410415e9051057640fc1a791fe800700bc7678003001a01a404580ed002a412481d80b3206e3eec057903f000a1d747b392db0146204c7b884d90bfa520c42d4015816640dc006846108be0052002d03b015e40fc0599037001a3eec0ac8069011603b401780c300ce043c18f8005208e48448f085fd09b25304102885a815f19140599037001a3eec0ac8069208600bc04580c3016e4bac057904103fa4112057c7650ea601a4821802f0116030c8ff905103420e7480c904480d300bc7b19044805f000c05780b3206e022c061800d1f760cf4955903f0216000c19e92ab207e00bc22d904f08f602bc05990370116030c0068fbb01da4b445c284eb20f500be0599037011600347dd904b069603ac81d8859208500568288069209d000e001903f208a02cc81b808b016e00347dd801502b240ec1a7902e802b00540599037038204fa00ac003207e053c04580c3001a3eec02d8f1b005e00dc01a8015208d000e822800d1f7602cc81b800302b240ec1d5819e8007411405990370116030c0068fbb020e0e74001876307561eac81d81bd0daa15ac0f040038116030c0068fbb00ce05b400180e2833f0f5c045416d811602cc81b81bd20760d2c0e2904f018600347dd94c325de411c20692292099038e0719043016640dc04580c3017200347dd805b101e390c78d91990eba2e4c00384d925de3dd4200877081c7411405990370116030c0068fbb01ce40ec0de8b85067a0ea407180811cd9038e05990370116039c81d81bd01d6412c06180b9001a3eec02d880f1e361d74002803701c63ee4823816d2099005681e81ff011602d400a821c821f00347dd80370116030c0068fbb002a0474033834b021d05b626c8590829f01fc09fd039002a0672088c1ff078902ce04580b30602041e04583d72089038e206929e816702cc278904d001a3eec20880b309f2413c278904d001a3eec82180e3207e022c06181110f522064083904b08b6168c2424107816613e482784f1209a00347dd808b018603a481d8165037e16940f0839d208a0d4480c40e3802a0c5c059808b016e050c795904481670054ac0814e811707c40458475033e413a045c00d1f7607c40599037208a022c09f40b3849a038c825808b0166041c81f82bb001a3eec00a814f02920cf40a8824f0eba4b6c78a82450496410400385fd011254140f480c12092411c168816d20a1093e12680e3209600347dd80b3266e0474977904708024bca126d04503e2022c0068fbb049a))) (q (ReplayFast.packedGroup 6 0xd6e0ef87210a5a3caa167cd250ada2b4211dc1df0b3214b427e94a1031e16742a284d9071a0d6c11d82cf074a1aeca788f631e650e9608b8115074a2ffa167cab5104a3ccc08c8f6315f108ee1ad81df0b3214b427e838d2942063c2ce854509b20b3c55a823b104b2a3c44d889924e221e4418887123f6118c0e481d3100a501415e839e84770e340ef94a1031e166427e852d06b614a4167858b0e4a209455f8ae724fa1bbc554862504762caa412d27127923d8c43586bd06160c345578aad103e135c54883d3104a4dec55b4ab5934e262c7b1898e859f52840c782cf0d7615b45148f6313d51aee2b689c6859f0b3c1d283ff8ada2ffa1d2c1cd10610b3e0e687210e4e15b441881990852335493e82cf1f3222f435982db0fc6379c42486370cca1a7c3548dea86b70eb439081df0b3214b41c685a30a52049427e94a1054a063c2c5819907160df43838e91078e09440178ab506b60e941eb819d03ce006c2e38eeb07ce110c133821100061aec0da8fbb07fd1aee57b8a8d16521aec57245a38b46551408b811517f92ad60ef81cb2941168e51389a50236274a2ccc7211e56077e1d6838b071a077c7ca85990ad601a42b48aaf0b462b0a2ccc56b151a166428a8a7c83bf0e345d781df2ace2ad20efc1df0e0e0e2c1d687031f2a2bb42b68b1f15922c6454e861b1e862c7478d84d11f312bb60ef83ad0e061b346e68dc72a5a185c6e241df9f2a077c58d45e7822a3e3a0efc38b1a7e0e340ef8baf03be0e347e5856b14f9077e0ef856b0ad2168c55741df897a077c2ae85712ad249fc18785fb10f221f44429277100a0c9c1d084d1034a2bb20efc18f03be15c458d85e71f291c46668861b199d179e1c5838d0bce15ac2b68711071a2fca388c5fb2ad1179e2f38a83156a17ee93f928929a1179e69f856914fa168cab4457d967615b46f641df897a0a942ad83c70afa13ec388841507e214c420e838d024a10649cb87250e361c843938bbf27b652541d281df0e4e17ec2f343a5874a4c8a2f3c7250e36099c1048e1d0bcd2efe1178059813601625d7cfcb17e52c6e1d680688e6315ac55e4711897a0a942be84fb075a0da42a14599951a1cc4547457d897a0a9427d84fd031e0eb41c6857d275616646108baf1e862efa2ccc38d276e0e341c587308afb0e2c1d684fd0afa16643888ced191e534449ed25723e11c467b195688b3313f467587111b9915f62a284d90ad624f455e8aa715a22cec2cc857c927b15ac49e86ef0e1a21ac93c8b1b29a22afa58dc56b1e0a4e9c555493d95223d8c55447318ad616a453c47118ada01a42b48f6316410eb637f84bd071a0e2c39087270e22494c299900d075a55a449e8fcb0ada34fc2b4899b16422c6c9638f990fc61f7493b884923ee2e6c3ff94d1073e063c16d91090aba10a42b88e4b0e624ee46744fcb8ada4daa49ec93d143b4e1453e493d943a24f27e1c1d10741287650e856b2715287669f854509b22be457685990afa0dac54b493d9a7e2874576893d132928762b58f8f14393eee85584091f913e564ab937d15f1255e2b69382875b14ac1d686ff097a4e5c392871b0e4e3b4421d81cb033a1b7c00d85d708ca255c924829d0132192c1a984aa90bf12f442f4c1b983615ac54347118e421c4269fd5610ada4dba674cc1d1a7e33a458e8f8f839a45f20efc1df08a93de60e8941a847712f42ad83c7272e1c6c3938f792002461c11d93da9ef312f42ad812b054a11bc1e3948f0e4e0fe420a92b89ec74c64a6849d588c62752418c83124e13d0e37a88790e1a15c4435812b24f25332799cf33155e04644c74f33823604544f5485f90be156a2bec3110afa49b2795c4370332162c2e0849910bd3c9e2c588749e371bd439087270fba49dc8fb87ff0e5a0e7c78ac6651e0f0b6c3544ef59a92216c7294ee18dd252d2769ce3d253a2cda767c9931582075c56d485f897a04ac152885e9d57536493f4e99834a0e8274bc56d155513b627682a502553a566ec8e718ada2caa5c3cf05070223845c38f388daf1b6c36886d70dba08341668f5f0c2539b622e914c99071bbc3748c82818f06ec063485b83ae216a721c1bd25d110de21b95649c4b0204a934e11819e4bba56cc6d915b10e961d292a29c1f103cabe44318d8a10c2404c663101104fe331813e8c53183c3144015830200526fcc47521b93656aa093689b1f0bf477040c5806203120f1c53703c511ce23992669ab7055ca7243af834a0eba37bc7090ded283e32d8a0e97f31cd496e49b98ca626e25c2c6512a2d2e0e38984770e2a4904a8980ac8fbf1c543ef80ac96ff1944a264b5981923f8256cc4c327d92a260ab9342904b1c5441246f78dd21bda349c693287d28d628a9406941f1ccc9af4a0b812e4b624ead1a72901252e40991e108a1241e323864d08ee48aa063c0c71ff923860e095109123106c441c17f12951d5613c83cd0eaa02fca4883f88ab3156491744318d9a1b6c369843090ef197c24c83df089921d639c936490b70e8476985a690a31fb41a2484b8dc6447a416c2011ebd206e253881983d2109a40bc3110725203e379839f22da1cba404c3df2571201e0e683a08fb31bf42ea918704b24f0a3dec66b28311db69a2876c8f6b1bf4929479f8a6e4bf23ccd4c910a247ba1e2c22907891e36544856d17f1) (q (ReplayFast.packedGroup 6 0x6ae75581ab03ab289c2b689a483573aac8be81cd0355070e2b28b12837707342b38c15265a49fa0d3ca79151d068e6718567157d063668486251a65061e2e28175143505c634683b28287159413e40ef8716077c0778ac70ada3462077c38b0ace08ea06dc5671a31033674b8cac801300241b480da8073077caae400981b600240ef838d0716403401c403d97462a4408d8c3c80731c841ca852d0b92071c2e08571255a00e401e8cb910f232ea01ec03d019331042b38a90807b4ea483f8d028073071c2968039007a41fc89a93a90ee100f6296803d011f32242b38aa8807b21e45538c87032a44d201cc03918b221e462b40398a5a05f451b925129e64342004c0db06d2036c29681df255a00241c583952269002606d852d0e4200e42e281750012036c390852d00723a6c0a8859d03be1364911808f007a0bb40c3403da37a46d40c691068013036c390852d0072171474d818f02a216740ef84d9071603bc0669223019211a404791e5222e41a40e188e1234a1e3c3c892bf10760e5419e839705a60b5c8c88009007a479c35786710b1103360a183948193054426c846920d2068c064911b0386117c066882f1c4a05c2064c4d902a211a483481a305721c9c91184290c9a077c1c68283038223843c48791040a3db441d80cd0192069c71281852069069e230842b23d609cc408819511850326470878925a6070407b819b019211848f58811003200844a488fb0252046c86f40c991c21e247d482b921b203248468449085a477a0d1d1ab220606360e1855308be469c4704171830a3f92077c0db0e4214b401c85c51d3605442ce81df09b247540e18175221a488c470808f0f22472441d80cd8aa6117c2c340c7844a08bc016408f8e421c9c94683c724821e7c13b86490d1a1dba01cc0390b6e01fc06d852d02a20e34047805b018e033483590b108860a7415382a3226e11248b4914f228a4554077916503ea00d4816952e819b036c29685b70072023c063815109b203340b8818d20b623843c78205257e1d8c0d1907d053e4bac83741a3871654bc8379081053209641ca9077090641ca0c6c5b701b6023c030852d018e05c40c6815109b20e341c58443053a0a9c89b844901de1d0c02d807f221a47248ce9177238623841dd81f5006a20320b8c38b028605c41ca90d0818f018408984f90319023e01c85b701b614b40a8859d09b2031c0d381a3040a238404741a78b3a036c29685b70072031c079807f02a213641c587a90f4a48ec47081a7028605dc1ca901c834f3f9482d8443054e112488b90f722260eec01f874104be43ea0d1c59d01b614b42db8039018e05440d1808f834e06ec0d281dd01a6023c0bb905b0546441a0d3cffb02ee43b20d1c0f3022600e42db807f01b614b40a8859d071601740e081a3034e110c15382a308920da41ca8ac903aa45a48a2874d22c907560ee80d3235d069e0c7838b20d622ac0ee80d320fa4a8c84041a38382044c0c781510b3a068c83588ab03ba034c83e8295053e41dc0fa906e8347044c096818d038205442ce838b053a0a9c151836904be0e5456481a3228a09148b941a383ea07cc8c240c782a213640d188e1247608143d480c7034e05fc7e2829d054e403c0fa9004834f000c14e82a7218607d485c40c7818e068c0e080f700ba01fc0a881d502fe42c40d3824581a607720eacfc508860a9c224902b200a1d3481241a780fe063c4558443054e112486d90b90e9a435a063c08f02fe000c15190c8811f3f1415190148073036c29681510b3a1364141808f034e06ec06381d50f5200e4018923b11c2068e0d1817102fe3f920d1d09902ee3f5a047c5b709b21674296808d031e05440d188e121da05dc0b88ffb1156023a0d1c08d031e05443c481a30ed605fc13282631156455438b9144834748ec10287a90ec6031c3e28ffa81b72ad427c81df255a0e340928825048a13641c587210e4e036c1ca83d7072e2e54164833d03ce0adc16b85c91156110c32581a313862c540ca81a5049a28e48a7916b0c6645a20d1d0b12142426486490e121b601fc0dd80f701a611840d140db83be2ad4956838d024a209412287250e361c843938aed0b921edc06d905c93872aac79989c295db077c956838d024a48345764b15a246439489e912f227e054c9b94aeda1a244d4564c1a522b92ad61228598955f183c1fc84a30d2d2aae08a8117177929e62b38c16904b077c1c688250749286e74d8fa493932ca43118b36904b077c1c6887b2a2a209480681aa90f721ec58a489995ce1894595487b8aca2be21adc1c718c109160ef838d0a5609141ad83a503565454412d55d0dd21c3443592771f323d8c43c854b04990d6e122835b0a560e340ef8825139207342b388311829209641281cd022a45f4aae4825904a168c08d8f331ec6065450d48258ada289ca6d89ea848b077c12286bb8ada159c6e144b38ace37021d6c3a10ffe200493b886d10f509160ef838d048a0e96540856514f909161c6852b03be2be42b28b1313322acc163824524f90d6e29581df071628dc1c5838d0d762b1c11dc5651585077e1c6838b075a077c2c5823b06b6166427e83a515a62b445558a7913220c3c25993c8874b13f41d286bb8ada27dc5e68cad1dc234922ccc7250e361c843938e9b0f6e17121d2c56d1a4d) (ReplayFast.packedGroup 6 0x1bd478291ef031e09a42b48d87294216ac6bb8d9d095e3e1c2e7860510f92c6e6638b1b18bb15b495943c789fa176c62e858b03320f1c42f4e258bba022a70ecb1b1ac937d65be8cbc9b9b0c4437485fb23e241fc435886910e249440df92790fd2201423191ef068a0e7c069819e962b19940d5426f84de2c526c6c6650d7535d62b68d6c9803300456a4d618d161a34060446f8d46473a1d9c68b08de0eca68cc81307650836106827e98bf159c62f4ce983523b3a1abc2ed06ad338e05b82d500f6099a641c0b903cd25461c6895098c32fac4e2851117bd0c86190847a988311242e44c15977e4dda606c46b06750bbe18082ee98032b942818ad697c3196c24f877f8efe21d25dfc11b022e27125d7c56b1ac52e565ca8d6295b715b42b48ada97470d440a64b958ad62b525bec56d15592c863f58392963f07943494b1b8ada2b7258acad50ace3582576c56d15c51cde331873684df1594137448f8cba123a564cc6926e22db255ad48d01ba0c22085c2690215131621d8e1d0abe13140ce4aab8cbe115253cc7392505094e129942c82934ccc0a44a398e763da251bc11924f9289e0ac81531cd12766108921893ab4b6c3ae94e0938f42bc0aa8ff8938708d490c4999a93e47ba4c5c739093e3da24b6c30d1089252639c88fb8cba043a470c3db0db2387246fc51124e1230e323864d05a2542a455c3df20d921ee1088484907704cca364825861e49dc79092f90422172c8d648118e461c74354480d8d3a1a8c8df47c5859a0ab23dbccff0c4633123d2cd8d1c9a4c6c7304087810e0302333cc010cce30323cfc71d0b811e4639d92550d511e3e3768c828f1319743b044bf8fd253220fec4bf295506860fe81a08efb1c5436f84c3898a130c01647718ace36fa3a6c66303fd1d1639a84bd0dfe162c0c3c18709f513fe2eb81710da912a625486ac857f47cc71e8e0709fe37a2138c56d1bd107de0fb82bf04e11d068f686488e2f140ca2846bba446510a35bc08924591abe03f924c8ccf30842bf8c028c1b37d471a45fba3e247e49854599a8ee488a2c4c4bd09f513e612789a302362742241c48309f2278c28189d889f3141428e8c808907275c635851118f1117622e8d7488bf47a434f91ba885b397c73286151ca90ffe5cb8b9d0c2a2e3a1cbc7690ccd0ade39c849f0d62114406e81de84fb4cb48cf423b8da21b6c30941df88a2471c22641ab88763e8a0d3c60d074106962b38c12823f07440ca80f78fe23c12077c6b722cd0326590851515f1023e2bb88788073158c4cc40098012077c584400983be13641c6838b0b3a002427e80ef035640340478039019203dc0d3823b090649e478281a5023e1344575411f89fa120c93c8f0501e649dc9aa803f0622134408f854b2751047e27e8721038e05842e2811f0ae21df48938f67293909ce390824d8b8217242b88396847703dc11d84d115f108ee26c872109fa044c0d38395085a046c13987eb0ffe0e840ca9339073e4ab40e38ea7047e0b6c2e488ef042254a42248d6f080e44c20d3c1a7044b0ffc54741a789fa167424192791e0a06942688a7c834b0c443779159032a0694126941b2752275449040f78e4213f426c822501ee37b408d8b3a81ef168c0a880f729aa4ea413e854b162503de188859d038e17142b8926d22e2449c43e80d3037a527493c923b1e0a1ea413e81dc8193023c07780390622002480681df09b20e340648225064e1f7493b91f70fd22e6c3ff91ef1e0a48cc3b886f522fa1cb49369475073e118c160815b28dd032604780ef00720c440ef8721001213f480684d9071a1c9c14186ef01ee117c0d3848324f23c1406481c70742506c11d8921100215c409687ed0b82488c1a284a307e2237c3009435184503260d786ef062213f426c85c50b9215c48fe927f047645c489382b701a6056c470878f019213e2241c7210ffe21f41d0835b24fd117e14184d9001203bc047803901ee0e3422f86270c3618845f3802f17c9117e14184d9001203bc047803901ee117c37783110e4213f41c684830a4a189427c858924fe15c42e281c7074224843ff880124f21fb45c383448b1330a40178c2e89f30c4443e887f24f21fb41a28b87068d120e14184d9001203bc047803901ee077c1c6846194f6159c5f0445f871a1c8439386170c3e2fa45f2842b84620be49f386a9045648647b484490e8903de3778311220a0c9c3ee92770fd22e6c3ff93391e0a0e841cf82bb22b203dc0ad80d302722e1c3c780c98c362df2047c0ef071a06ac0ef8009201a0324047845f0ae210ac2308eab154e159c64344618856120c08d846118f206942fd445f8e4213f42e281c708be10ac230848389a22a5a230c11b18da0654a6a445fa2fa10aa216c31124ee49e41938f05032a09ca215cbad0ace29da1cbc1c727510b5e6b7856d15cd0b4e0ad8fc685331c84a7e427d832a370408d8c1484e7370c08d8c16848b1aec43d423ba2fa0e843fe91f724fe08920d5c3690012077c1b581ab0d76269c57c851d167506ee4b694f115f204545ff41ab871a077c00480ef06d606ac2d181bb0ae249fc4428805074205840d995148377002427e8598835700e4077838d0716077c004836b09fa1c840d58571143506ae0d58225037608be4e3856d131506ee28e81bb14f9089660a85671519)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x342c24b843305b6171c0e392b69b1319948fd4d4d977618945e043ad995e0d8c1d68d0715ba0d8c65783ad129e07e41b4889923f619946a68d0a913315c43ad866508ea342a1d6ccaf0e120eb41b48692875b32bc56e836303f20da41d688990cca342c23a8d4d892e320c970489995ba1d6c2b887090a8221d21d6c9f9113204540e683ac9a170944382928f0476184c362847a95a7349c2b68ad28f130be43c44b079b6a15b45834caf95ba0fbc1b181f918bf1ce40d78e230abd2f8e5f1862518312f7e5ef8625180930865ee862517e928d65f686251851279e69d86251a1507e64f381f91a2e28d44f381f90f02346a51ac9e703f2349a4f3c1f913ce28d46108dab0c4a357a610c1f90f024e1c0fc8dc4980738d43128d88946b279c0fc8a179ade18946ec49f9949e189450b49e786d21c240d08add13ce49c443888051f5647ea4f3c36903f2373c6da919b10e220149358a28939708447a5494f9a2a18946a641f986c607e44a7835f26da18945f68bdf0f022f8a4a7c369129e1ba47dd85691d4d253e6fd894e83f307e44e5835f0ad22f424e5c1f918be0da451a89cb0dd249c443589e7195e28dc4fc49e7895e3b3c7e289e69397281c7678d2e83f3317c1b48add0e0a0944830835f1f761e340fc8a35184247ec33292a3093610ca0fcc2510bfa173c384853f146a3084374927110d621c442688050f6615a44e58c03095e21e4418839f25f2462c8fd84630b0a074c15d81f910dd30862b48c209bf728d42b48a471d9e37ea7ddc569146a3eec5168dfb0dd23f3a7ddc6ed1d9e3f1c4f64c5d8faa0b9a56ecadd18ba185c3108ddd0c2e18847eb4c5d9f762b74312862107e235ac312870918b93fee3108ffb200b372c2b58af49ffb15b45454ffb8c422c762b4856d16393fe62b689a29fcb15a45214e1f8aca387a7f1cb2d1fc315b46ee4fd78ada2cb27e3c4af0a06466c7e2886a9f773eec7e38add0c420d7c7d44cdf8ace337a7ddc36315ba18847dd836914663f843108fd714653eee56e862106d21c5c56e8fc70c420da47dd856d2336289443881cd24953f1e56e86211f8e2c0a7f0c51d1b613f5ea1c8db11f9f04647e6c70d230649ec43585ed0d7a468a7e3cadd0c420da47e3835f15153f1e31089a30a223b3c57a4fc5a4ee0c3c79085eb25f13eee5018d231d9f12bc08c86ed233621ac40f8ecf230538de71b85691bb93ea62b68bfa9f4b36c46048a33146e33627a1cb1f17f53b3e2f684d6963f15a460e4add9ec6186c58f8f4315b92c7e7678add0c4e2c7a56ec61b15ba2c8a7b6c51d1ba12b763138add1d9f0fc47678f63964e15b46ea4f538c363d0e2b68dd09d9f0d8c7674f338a22140c50f4f2b946e2ada767cecf15fe15b46d54f1b8e42171a775c56d0aca2c2a767c3691d9e347450f8dd90a2235d2767c56d1d9e2b2a770c56d15093b3e281856d1aea2caa3cdc79b1e413aae1f780c09d4f28fc51b8ce49d3715a46e84d858ad2287a6bad27110e220148fd8d638d3e0e7a674c5712a3115e62bc85090eb52ebe5d78dd0998f557c65fcb170ada371262fd55f0ada2c5a5d7c56d16452e566c285691ad504060808122970f2b6c5ca4b1f8ada331a58dcae30ada35aa0ecd4b30aee21f49d49171280249e40ec801723dd2b9e03a8ae19aea2b92533c6811ea5248639c865b093e4d22432c3030abf196c99d4075963601d42af886515c213f41378f27163e3d62432c4fd15aa248428e886521d5157e16b8e970abe299a570cadb175d157e938886b24f23c140c792510ae209bc09588130abd299e58d80751d2e0b5c5338aad8ada32f2533d27110d62ab48fd8665298a49e45338f0523de09ac0c7826915c216ac137486583ca3d621e3c58b0b1104be39c85c480eb2c6c09783c705ae2194a318d710a0e4b9c03a815109b22b9c49081d10ada358a490d37f15a921966fa8c5f197e3a6c2ce84fd170e0c4437783a12752506c49080f7034e1ffc30b846309be21940ca92790b0e47bc41b8b931e7132fe62f856d1ac9317e27e8ad515ba2b0428e850315ce2e1e0e38f5895cf0c4437783a11242069c3ff861724f22e1a1e3c12f152a316c28183c718bd04be74b86ef025e1c34435927919d205445738cbf1e0a3b3c69f4cbf99562ab49678cbe95cf2b9c68a92cf1b1133a674b86ef025e1c344359279072a150c0f58ea722ba33a4782412f9d2e04bc0a882d724e221ac93c8df51e0a3aac767d07f035221ca755cac11d3715b4682412f8dde3a6c938886b10d249e43f48ea706223c141a38eab20fe04bc0d489929d57063c560943b032a5284684412fa0fe07340978ad49d4f32ac556931d13d13a6e5738d15263a285a74bca950ada316a748c23f0cca510a41ac43b221104be18891f124a217ec418896910e621ac23181bf10b6030c09792790aca20d41c14873862247c492885fb106225a4435887108c649e440291ef07060e7c15c88729c9706fc231867503a61594a024d97a0fe21e46c8c1c71b2128de28e8a369b2315c43c24d7784d64b5a25ac57f096a35da6c3c1330afe449a6bbc90d0bd65002439c0d310e535b618886e90e1a49ec890886b10d2046493c87e929ee2e1c99c4cc58cd250c258dc26f163636946c88da118ce33146b686f51b0e1fe46bb4d87910a1cb48cf8f870cca365c0d58d9c9aef) (ReplayFast.packedGroup 6 0xda4024858f13ce187c1e184fd0dd614746b581458e0e06bc32f83dd072205141e346eb9ff228921e1c049010e163c1e183691186279c375861f1326084434788e30e1a460c435811924ee3c8438848e38646238a4c9c8c3010e0f0c1b480490b1e279c30f89fd132614742428d6a93271bac386886b10d221348fb8a431bd6378c9a69399085215244c94a438e1a21ac40f811924f61af451cc4d707a2546a4fec4851425279e6ee8e5d14a20464374851d24fa33da4c9c1991b7d238e5128a5f14ae284c3388529024a13e487048c3810e01242c788e3046a230c7a1861b1835230e04388e3042201241e183690b1e230c30d821d13fa1ba44c9918323f604643348dda932728842b48a409187012404383691186238c11a82110b1e38dc3758993049e460a4c9ca430ad22892471c8e3090a021a461d5431b96148c51248999c3e37721e1c7070dc606bc38985d70ca648644dc89932a5a4eb444c94ed0786230a471c049010e163c471861b0c4e279c6c048e39c6e187c5ca458f8dc606bc2ea8251278e0fc41f98b8307ea51741b4858f1132194c36c8694913308dc114802c8db30b2c9f5889919c5163e0d79187275a08dc01643dd87be21dc4dc9240856f175438286e30c260fbc0a4c7052a260524a9b4049810e196402482b70ec2128c53c81af072200a439c92c107ba3ac425187390cb214a42608993028a523c2c78d8287bb0c1475542b7810e012439c86590856021c02482b70e721b8c2af8ab1060648641cd8235071d0ade38291a90baa09441ee93c327d2196439c849f0d623edc36c91a900ae17541fa86e3035e52542ab82b680930124471808693271b8c38985d728b9238e1ef865909364c1424289b907ca4ae427a87c78cb2115227ac09d1f6e52621fdc51927bd0ea65598de083db44ec0f642538e760ea49dc91fa80930124043865904a64eb41f284f500520fea3c5c9930ada282227ac1af0f15094e27a8049010e19640d793ad07ca094c0a2878b805a238c1ee917a84a7196412945998ae2533a27ac36928c1094e129917b06cb0f740fe42538bb216620fecf71242251c418282f903bd04461818a3880930124129808680931c2404383f5022246a49f48057035e0f749ed83690a8635c40fe95210f8e0f5c02441fd80ae175437181af045207f2088c11104a746a42ea83dd28a904469f483650a8635c408882630f8d04460d791a927d2015c1ee93db0dc6175438283f50e761964800945d03fa044412984f50d1254dc06083a918051cae7708bf486971ce41a5466da4e221c4402886b24f215cca4d839e83d3187c5f2408783d22b74336872b0f120d8c0438be10f1528be7998a2f1b551e2e37b8739031a07e42af865b15620adc33284fd05b610ec630878b1d29318668e85651a65317e4ce856d143d28c69cf8d1c93df28c46d6851114411e2e95b8d910eb507a630b8add0cda1cac3c4808713de2f840f48c5f15e236b43c58a20946314742818a3098bf185c0c681f90cb62ac415b866509fa10ec8fd909483d3128c39c853718624a140f44be195ba19b4395852903f12f7e2b6899e956715b459849ef8c2e0d8c04389ee8e572acc5f0861f1b2619b4043836317be2b743958c2189fa07e25f0c08706c62acc5ef866d15ba39246c58dd10a321cae938886923ee1ba439c818d0abe127c33282db0e564a4495b4bdf9a8a187c6864ab38c4a021caa74ab18e72063432d849f265e0ada4f7cd1f0ada2b32336c9ef0cda32fa506ca3f0a2a287a336c9ef06d219b4506885b1b0928361b194ea940315ac57849fd9c7215ac59849ef8c2e021c4f789f5963215b46e349ef8c2e021c2b5856915e1279e2b48d66938b36e42b38aee929f3a6c71647558c3e3922306c60d1c15083e107864a8db3194434086a68bc3478c6e245df8e4e525a250c65b056d0eb6558857f1565025e228855b012e130a1d1cd730a063592043c363075a0d7c04383a317c615a461043a387460eb4043835f146a1ba4938886923ee44040c68adc87470eb41af808706d20e8c9e88be2874713f456e81f9835e07e2124c51d0a3227120fcc73917c1021e56e81f9010e0fd462f419f9eaa0e82043c087075a0da4506408795ba067c1248087031b1ce432d9362810f067c1248add03f20eb4043818d0aca0b6668286251a39021e34486870e7252842af8305010d09261d6894f06d21c242a1870504a207e456e83ad1b1209241fa94430bc21b644f381af09f6051471185df0ac606341a884330db2156c32d844309424a3435482d90e420e8c3aa49e993fa18944fa419f833e07e41fa8c5f15b9224e39c855e90cf27a431289ee833f0eb46308bdf033e09262b88878833f07e41b487090a860944a2186d90e0a13ec1a88add035e07e412883f506d21c242a18e2324e221c4402886b24ee1f2c2fe833d1126462c8d7887923f649ac1d0805f058644b412480d308c606fc5008b93033e219c899922512e5224e384854324e221c4402886b24ee1f2c8c591af10f247ec1d0805f058644b412480d308c606fc5008b93033e219c89992251125318633291fb17bd300e25086b097bf0eb46018569142d226602b93e4875b0fc40fcc70906c632bc1d6836906be2f7c24b81f90a1a318224bd11517a507e656e8363075a32bc1af8a3511321ba40fc87391b12)) (q (ReplayFast.packedGroup 6 0x49dc8fb87e9100a125c573862711fa352224bc927040a0d849388871100a21a43f491f710d649dc0a8828309b21a6c24b88fda4da219e2fd846320fe0e7c0df80d3057a0b9c3ea923b10ce23fc47e898090cf497ca409474892f249c1ba83611a3a125c42dd27110d649dca698aca86c301246318c710c4e32540248360840b01244f78205142e27e428e89271722393c64c884193e233d2102c9ef0a2627bc10284d9124e17f41b7883193fa012441889cb13ce26ec420859d10b6468493c892090b732d44338931125e17ec83f8e4b10f120c662989dd123624646388c9310f2216c4188e4b23f527f6024870900ea189c3d28c95171a33c44f8d1f124ae46824f7c3710409279e5b08dcd16b5272e024870900ea18946668dcd05b126ee6a38dcd19dd21064208dcd274e33921b0c56906c2322a102c049040a285c51a89e7139627e408c89bb231232624ddc9bb13cf1c2c28c8d931b3e13545b649cb946a26ec6c986271ca615a41b08e34937701243128ac88a27249c46f8512932731c44b4c56d153d249e02487090c4a2b9a102c0490e12081457348c38ada29ea102c2050c4a230c46fc5250a32287a461c62511850e466128c951baa0e4452548c3809249c4435927911861e345d88b4523423532461c04911860c34374911924f5230e938886b24ee21ee4ee8c7102324c92102c0490e120814382c70515cd1ee638480748e230c3410c935706fe5004a3687dd0cca15c409687e90c8a1aea382c4fd0c4a189c28c851f1baa07e46e2420580921c2457384d90409138e0699404840b18940a885fd009249c4435886924ee1fa41ba91fb10f21bdc10284e31a9908169939339061a4c948a989690f72071410294808def31146298bb10cda2d4a271cdcd17a50e46186892686c314b40fc435d8bb215e21a7c077103105260d78e2302910c765b3861f16e9040e0818122856f17541df93c2829312447b441459f962872043c34f04cd01260248087028a05241b082b7243208d41ae8bfb17fe2fbc30d8511063a2fda1aec087056e26e41b081490a3a0e4427183df06b9138e1c8862706c2147404382b7243208d40a4831d260a2fb21c8c3610a3a021c15b89b9243208d40248149186e0c74615861f07be2fa218ec0871b124f1a15bc149028a012404383910c36189c18e835f17ee0adc5ee431d86be0e4430d8149063a15b4543439186be021c024814502920d842718c2b1812187c5f483df186e30ac3c686711e8626ec833884e86c30d8446f83910c4e186c043836113720f7c37b4391810e0d844dc9219046a01240a483911856187c1ef870486c3012418e836113260da45124361863a0d8430d836917bd1bde1b48a1086c30c74043804902921bdc30f836113a208d44fe436186c205240248145063a021c37b861f0e0a238c58f470586be2fa237bc35f185505260a280870292186c31387050e2248644dc821110f61bdc36c89ca90f7021c46187118e0a05440a486270c3605140248087063a1bdc4f7887b0e22186ca5a8af0937741b443b85cb224921ee0a889ef0dee046451b91830422121466047058e0a0524313861b028a021c4dd89b910f6272e1ef8d6690f7175c43d89b893771c140a4831d1327186c1b48a2089c7175415b84e28e0b052438288df010e26e42eb952d07be48642eb86270c3615946bd808b07b60b4485b48df810e230e2eb89b9028a21ee1df930528a91df61ef94268e0b052418e80870e0a1df41ef861b284e2f7a3bec149063a186c383c5690ada2c62382c61b0c4e2b7a18ec1450092021c38282b7a78e09445c181af063a0da415b4705810e17540a284e38af251520a4c1450092021ca1c81492432084427186d91bd636c4288857319a11b6608c858f8a3a460a271c087029226e4024839109c6377430f83df1ad5138e0a2804909c6140c2b68b0289c7052404389b90092138c30f858f07be368a2c7c08713720f7c0439219042201242b98cc289c705243838391810e26e490c82370ca64eb42eb814500921b8c0d78705278e19941df93db0efa0da451d8a33144a297c2bf850309c505262c7804902920e440a28deb1bc64bb46d8851123f5163e0a48391028a0124a1c8087023214742c788c310f6460a2c7c51d023250e472e8e0311be12bc8c189e710d505261c88151028a0124a1c8323010e1b8c0d785d504a24f1c5c184770d2a0524185831d0db23e944e591f4872301242c78145010e0e444c98ddd0c3e238c6b549938e0e021c46188e3aa0a21da461c61f00922bb2383c0491fad0e462c78049028a1c1c6e58deb1bc64bb41c8470780920da47f2458f828a0124043802f06d228cc52f89bb06c627c4501866d0a0628922bcc3bf20d90e462bc8db0828b051404380490b1e230c1c8861b0c4e290a0a2c709010e01242c78369118605141c8862711c61474383835d8c4e186c6cc8be706ba35d46874391809205141c8835f17f50e4604380491186163c7f1861f0ada1c1c5714145810e01242c783910c36189c4618993147213f428e81451acd28e64c983910c4e186c46180870092163c51c8a438e0e359a51cc0870092163c51c87071b3128e608c86e924e24f248c1886b0d7a279e108881f1471264e04380490b1e0e4431388c306d21c24471d2070e0f14a40a243c38cc220821c8c8c3010e) (q (ReplayFast.packedGroup 6 0x1fa405781f91b922dcc6e794010b9e1c44a3a875109c236a226ac56b09aa157c27e80af03f208645b9455f8dde4ec40d9907e89ab2d7c10c8d1c87f72d446388c75043251ac61e421380ea421c024856d0ad20fec1098a77151e157c541421380ea012426a9327061a1bbc2b685fd27621c34266886b10d221c497c83f123ee1fa440285eb042513562b68a9f15462aa453286e909a90fee1f884fd0a0614540fc8afc86cb13f421340af83f2331a03ac07506ca02bc2ed43658c4e01d430f80af165a189c30f8fe080eb02bc03a83fb15622e1c03a80af06ca0fee024838d0cba554411682f923da0ad4133837100890d9630f862500ea02bc32d83fb129e0d9490b43fb815e2ac203ac0af07f6176c03a834b0af110ae32e842a8af32e1c1fdc0af0c4e187c7f18075015e15e4a9682f90bb251c218eca011b8d01d61fd831d00ea02bc61085db8bb621ea03ac31d009201d43c68b3f174e27c45dd4075863a02bc03a887b015e176e56f861b15d901d618e887300ea2d9c65e89f11ad101d618e88730dde0124384807516fa4ec4386886b099a209218ec3fb015e189c30f831d09fa14640fc8ddc863b0c7430f80af00921e345a38bc313e22eca18ec61f0c4e02bc7f180af0bb6187c312831d2312219408d86f71645176e30f80490bb521ee6b3861b1ad50fee1fd8b8690e7012474b43fb815e187c1fd861f015e306c05785790c3e189c02485db1c6e1bdc18e88658dde4624993870d023621ac4388a7115722b3493c880513310c760578ddb063a27c466746f7a64e084421045db98e615b455045798c3e18945d7421384262caa1e3c51f259d0d6639d8864846f47ec59541498dd21cb2057c0af005e02bc45f81490af22d9c5ee804918b6176c108935506b235a20a4c0af117e05242bc862717f6012463b80af15ea55c41088229046e15ac6e585d5264e13f428685250ace36c45128dbf0e0606641e3906d028252122bcc579015e08d42ed45a9873e45b47c34579815e16a438480490dee13f42ea8adb0ada09bc600857910bf162c42f46f7918615b437b8a948b53012405781490c4e16a237bc6f7264d16a67fe85190b5120c609280028b5316a437bc2112ae1176eab880ae8b534c9c2c4c56d15490526057802f029108163ee87e9248d052605793e9046a052427e87090dee052427e80af27d2084402481f90e0613f438485db295a4f6492e946d0ae204b42c48b08829302bc9f48235015e4fa40a48205042201242d4878f0e1a21ac93c883090cf2ffc9938c7a90b731bc2b58a96906320c43c68b41175246845de45a9829202bc9f48205042246a402483f50dc60e541c79521074e20c45ff8bf30b522f32418d327189a30f45a8866d18f5081605788a704091a262b6937c840b081439c86890a322e1a344c0af040a1ce49f48211009204bc9938fca840b02bc0a4838f00920e548d4865910620814343868890630e3c1ca91a907ea1a26a90884a86b31f745cd91a1197908167ef86a6829302bc39d95010d121a1c0a4412f8ada4e52057c20500921c240978ae70f4a189431383591ca637f46ea8c9512fa25ec4188283015e3524420c5fb11fa21e2057cc9506de30940578375149520c60248709025e2b9c312820506b227f2097c2050e1204bc27e86f783f2141a1acc62504a7143428c8daa825f249c097865d040a01241298c71142e36ac17c85fb0f0219943828dc484a7249c74a8205025e249c12983590cba0a0c34d80490f1e0be4386886923ee15a437b85fb24da199435487391c5e25cc4b888fc8def224c69d435980920be42b488931915094e129837506de0d622afc5fb0a2719940c6412f924e08142fe85130abe1c242a086f7108220c442d878110f215c46e6907f038e04bc672485b93d2030c65a46f7809231c42b481f91915157e49385130dee01244c9451386de012438485130abe0df23a3c74700f5084e1868aff14de22e456582130bf641fc936839f248e118c069858522c5157e49385130092157c37bc84102a217f437b48419c9e21045c846f7939615b455b88731595157e37b8c988a27249c102837506b20124938886b24ee144c43383030e761e3c2b4885b0abe2f8a433ca1f1b56030c666485b8ad2157c753451390f62ec21acc0491c02285c51a89f9015e3262102c359040a0124384892715ce0dc446f420586b20814004851310ce08b44938d930c4e394c32e885a90cf01243848ae7124e0d643138867116523f633a83609167012464a85fd19e20dbc6e68d4890cf144c1ac820500121974116885b85f2554415a8045059a099a382c7390d51144e1b8835886c347c443888050bf6118c83f839f037e041a1acc36106b2285c51a89f90a26012424b8c988a2701243128c69092f1bbc1c8c30d21510d661b085130dd20d8410280490e12249c1ac8ae70c4e0e421acc49706b21ba450f8bf5029e2bba1acc49705f2197434d825306b22f4c2fd86650d521ce49d38be286b349c4438880510d21fa48fb886b24ee0a0c26c885b24da49cc43342538cba06bca6283590d12094ca5b94ee892f01243748bb113ba31c451b8c4486c301243848361142e28d424b851900e9125e73880490c4a367c63485cf0dde3f3426688b286c30124384870502a2081414184d900921c24493837506c249c4435886910e2) (ReplayFast.packedGroup 6 0xa3a4a9cc7b0ada2aa24a7c56d14d92526044808505650e8e2b58da884a7094c1d141a5834a2a2a09ac135068d24be05a80bb061110ae39c842a903702e440d49278ada26c2490c771142524664fb851513f523f638a894889f306cc92f424f89f2093c51248b39f4251d243dcbbf182a29ea439c1b32361209e4139321254a34ea3a2c715258512a639c84a88daf14ac3a246c98d921b5a22bc02308ad219e24f940c81db1bcc076486581f653ea420c50329ed117615e845c90571bec4154457803a115a244c2bb091120b60d78952904f2b2c4ce81d7162d2036331809925251f1e8d984548eff0ad415982ed05010f8624f865b111a1dfa1ecc3d907c210ba3e2c5651c2d1dc628c852514491c2e3858d790a0635ba385c50d0a3236d2383cae90ace369a2d4c5a90ada159454d45a998da159c54b457989fa17240d04531990a4e8226dc579132108de11b8d1688bf36bc0998a22846f15b4562413f901a117a057ccf70c2e33c203ac0af046e16a403a813f0c42136a11bc075027e18842988075027e188411b8dd90cd247ea11bc56d165619a411b40af80ea04fc30d86211ba201d405783878ada0d920a7c311070d04fe0a78371027d1a2609984e68c8b04cca3a413f827e01d60a780750b1f08d424244dd9a92185c6a7444faaa6292a09fc4dd015e01d43bb84990e7a04fc3bb84fd0e2e1a242e08af50b161dc209fc0af0eee137439e814f089e129c6f18af50ace47c46df886b027e49e42c7444f809202bc3bb84dd0e7a053c2b68565154a2ccc58891f1027e21ac5399279089d137602480af286e01d432287070e1a21ac93c84dd015e0a0c385856d094e378c4ad895910c91c2e0578049154a2ccc46388c510822ce2383c7170d12375430b83f11bb91a2628e8ff88c8b02bc567856d1a4516a61b8814e89bb02bc02484dd0ada129c6f1858f96ee468466844dd954a2ccc539844fa3422aea0a7c14f09ba113c30d8a870abf15b45fb44dd80ea4c140a7844f0c421caa227c14f015e0e467d48a8a86cb20b430d9524829f1c1c3e2807500920e440a7861b0c42113c6e88c7307be12144048aab04223bb41b29326889f15b45508b230dde0f7c24294250422113c2c7899e829f1c1c3e280af00ea0124a1b84dd15ea377430b8f6307be2024a128aab029e3bb41b244dd815e012438394370f8a01d42b6882d07be1214a12821109f2163c4d1439187224c1403a447d8e7a3c621c8c0af00920e44310847d223213748c48a9f0ada129a26ec3910c4211f426dc07507e228ba23ec3910c421c1c3e280af00ea012429b83f100f2216c26d870b0d1211f42b68dd31a3a376418686690b524c2c1bf82db10fe084413387ed0c89136e310804909b62bbc54f8aff159612bc41385710b86071c83f44db8c4215b4253855f1a3911f6577850315fd0e4638380af00ea0124a1b847d0722053c1f88716829f15b463b814f144911f6a1b83f110b6219c30687c70ada31dc6f18db1061a173c6f584dd09be136c23e44dd921a13748934867a86e1c34435886715ea2a945998b2716060c342e7947c90cf15b463b89591bc6256c6ea8d2326e221964208dea90b71cf40f294128e2f1c5c6d8851d14651a1e34385150a46275a416cb2d0c2e2c9a3e2c07509321c1e05780750e0e1ddc98287c4904b012464a861719351c1e3bb861b063b1c1c18e47c795ea140c581439180922bd4552839113451f163108cc68eef2c74802468998e2140c63e460d9baa140c6fe45319ba615b459244c1861a311a253c04918ee188463844958bda540a17fcdef0c190a6630b8c2883db2f4c30b8bd4828315945ff40c79e424d5462240af815e197403a80c7094e0bfc14c843301320ad441682b0818f031c0578075092a0be423b8432818f02bc17c8075018e126c21991110e420504aa8822d09aa3d7a0a0c075210e031c024870906f9031e06380af00ea01e41b8878905f21974024911109361c842198665028208440f6881909fa47ec34441ed80ea126c0d794a9018105063e28266818f01d484380af00ea00241f885310f120be432e81af093610cc1f48c3103da1ddc15882ad088e031c2608141254254c458446898d12219a2f0d34f0bc11a1e4ed851d18dd087610e86170e2103266ec851d149d02be0648ab1015d13d602483a99932185c64f40af8752032403a84f5015e1a1c30b8dd90a2a38d2343cde10a2a38e2057c075019213d41d484fd0d0e01240978d3f0b3e209405743a9819201d43e384f50752185caaf8e34904b185c4fa47c780ea126c343882489eb126c24283df09ea1f1a412c0b31a7d13d602784f48e23556450646f798b234bc65d8817140d1a1e84380748bd715a463d40c980ea06bc32d80c9031a1d843438e228bb7275c2b6898c8af315b44fb4213952615b462640c98af2084c0248d3f025e176c1b881cf20fe255c06445db8af234fc03a849b0e1202cc2ed83f10341176e1b88212825f04bc42d457986de084a26ac3191819084e03a930504250abe2b893a88427012410982af17522ffc53e856b17e60fee0c681f90cca13f42fd42af809201d4843821307f622a454b8af915de2bcc5348ac3061a173c10c937128021d5c77f82af06fe51b416e84db0ce603ec92c43fb809201d484382130ad60fec377830d09aa4d5499387dd09fa)))) (q (q (ReplayFast.packedGroup 6 0x11c1b7837306e22d6c132825f014e011437281970e4e0114229901308a9065e03a8395055228041f987030e361c9c22a931f29422b6442f82a5041a16ec3d287b7143a09ac24090bf02a6452a023c36f06e60dc45ad817104ca098c12f80a700ea0aa402280470662220c03d80b9203227d403a86e5032e0cbc23d83f710261b3c01495630b790cbea50832e814f011421b838d014d10de21b86d10bba10f41e693c2887b22f4197c32f15cd10de02286e5086e2b9c1ca8bbf0d2646bc840917717e60a2c50e443795ce266c1f9885f065f2f8c2de432d8d920cea159cef306ae099a154c9fd1b422b946898da518ce36743348942844717743898e870c0e19220b8cbe916b60dc41b9822302e211041548b950a810aa60e1843710be3f7a0b8c22302e2277415482b3045a0e34331845706761dfc0289464856705c44ee836f072a0dcc1b88be915c21f5c372832d0a821c0c19787a50f6e287413581c3097a13b4159820d217d0cbe2ed8b7f14c21bd44c2432d86de0dcc1b88ae1072a2d4c5098a00844705c44ee836f072a0dcc1b88be915c21f5c5ad86e517c228041fa83f3246a284c56184e909e2088c2dc85bb175e10243d287b705260acc7e8422386e60dc45f08ac309e213a450086e504461e943db82b30cc613ca159c7d7041a28741358b7482e327741b7839506e62fa43eb8b5b0dca1774159832d089219542208e8304d205c4116838d056a0cec2df82db063606744778abd154e3a7456841718caa177413c817108ad0cb615985dd06de0e541b9837117d22b845ad8be107ea0fcc91a8ae114021b94197832d087a2e0c561443d8a36375c3118de8865f2f843eb8b7c856717744ee836f06e60dc45f48ae1072a2d6c23286dd0da20c6418d832d065e13bc32b88cf09e60acc9fd843d0b7b300450b42b38cae007c028877b05660ad412d946889e71f5c5f0840b140213c42de8baf166610242018fd489df09e421d81c288cb27744a886e506e60dc41b78be915c20e543eb85dd17be19545ad89dd08ca0f34119877b067610d439084ef0b82204c91a84f30dbd284e509851b1bda31e46928de50dea073458b941a9803188c51b49dd86e62fa41b7837116b62b841ca89dd17c2065ca5081c297d30dcc573837117d22fce313862514052fa61b98ae700ea2d6c45e8be38c4e18949ff4be18a821a4c5614bdf881613be2778540977f266c2a04bafa196405c0af91569487290c7284b958332070a5c1c5b915612b265648a5c94b329645bf92d714991f1e32a87c696fb2df436f4b7f94b229743348a6096fb12f40e14b6594ea15b45bc4b5b86de0dcc1b881eb15ce0e546b8854322ba209c5b28b5a96eb43fc0aa900a96cb280431386251dea38c25adc6231da52d4e8e7840f20392d1e85e8eef0d4d2a8e2808af68bc73dc4551802b0bc52cce8ab84091fe52cb6025854f272201ea58ec0770846153c51dc1e70b91258651d8960940f01d45d080751cc6340c8d08ca8940b523418446958aca15b457d464d80ea02ec05e869482e317740b890b70c9927ce59a8abd288a29d2232c46507ce1b341e64595872a16524c3cc57140a2d945038d2c930b29644f98a4d14c235dc4de49839fee2c92474c7170c4228ba34ac69511d124de6918d250c36347a474c089072a260c4748937130e3e2c4c244b39bca12cc6694405963a4bb497d4223a19e3f4420290ca843f087c0038222887347142f69178879b0f3421c4a2b816e02e434b45e38bc628aa592c2cb0611214637a872d10a221fa58fcd991b4a185c6c94b1d9bd64b7c6f34b179bd219a46f64affa2ee17b48e14af98ca22a540a1c68114f1036e0a180da95eb394472a919f1c8d2bcea9e8de895db01d41cb8e5f2616327213cc6551d0609e432345bd8b7a043a51dcc5f0c421baa4b0ca5d12c2294a4e5c57d04e2507c7c389ca885b28ec2164ae394b227cc52e89bd1f16298256fc4990caa115256ec61514b92b6e2b4899485ff0bfc70d85631c692aae05b809c94032aac5004ac9994a04cc7034ac58c661e92561d1c308124072559c73505252ac638992c29557189c3128a4a94a34fec1e68a5095470fe48a18f71017e083a54acdb70bba2e143409492945719445bf86468b2b165451591d494fb45448b086a122b529ce8a886a322b529c639f92c294db15b45874a65a73a375a528c6db08724fea521ce550cd2393251dd2950c361884724443d887a558a42bd2130ada43ca21cc4391d0504fe42b813e94732cbc2b68dde946f42246f44a35a7a61c32519c07500d128765c7862317391ede3db8cf293eb1c64a908454881727d420884070816408a50bcb290ace3862509d0eb0a36149457b499b8e26177427740398072266a508c58b0b8d283602b817293eb27d420184092061281e0998480940733c47298a4b192a030c6fe4a0194ba188c52649fd8f7228524fcc0050c9109e6168827893eb476c207902493e3015408149ef80ea272a4f4c029003e048a4f3c0330062000a0f8c1f32a3a2dba0f0c1f103c112ce1358b78838712cc2b681c2896712cc57b427184e22cda0f0cdf71c7e15fc0f041f1a80607c40f049dd80aa19fc014812293972cd42b68de4938b36fc2b38af4874b0e942b693a481b7036c56149bb9dd6271248cc9190a46147468d499fa9a23a647cc49578422) (q (ReplayFast.packedGroup 6 0x10602081c300d2195421d849903be02dc515820e80830d942b680410c422bca020cf53089e2bcc41284dd039a147483f402d8ae2008633288e0802b01041b78373002a01d42be802d0db61b4436e8047004228cc1ca83eb07de1054331874d116e026c217404186e6005403a857d005a0cc4023802114660fac11684990cc654fc45b8316805b0dc4010822d071a0cec1b78373008e0054016838d067628cc1ca87df0832105414987f30e9a16cc920804d2a32048a016c36f06e60dc400a8075005a011c010822d071a13540208a330932198c756953f0efe09940918101084e0414223856103850106a0f94f9146601d4532839504d20b341408f5f14b20bb422d8267083a224411185c3288205c42b88a7d039a0162016c3f1008d00861b78373002a008413082630466089c19b804706e20fc40208075018a0e54326853f139609c424c887d24f2070c261802d0aba063c4f9856d1bca2de466991a118f100b62da8773005901061b78373008e0054010826307e2098419b837100ea03141ca8069093201048d791cf0d4609c2020d43d288205c417080412189014603a8ba11a0639946ae8ca928be2322020c163202100861b78373002a011c1b8805100e6096c12f8075072a08fc05186e5146614a42be82711396507c43e887f110a21343f688050386040c09f833b0e4212642ce87d7080218a420a80211de6164c8ca85c70082071c33483a11aad04fe36e830b0636558c1a28429198a328a081c3950fae040a062cb7f0189040ea7c8f8300ea0e5431486110c122b8c0818271139601344428987100a0e7c1d082e1039a29d2039c05106de00541b980a3008e107403940c5930a507c530407386de0dcc1ca826705b6260c1f8841500ea15f413889cb110a20141cf84390cd2355a028c36f06e6005403a864d072a011c1b8805106621b241f8807304b60312039c36f04763fdc1f58b2527f601cc133405186de0dcc00a8075072a028c0238371027e0cd4028825b1f060fc4062c0c5287a51040b882e1218a465c26884b2818b43449fa8a75137a045c5bc40518e421c9c03a85fd00a2031477683f103422c740ff40c58e42099c16d83f10342120ca208a1b0ae245c42be40518e4201d41ca840115fe0144132854f163a46bc8e786a30a15014613382c5018a01449da413f86de0dcc00a8075072a011c1b8833b032e096c7c183f129f2068ca1e813f2881065e19d836f002a0dcc0238371032e0994106422395fe44348d7854f08de2b22106ceed00ea0e54235816f04fe0fc44c381a3287a04fe0b882e1027d068e9fa8b572219065e19d836f06e600541ca80470bfa10041b8826705b609d416283f1018a04fe03a8069090651041cf81c30ffe1ff424c927923ee54fc503926d19d2048a062d18b203a42048ce80c5136a3ce2051c075148639445c78c971caa352c8b7930a80b32cd45538b371676173c95e402d94e600b453986a31f6100b684b901a802b028c1168015071a0cec18d80470cae0ecc18c836f072a233c2ee83eb005a01cc1c6833b0da21b741ec8058814704fc27e80a30d1a19941b985dd032e42dc04581c323f609120cbc047027e19541b98371002a0fc429f820d0c5e177427e80a30d161a34332836f032e099c11f8e870116070c3c791fb0e1a068c2d484bf10d10836776842303fd065e24c8655164a486c55a8a0b08a2294421d833b0b363c6a09fc0a30d1a0dbc1ca80150bba17f4023840106e20dcc1f8860f027e098c13090b70116065c8c590d1235e40748ce803313aa3ce209fc0470bba0054051868d06de09e42ee83cd0caa18bc1f8836f06e60dc4a9f93fb06761c84106865504ce486c55a857908a210ec09f40a386e6011c1b883f1014614fc2ee836f0caa417c7438415083a2b7c55a826704662aac85b40a38bba3e8c82f80a31d0e1b44a3440a38c9e00542ee8371079a0f6c7d1905f1d0e51a4a21822328224ab40514223808e0dc41b9836f06761c8413c8197044509e632a841b093a281413342238caa04fc106ceed082e115209fc65504ce523490d814d0b9251fc2ca4041a38a407c8eb91d3008216b2010cfd1219e434c86580371cd90056023802100e60dc437287130bba040c36781011da2005424c8b08802b011c01084170dca0dc438985dd008e008403981030d9e040476887030246099403b833706e60dbc0cb8015027d065e47481c2827f04fc51b839515fe280a010c37300420dbc19a80470dca1c4c0cb40559d3a336a010c335066e17740238371041a015409186550042088c40683cf04ee3aaa111c3710e3e195437287130bba27c438186e70d9e11ac1b9833506620cdc1b78279044610d41338ab105b6522c502873f0b361924907866509fa070c386886910e21fa440291fb073e1bda106c37113d20cc419b804707de0fc41068713119e1b9492484c7056508361b98371008e0fc4213853f13d20cd419883370dca1c4c92487c7098e09d47798266832f126453841718e2e513a023c373008e0032053cf7121aa191a023c17104be098c1328371008a2d6c1b9836f014e011c0cb838d065a22720cbc36f06e60dc45ad817104ca098c12f80a700ea011c1ca82a9008a065c19d823b1fee072c0f388ef1391065e1b88b5b02e21c840cb804b0a9e01ec07085c7245217220cbc17104c6) (ReplayFast.packedGroup 6 0x39541b9837114c22cec0e680a30fe2281a051c37106e6298459d8ca91a06005457c8e5f0df217340e683a101ee1ffc0c781950c0a38ac2568ed080e70dcc02880c50146026c1b98051002a00e42ce836f072a02bc06180cd166a232c4668a7500e62ca2066c1cd07421ffc93c856d096647ba061cabd039a144ca0c40af86e61b9405780c314ea0e6c1998335062203340e387850ae249b4893887d110a054c93c8805133242d2066c6f501ee4ea4a0d854b0ae219944708b1281870c4437a859d039a0e8407b93a92836069c3ff880122b2065423192790fda47bc40b8587106e2e4c09e40af957a07349d494190ae219942b388e119c1028e1b8837303aa014600a80390e7201d438988fb002a00e403a809b06e22be402883a9014602bc06180cd0c2e2cc2066c1cd20fe03dc30b8511031e065470294a11c41030e59581cd019241fa057ca4f0c2e2952051ccfb0c2e33d2028c015007201d457c93d301360dc41b980a313be02bc02881cd0c2e2a82028c0750ca2506c3128050815f01d43288c91153e0734a0d861f00a1028e00a8039013601d438986e5074e127c13984fd1b2d026e04d836f06e60b3a04dc36f15a60dbc109836f06e2005401c8075019a0dcc26d809b1e0a063c8f782690b56036a04dc6e900ea19443fa87f910da2214386872d0a4a0146332804794f22b9a01cc373007201d400a8371008e014472080af04d25544a2f4051808e0dcc01c8075002a0dc40288e3b19d632344bb8e33148a25e437a831100e62e2caa8826923de3a7496b87f50fee1fe493c86750ce61fb442488850ffe0e4c1a3863d24da0e84098854909c501ce18886f5234209ac3fa87f70ff23a7496b87ed1092221416f82dd0ce60e4c1a3863d24da04c42a4940480a3011c1b98039002a0dc402880732aa209a403a809b03ae0e843ff927923de15ac553407380a2011c1b9803906e201d42b58b35134a2a9c53a81d70fe24682028c373007201d4398404786de0dcc01c807526f100e600a80472aa209a4141837306de1a6c1b8803900a239046758c8d12ee350452289790dea47bc1888e9d0fea1fe493c87ed110a1ffca64834724da4c2c1d082c30262118c083405180720054023955104d20dbc1b8805100e633b45238c8f0dde040445d407386de0dc400a80472aa209a401c805105061a6c37480730146030c3438101a3de0c443fa92790fda1ffc1a380fd82b60e82061c4fd0dd228fc4ed91ef06221fd43fc87ed110a185ca64834724fe4c2c0768a41047e04b42b886650d7628b2051c37113da1474665407390f247ec938846310d621c493c880507420e7c06982bd05ce1f4403988bb070a24543574073988624ac496836080a334ec6a18cb318a227ec37480c3062247bc69587f50ff221b43f688850e1a185c1a3834524fe1cb427e8051025a08fc2b88d8c80730dcc01c8015008e5544134836f06e201cc05180af9a06298465481d70fe247ba051c7310136075c1d087ff0ffa49e48fb91ef070a3cd42b18c871902063c41a409b934a278ca998fc280e7315c6ae8cb90dea47bc3fc888529661cbc396802d1a6d00e602380152aa20dcc1b7837104d20be401c85230a3e1454573849b0866199434093d3123255cc7bc8a28807301cc01c81cf20fe17aa01cc87923f649c42b8866510e2238440283a103ae074401c4073813601cc65d8c59127a0e0204dc87923f649c42b885770cca21ac4709279196247bc627405984d2063c2d540519a7a27fc2d38d52808f0dcc034836f008e0dc400a80510936194438993d3161210ec0ef80b92812018c3328597031e087438691fb10d621c40e784f524f220141d08f05197501461b9806906e20dcc6b8836f06e62b9c1b8862503d60e54413854322b9011e00a8651170a1a043178a95086a126ca0494a50181010689d84a8802b0dc41b9836f002a010403a80471cc229746ac8ca51cca1bd402883972836073459b405199fe329437a85d5005e2e748d087f50ff21fb4442881729921cb47488e06808f005411a848506e6010403a857d06de0dcc0208075008e0dc404d8051233e2214402861d00b1026e03a82ce80a301d4576916d00a1016650a880715c901465298807165d011e45f80148083270c00ac373002a010403a8397008e398472d8ca51cca33fc2e893a30de2430443e92790c0a3c14256854d02da389a023c373002a10b400a836f008201d41b98397072a1a3c1b88051045a45e41418323008e016430a8075072e294c64e86f528360734597405980ea0e5c57a8e4d1c8e4ca46798a4d192e087c43e85d12746506c3d692790c0a07340e48f050eea153407e819a808f0dcc1b7804680a301d41cb80a300a2026c02c8b971cb209ac05740c5954e15b463c40af993a396437a92d680b3185467c4047815e3542020c01506de0dcc020822d00b228e42be8657071a09c48cf887d110a49e440280af008e4cf430a8c96815f18546a540478c2a33ca020c373002a011c1b783710081026e8cf8885100a18545c793cd1a9501661b9801506de0dc402c842c80e732ec1888c5880b3016403986170c3637545018569117a38c2039c09b089e2bcc41284dd00e602ba04dc621149235146e8851d1ae9016602c86170c361f14579405980b222643108d751eda2922039c51d1b99016649b85651a69))) (q (ReplayFast.packedGroup 6 0x82e8f68481290e23bc546415d969647b409092b5090104860268f7f024202dc48040f786c647b412d82591df1008e1bb801506c647b412c864100462d2c1158d8f004f0224190402386c619041058377002a2edc6168259047e008c1a187eb109a009c8d683210c32421c5f54027985a022461a8c2724321e342228bc680470dd41b18641004e3b6c105801d07560ddc00a89d3185a096c12f82590446008c8d68c350c3a2fac093815d0146107c35180f7138d088e00a837706c62edc61686f904b608fc190808906460d143ac8885065a088c332872d18710cb600a8c32864700540238bb706222f1a190c377002a309c00a8363008e308c12d94b10c3e1cec91e8be486370c445e041e9802a0c6c023809b03d2308a18dc015186a30b45f584210c32309a18cd01f00ea0e5a177c1af05dd0c5e652804719290c2e1f682ee816702cc5a542238e76088a17ed2611f31067e0998393224e1fb42b88801033d0bd680682ce85d71bd41a2945924d90b4e16d8222859f2b5c2b68d5e859b20143f387f9133d080e5828b3b101e2b42033c9e700cd043636f8203021a53b2162c73b29fd0ace2c68b208553012402342a38ede102a111c6510d51080610080150479077e32a81de8123024411190b684ff08643f742738e7a25ba122c32107ed0576a3f815d048a2a240b08fd8848b05741698fc8846707343de41ef83de4c0a10fc46d0d2d07e6013801b04790766a828eef286611320ddd30511c506562eb83da823f10c4a1985f2820f2cac614811b1bb102ce5bc811b14e9018e031894f16e5023e2b58ada811330d430a8c2c810b204c4a5845280e728ac59240638ad2182a012c089010a0ac200cc019004a041a02ac23d04021792023c01500aa011c04786250bd21ee43108075032a018c03980b30c42159c1f88df1046636fa059c62119bd01ce2ee83db01161994134807323de06943fa830729a637aa039cd0123f60fc410f4063832a0154023808f0c2e188403a8cf7048a01443fa830729a6377202ac08f0c4a17a43dc806300ea126c03986810bba36dc0a1843307b609a416d80551a6101ce03186250bd21ee403a8195008e023c30b807303b202cc0dd81f91c42047c71c41f98c2e159c2cf8e0c837733742b18ce68167126c0fc84fd0a6e462405981ba83b3185c18e8099055101ce30b8072811f18942f487b90c2e188404782a2832b011c047830d0dde18942f487b90c42018c03a819506ca2ce455d85dd034a2c441f884b516050696028827f07b5065630b86210c62126c0ca81a503b21a046db83f1086609a416d93af1d3a2afc1d6917083b32cc45868ab9159a076458c41a58c2e07e40a184fd16622ae46b68af0832b126c30b843b170a2cc45668af10166210428a84fd16023c9c58c408f8c4a17a43dc8621011e209462383f118fe08cc253408f8c42185c31285e90f72023c03a81a5087614c40a18194834b185c03a8b85032b15b4639408f80ea2aa45528aa10d0217740a183f107b62a7454c8a9b0a12023a023c0630c42189430b85e90f720a8c1398075032a069403a86250bd21ee40ca86170936011c15982c50d0236dc1f8843304d2199c16d8e9d22e22f22162c56718210ace98b8bd0808f18942f487b90c2e01d40fc8047028613f433285fb185d065630b862108760acca1a8195186e3e8c13fc7f90cca09fa159c43b170a157a151c075176a2ecc34085dd02860f6c9d9427380ea2a2c54383f102862a3c53f8781150506565e28051032a3c12016d30b005a49b204cc88d093e1ce432a843b0566114404c82a306a61ab2031c01500c5091631086171131018e310862500ea018c2f482450f723fec1c582830caa1c4c1ce859d0e7a216c24c8729024a093c76482f51d86035c17594e70919091639d82fd247a1ee2031c0630c421ddc8438625170d083e9aa8b3e80c718942f487b910b6018c12280750c4217a415488bd186e23a413940638c4a17a43dc885b0c2e1884031908700b1018e03a82a9117a10ec12788e9041e018c2cc8fa28567198c21d87450d8a0f6c3428353092239da154c43b09410a9618784c0852747dc3f480ec850330143c08c1884ff221498542798ca243d213ac65114cd09ce5cf9371194d0926124944a84e32fd492f8c7084771c2458f86250ea908b616a822c8047007401142238ca6088a11ac0152a5102d602e8864812f02d404b42338dda3f1a116c477155d089e32b83ce81ab03543fd402380460f12111c0bf09fd087e66c850319a1087693c824684271cf42969358841f380c67b94df1855042e08591ee841b044c3f041fd88da11e47a74195832a304a0efc43b07b61b5423c806283a3497c2d441cf83e647020d1c9210ee214746b5419b8e72548a0a1c6510285065e9988dd682c710ec4b2413f937201d209ec2e10145048e9348816820f0f9ca5740cd819a2cda082cb2d04cd040e41484e6820311d440c40f7a12e3f52066cb2f0c2a2ca2061cdd70a2e38ca057d2bb0fd5028e7d890a71fe20554873409ba43201d2039c56d1a3d01664e2856d0aca2c4201cc0390ada159c5b840519e0a01648f7401586be0052023c0750ca21c243128046807329a42b28a6a802b005401c8235235a1764453951b0cb2163c0fe4039807200541b9805100e623f40e1407380a2026c01c837300e6) (q (ReplayFast.packedGroup 6 0x127c3c283210cb24fa422884711b0502f602087850ae2127c44683210cb21ce40f3812d08a2219ca0e83c10ab211c45088893244e0b6c05e82f307ae0e3c03a833911de080a096c49f0cb21ce409641e780821e1424f83210cb21b8c39c819b283a04b67db86b0817b0a7c09640418e72196405e85bb0d62098402040bd8cb21ce443a85b7111a1a42056c259056d029637893c48083029424f804103124c42052c49f27d20c8432c8739014a02f434840a5893e1ce4a95404180820294181804180820c8432c86e30e720eac1d8819b093e212c36980ad0bf2111c99a8556817b02ec05e869880834fa419086590082079a190c6e30e722ac44c5801505f20c0c1c740dd81ba528a18ec49f00110c6639c800885cb00545da42cb8b4620c208bc117022a2ea214dc6e307850a06a0b800884d717542c885f2847b1674004402b8056007c11e4089a962022212ac0cf1fd200d494b422ba43e3c82102c8172252468205bc0b705964aa20d2c4eb0a75064e24c800883030604a5f416d861a081492f416382c6553452641638c2e2b720a2c29b0401014621d865500a21994470864b0ae209a4936928923dd04be37c866b278901a621d809080c709ac3348381087e1fe435988851f0d008618786f10ce21744860887d24f24be4a6884ad02d900261158021198e011c03480090cca05143bb812f091e018a097c22b0042331c0238069028a1ddc32d8b090e2a3dbc00486651f2a04bc0c98d3f02c600b46cd85df05b60e7c3ff9279234255a20c9c1450eee196c9a38008828b00243328f95161219ac334831d0356366a004cb090e2a08ac0108cc7008e01a40048d3f025e3e540d28d9b0e6e018cab486f51aed00260108cc7034a366c2e78f95045604bc985887d10fe058c93c806305020e3400481452ad20954186940f0706063c0c942819f2a08ac097930b02c6018c37a8021198e06946cd92d704d200540a2837f278a084416d8e9e834b08ac7ca8b09025e0144ab4416390fa49dc0108cc7045604bc9ab828080a31bd4396887d24f20142010c22b025e3e5437a8b090e2a069401080690e6e018cab481630e5a21f493c91ef1e0a4684134818f0b56366a0b1c1a516123e5433281951b3619a4a80877680430694584871500421ddc39d884b0136058c03a4021845604bc7ca86f516120b949368f870e5a15c40108d9a85cb08ac097887d24ee00540a282c5a6aa07b6108809a834b3e54115812f161207b403480750bae0694ab441ed9a7e0b14390801503da0e3a162c22b025e00540a28f9516121c547c28777058a0c74335837f0422121430e8b86858b197c115812f005e461c03182a384220a661708efe832708ac09786fb161212b435c84b709723b442b08d9b085218dc4278853060e1fb440287f9045604bc1868b090a8a0e2c69f956926aa3c1492f923323720e8410d821503260eba140c015028908ae024822a84ab09542b4856d15f909561d18ae884570dac034422390f6282456a811517b9082e01782311012546c0968009286507b61188809025a0024a9686cd243207b41bd8a3283db486429e92531465057621a874f1cad051e9648c34825b1b8c330872902431b4ca9640f7a232011c2d140278c5e3582011c68f05aa47b44fc401b8036097c00a802301ee009c1bd8121025a051c0ae81ed0446082410542238ad2075c13e8bfa84134034104420b983a185460c42098a6a2fe424c810082bb2fdc60d85650e6a505429a900d0932057460841ed97a618545eb41218242008a0aec6cf08ce2062013c01501ee008c0138259090a02220a3c9cd139e18544e8412d985e30dc30a8c2881ef008c12d94c7002a009c12d8bfd1126514a011c0270036096c12c801500462f646168beb187247449c786f1186a48643c68a8d0ce2224c7bc8c1e80470dac1bd86e104b6097c12c823f002a04b40a380f703da008c5d98c2f139e308c5fb83d302ba199416a930b04aa21fc01584570fda0a8c3df856506861c3c6088133041212f46034023802a051c07b81ed0e66186484f801518522ec437a823f0cca4c2c43f87ed004507b611f801517da2e9c37a815d0cca4c2c43f87ed03d353245dd415d8e66427a0a3c14717ce18545f241478c46187461140f7984a03dc58d412d84b2546c12c836b08ae095405f8fbf0bb20fe2090c259090903de3118619185502260448c26804f00540138c2f04b2026c14c4027802a006c12d82590136012401380471845009e00a809b03da012403a94b10ca21c4c30b861f17622f943b082811832126caaa8433294a199412a908f0bf60e64a0c81c722bd008ea648bc0803709641b1801b008e026c190401b84b2097c12d836306ea0ddc00a80f70046006c1da8121090a48f40134121802a2fac8e881e880372d2c4e991ed073a006c096812102b23ef402682230112309c90c868f063104865a591ed028e45048a48289024241920a3d1ed22962d2c14382850242418a096c12d0146051c0ac815521460b948524147825a028c22581531fde0a147f6401b96962edc4e991ed02ba082c11582550036051c0518fdb050a3f72115cb4b185a1be411f801d178e0c441a487eb109a088c61a8089088a309c90c878c84473c94162414793a60b5400d80a3028e1a7c3c88c34828f43bc0af909a803702dc0a3801b0139) (ReplayFast.packedGroup 6 0x49bc33280a710fa49fc43587ff029e49c41cf83a105b61a7c2d2891d122e194438240ab80fe020403e80830dd249bc05387eb029e18c400780ab0152532419f8e9c821f0024053808300fa242c43e930b0ffe011c4988041073e1a7c49a40a7802a029c108810e814f020c024927924ee01fc053410f821e0a6a053c1b91e0a48cc05341b991da4d54485414f80ea020a088c11100ea04fc13a9210821f026c04140a7802a23aa03ec0830472011c0538015021e23fc47588ed12120e4403e808103961fdc3fc87cf110a467c430802f2ae2255c46a410f802a029c11c8083008e053c041807f0102043c43080750c3625f449a83d72431043e041810f24e20a340dc8931123625f43fa87f90622189c3f6888501da1ee41f88966851b020c03f807d010200bcab882110f82242c46c82c50f9a0a3a087c07f010225fc49c83d72ae1029e0418049021e0db414680830cb201d409f85d704ea029a1b6c083021e011c1468e1d00ea187c3288a6710c10a36843810e829f21ac0a7828d0537005493c81b90552020a146c28d002a21ac93c923302960e42146c14b1269053e087823910d6020c0239279029e246c49881cb80fe02041c4414f829e0ebc14d8008829f020c023886b24f201fc0e5828d123623940a78930851b213404093cf10c2197c1b7935124ee1f2c146836d11ad0a3603e8081051d072e435828d002a49e40e5428d90d649e4146801511aa48cc46c436da6aa2352146c36d002a0a321b6c86b24f248cc1b6892910d61f2c040807d051e084493c92330106011c498869b0bae55c40ef436d8aca159c454428d8106011c43587cb00fa020447f89570bae1a6cab888f30aca077c47c42398092020a0e5c78d246624ca0dcd23711fd020e0e581b901060ec446e41b9801208e41d681b90ada0dec44741b9851a08e41d6807f00fa02040e6811507824bd40dc87a1060e228c1b6836b0082246a1b6c36b12390a3600a82390ada23ca11cc239113e0dac1d64239802a226c1da88a50106225403e808104720a3479e9354851b0b844638219029622e211cc083112a005444d88a9075a01f4040828d0f9a0c1c939837b1111020e04182391162159445442398ace15b44a341cb876a043a041c08311a2020c1d34099802a2422041c3b501320f0c04c856b01320f643fc88851e6a22b425e83ad0dfe49e43ff80830dc20ebc935888904721ccc463919f10c2177476881cb0dbd08e629983ac81330ed404c810f914a15b449d4099813222842b689248133020c32b8099021e002403f8081070a1fe4442919f10c217741d683b50dae505c11c88ad0de649bc33288130c8d08e603f8081070a1fe444283ad0bce15b4016888f06da243a087c07f01020e143fc8885233e21840418657075a0ebc1da80090e6a1b5c08788f70de62c5493740998cae0eb41d783c504720ea404c80088753043c48242398472231c2b6895a847308e404c88b48473179c0048283075a0dec1a9408387520f341e783a9010608e41f2807f01020e1449a43e580fe02041c288ed11fa002211cc083075248cc49a834b0011020e1d483cd010602043fb88490f6618fc430823907ce15b41f28924847308e44be856b11fa25ca1f3c905029623fa1f2c56d129a01fc0408661230e0f5e10887c0879b01fc04180811142230446383d90cba1fdc42487b30c7e22e44309187047208443e0889a8753020c04083cd0ad623041d483d8879b0f341eb43d980fe02041c288a0879b020c040863b10a61fe403f83d9070a0f3445043d9875a0ebc1da891f127e48cc55988f0879b020c040863b1092220442987f90f460eb41d7807f00fa0e149fb800912162acc1b688ed06ca07341e643d791820f3e2b68954879b04540dc43c58e661cd44ba43c38ad6229219fc33f0c0215d21e0c07d01021f0ca0591b0876b0ddc1d643b18ada22521d7d2af24710eb6466856d12bd0ea684e863a874f15b44b143a39d923b0c3508ecc82134fe408486de822f270408b8a97023229da1cdc2bb16b10e665d8811b153d0e3630a861916350e0e00a8bee87031a5438342f392c20054044811905e62bcca8380470c3637421bec62114710dce8748ff502aa42aa1b8c30d2442497a1b2c9eb0ada263a1b0c01506f90b1618382c486bf188c3c54353869640344d989bf0de6224c0c682db0cca0ddc9e289ac836f17540db434d8cd24fdc18686f510fa221493b884d25f2201492f8637077a03d41d084cd03661e0a1a4c13321310a46340829084131bbc76f415d8ca60572096d41704110426084812c86770704a8640c3aab2030a19cc6510bc504d637d8134866b01dc40d43338742499440b41ed83da3bfa198ce97065f0dac196c04915c10ade40b82ce85231ccc83c8651269509ae32983b304d506de37e82b70bed06d6196821905c20a440da81b7065506d693b87ff036a46c2196c2190f9a1f3c183880310e60caa191c21928d507be2dd81ee82c7012404482f302c628e2190c9bd169604645bc41638232058a179c0492a0d0a7e30d861f1635080e128804683cf4034004414b8082002201ec03d065504b61a6814a81bb15b46e040bda91217d2020c0411eb21e1424f83210cb21ce405e900d26a64b0423c826b0d3102f605e93e9093e0c8432c8739025a037421583e5013904b605e80410e72))))) (q (q (q (ReplayFast.packedGroup 6 0x6b40a58b1b0cd6467c03f8885002a201408583a1035229ea0d6c31101c6077c37880691c3a0e340d682cf002a0dec59f878b091e04cc332834728b243020d6c1e700d1038e0ef8069066237d40d6814b1c3a0dec3c582490b9a0c3437888171b0e04cc3f58759224e49dc93c8605110a16149aa88a3048e12e48608215058219c407141ad866237d418681df0de22c6c335919f00fe21f443f927724f221343f693551f32091c8dc8345068e00fc0d680f303ea090c0e0826f0a8a0cec071879d0ba20f8c19f83bd0c09077e0ef833083d30cbc5d341df83d208a470e85cd002a0cf414186f100d20dec3c5837717964d5c18687e30fba1d44421827f0996077a0f4c2291c3a0054034837b0f1607a4985887d10fe49dc3f693570012403415b8bba83d3005403482291c3a185458d87330de2003c33286010d520b6c1cf87ff100249dc3f6935703d108a6378814b163619aca10814b163608a43ac8885233d08a6034810b041e1e2c114824983ce0b3a114c30d0725083e1bd8068821701a400a83771795003e034800f16361c643938f84801f0054197800f0216003c5d380d1001e2f2c5f6938105c2198c59f410b8caa1e32007c10b0cc6003c5b680d11a2a0cbc634820f277e2c6a107c7270e323e14034400f81a2003c107832f1895083e068800f0cb62c6c32a8d110cd2173c3318b5d061a1bd49ab87e30fba21248fb87510c6e4fbc256854d085215c42ad8d08801f1c640348727001e3e1458d400f8cc6083c46d865516d6173c334832f169e0c340074227a33e0b34442420f84320b8414c879b065e30ea0fec2191075077e0348b670012316c10c900d28da04cc167400fa7ee0dfc0ef887d110a086c10a9277100a257400741dfa7ee5164a3a410b8cbe3872068c37700d32b840348074817b204c48385dd086101a60348e1d15c20cb40234069865a052c0348b1b017a0b8457080151d2e026c10880d1110a3bfc5f6802d08c1034640293cc817b2b8400a80691d2e2c6c04d821104622cfc5b6837f0d3e3bfa034cae1002a0344141810b10d247dc0048e97017a194c2eb8069230e077c1374069842201a49938460817b13f42eb8653017a09bc45e83db0116083c68381fd0d9608a4ab8410b8bae2b8432980bd002a3a5c377870d027e026c9d6800902160b1443f826f041f556c45e84c31dfa1c2a085c4fd0e262f2c124827308fa11044b240d195c23a5c37785d701a21c34a968b5d0bae54b41ba89ae81a3005474b886b24ee03441088231041d034643491f710d649e45708653002a3a5c58d91870216034430d8b6881a303444359277044e2b04a698142844f175c43592790716089c13491ef1be9042e5f68bbb02164c2a1e2c89300110a6e4cc8cd08523011c4dd42819b5a15b4580414382860a041b58d24850301240a1c1431a460a4468f82810c3a3412148c2911a4a050c69182810c4e3412148c1431a460a0468282910c463472148c29100121cd4806826b0f690a4600a802f16be348414d8d2685030a4469282810012505416cc6cd11550a6e0a18d23189a2f34186806319590a460dc8281850234940238d1c85030a441408d1e8523050c69186151a39050e004834b008234745af8015179a0a4469281431a3e0dac626900d06f60c349ab86f91a2e3f044fb42919a3a050c30b8d1e82870a4469280090536050c03a429b85223494004804105b10a4600486fd052200546908bcd06d63134186935d1a0a010468e834b1126127c5af826104ca086414d43c384be06da1e0c99926a90d366de86691b7d003e007834c876b003c43143b1801e3ada1d7c00f2809035600780d4875b003c22e40b5801e02d21d4c00f25950e9e00793f08713003c8db4385801e3ee2065c00f01950db60078ef086ab003c3bc433f801e1d2219bc00f10dd0c7e00789808427162c109429b908a10242019002851f2c342b68dba851b073457d4289962215b46df42398ca229e20e5cdb90ada2c2a0aec96b2671037606e8b12821f2a042b68bf08207057471583771a72040c6be810f1c360f74004415d820635f40ae8e1b03730f7c09f415d8012040c6be80750c42185c71481431c41053e953807482431124220815d0da9040e0908e2b06f6040a090c015182e0484313804900ea187c3128e29191219447108e1b26a24c9a081c1031c56005451e8c171b86125c0248c88820728f40a78df3002a305c6e184af02420dac644830d0df604cc2c68102829f40349f98e148243048451e85250a42143c7158e15201a37ca090c31f06f638aa087c10f055238aa087c10f0012224c16d801506d60d2c60b8c89277a2e22087c10f1c561884714410f9c52043c00494170c2a3882087ce290c4635f2084c10905120a2c7a841099e3e0a1c79140ab8e3a1c941db9084815305e420c84f1015200a41aa86e10a81014e900833700a502a620c84f12781029e0bc80a70e1e0d82053c179210a042204fc5a3009203da04cc6bd09c9020e5178dfe81031dbc072958480ff1bd4940407d87160484139400f8106012405589390132020403e807f23de1fd418380831d3a029c37787eb2992027c00780a9021e185c31093570f75043e040808300fe47bc3fa82c512fd01fe0a7808300fe020400a88eb0f8208440239219123502ae08780ab00fe020403e80830dd2) (ReplayFast.packedGroup 6 0x3c8c7b585ed04ce03340948e5100fe0fa400486e1025228e400c86e3085a08b43358f7c80ff006479185ed0dc61b8403f40cd8dc61b841f8807e8087023400c826701d202b4200808d01be010c067806b0eca20cc37186e1019a183c1f881010d3e3cc47cf85ed00ff126403f41018bfa100431682030c55033607480ad0802023406f80430dc61b8437280891b2a04a4066869f057a39448ba8219020104a63628723009201d40118740819b02346ca80e901be0334080c4cf1e51039e30a837c819b365407480ad01be10042b680cd099e3e7c7ab80e70c51033637086e323da012406640e9815a100404680df0086033c035876510661d4c0368f2f1f3a17b40748fa7026a0404094869f1f6a18a490a863104aa3d82094c6e30dc23944103804923da3d82080c4010bfa183c315869f1f6903a6046806d1e5e037c7ce85ed015a100402180cf00d61d7c40583bb07a9037e20980ad80da023400c86e30d8a1b84391800f001a099c07480df08821124056860f0c8d03a620384091d1d037e74284111f3902b639180190e4a0ad437186e100ea3e0c06f406d811a006437186e10dca106400780e904ce040409480ad00da280206fc109143902b637186e1001a183c23486c50e461b1c05680df088612ac32385b100ea156c0e140ad8e4602b40424129811a006437086e30832099c00686c50e4a1c8c363844108920ad430792290c8e156c03a8f83021204a20bcce730bda3a12084c01902123aa475082851d49057e16a821e82770e5c7be8f31050a3d9209ac08d013904a6370928a81d303a42dd8469095504063708179243903ce0be812481cf18c412a409d8032099a021c0e71d0a010c739408d811a064c04e40eb83b6171400440a987e20aa4517409d813a003c3618409080e03ac74780a901e60da41ba92311d0103ce00786e30dc21b9450085430b7601b6092806c813b003c37186c30dc23a1420880eb1f3a027405483751dc628042a181590b763c3a075c6e30d8a1b04370800d04b2184a04ec00f0dc61b0c37084111f3a02a4771809d140207bc0ac8f0e813b0da41ca8f80811b015c371841302e501ce15d958329c1006603986e100320234132800f013a11dc9798e85080e3a3c2a0872301761a9404280eb04b639d49e083b9217a17f4361826103060dd40548e731cd22c947358043052e03c431c8e78813b027403980190dc61c743708723168e003204ec6c50d82184c39186c5003201cc4098647011a097412b8e931ce6021403a808d003201cc4098e890dc61b8484186ab1d0a39e42f686331c990236039800f081201cc00c872310260214841844d1e3a00a40468297033a0a84073801f0dca04a41dc81d90bfa04047ab8ec71df6183c07986391e7d023603980190e46204c0429083089a023404e410180e6006439180852106204c7cb844d011a1b8c36286e10c8e3e7c08086ab013a3d5c17c8ac4820301cc00c872303b21b143608612813b01cc00c8f1d003e3f7c007840901d6027475740e7806e00d479440bf8806003a05dc409016f100c7464073835e01ca03fc5e1032d01ce00c86e30dc21b94039807f04ca02dc092809f1d7639a40ac80bb17463b1205bc6e103aa096c37186c50d821c8c0248075210a0c0c1808961004e184a03fcf0b00e7006403c8073001202e405f84930a6e3aac080879e80e70dd436287230012078c29b8f1100e60d5c502807480e7002429b8f1103c60dd41ab86c50d821b8439183090f0e2c9450280b7072e3e4a036c06d081201fa036c3731d0a057c7634019803201cc1fa82ee803301cc00c82f1060a0fd409d40698a26002200cc06900e624bc073921b00da006484295570011039e36286c101cd01b649786c50d8203ac0369467061101a6039826100d20fd41ab40bb8dc61b84372809f1d71006603986c50d82006405d80e7817e02da00cc01901ce39fa00cc07307e20064004871d0b9213ac2e340198dc61c8c00c8eb480e704d437186e100e606bc185800c80e700240d48135035e1b8c370800d085a14a40ef80730359077e17b82ed1afd06b637186e1001a1b1439181ad059252343b48f92835b1c7490d9388835304d437183871b2904d609a86a5031a002209ac305035e4bfa068c619001d02b6296800880ff39ac5138e6e80d31c943918949125d003e00a80d1001e32ac0348009041e1e2c17a800f197a06a408c800f035a01a4004859d1246042c1b58c3a801f077c03f80690dfa002439a81e7201a494c16785390f160dac0568e1d026a2c6c56a81ad0de606a4187800f023212bc2c68f9905fa1fac43e87dd04d20e4c7c387510be2319209ac00900d214e43c581ad201a0b3c37981a90e6a1674007813504320f1417c8b4f16ce236c08c810a83cf01a41bd806906d61e2c0d4830f18960024034900d059e0acc68241df835201a40048aad061e0dac806837b04460b3c3c583270fba49dc3f487ff0726201c62541c18ada050a03fc07f2a95042e186832724ee1ffc1d0856d021506b60d4832f00d20024806837b059e1e2c6b78c6924e60c347ff40ad80d21bf4004900d001e461c05689128353230c5ee41358f363c54983410b8fd61ffc43e9247072604d41cf926d26160b0c06985830761038e270838880ff0b5c03f80e3002a07a203fc07f01c600545dd407f81c6)) (q (ReplayFast.packedGroup 6 0x5441b492ef0eca1d4c173828300a600dc2b8826d001100de01b8e512856500473240538dc21b8c18b40378032010c0278035000a019c015803105760da400794d70dca0e4437194011ca6185c056403180324e4c7a28f0300aa015c01980370062014c75f8f3f1d4605440c1844725de3d1c7a087670b5e11640c8405780d61d747b38f3b0e861b843728391210a0cf41a88ed7037a056417d8e4303aa289409b85030dda03e493d40559e06003c00c87250e3a0e741b18375076e225c029806b0eca1d9c3a9881d05d23f4c42e80b11e9a3d2424581db068216741f893fc80570064021804f2726019c01a800500560e741ba83ab00aa3cea029c03300a5015615d82e90faa1d2c0358033009a3b12029c6e500a900ae00c800504ce0014371802b00ae0a0c03f908500a60124a9d8ebe80ff010c0028f450032013c9c980670dc205440be818925de3afc7a3876700e2207426c82bf0b3a123202bc0050056010c7a28019009e4e4c033803500ae05440be92ef1d7e1d9c019881d010d015e3729085009254ec02ac1251d7d00ae00c8043009e4e4c0338035057600ac17387d50e962e4c977848902a20152015c035057608440e386e10dca0e440278067001e010c3718283005607e402b8de91ca201fc6528369240254ec19587e30ad2210c71e80930c5a55bc125409380ce003c02185fd0c0209fc76683d11d6214a4213407f8dc61b84021803500ce003c02781c700ae394437283910576084419e935506c202b43f181890bfe210c2f7842680af0aec3718049015a011c3008d491ca6506464a404f80ae013c0268e6880ab0cf4842404f8dca01541c8804f09fa015ca9d807f23f6015c00286e30d8a1b043708665011b184c179407f94be04646f5406d8552394a027c04f00ce003c021842680af0da41ba83951d01015601a80430d463a32027c0431d1a00d4351872500321c8c02a806700863a3401a80d7009e399c02b806d000a39d415d82e70fa61dac3ed881d00fe0ac4a7480932a3e116491f8e931d1217f490a407f96ee15b404a406d8dc60a0c14382011cf1015602a80431d1a111c7448459006a001473a82bb00ce1a8ca744055888e013c02b86e30e461b94141805503f201b4027821107a2010c74680350dc61b8437286a300ea0da41c88e611ca225b4652406d80863a3401a86e5232639a435180752a75019e002801904ce1004371806700da2834742406d808602dc033c043081e019c05d8f9a80cf103c20086e3008600147a280350e460efc841939b2ad63acc79685fd03e1013e002809c806b010c00c8f731cfa103c01a80430dca049438e818302fa1724004403580321b8c37086e51d86027c00c8ec3011a0da400c804f1d523b0c0218f731cfa4e4c01a875d1ece1b8c3728067008e041c5778c7103623c240c4817506ea3ddc76e81431ab64ea2033c01900863dcc73e939300ce00d43b188150dc201fa027c0191d86010c7b98e7d2726019c01a8763102a1b84036804f011a01fe57b856b001e0064004852700fd023600780190012134403fc5371eed013e00c8e7d00863dcc9c980350eba4b6c0028f370dc60da40238267009e01fc30d8f39028a3d4203fc6e30dca0e446ea811b164d019e0a8806700db006476186e30dc21b9404f406782a201363728124806b0064372803500d64bbc0198151024a3b0a01ac019023a3dac3718723080210347bb83bf210619fc0428ec300ce13c40aa8edc800b01b402180190dc61b8437280051ee60224094808d006a08641428e511eba0b848f683631a9500d600c804300da1b8c370800504b21c9439186e5019a0ab48f6836902c6008e0928ec8800b01fc0368259006a0a0c7438283021204a4002804d06d2008a026c6e30dc21b944b082f31d7a3bdc02681271e0203fc0ac8ed4800b04a437286e30dc2022400c86c50e46086472886a30d3a00147be403584b201fc03686e30dc21b9406791ed06d236540b180df006a19ec75e40df803219ec76140359c1e1d9c40e8035081e1a8c8ba80b10ad255d2067c259003201b43928723055a033637186e102520ffa002c2d50009008e8f680190d8a1b8439180230c9204ea043d1750162121a03fc25900da04a437086e3003239f40218e8d0d46394437287250e4639cca1582ad23da021c740406d84b201fc00c806d1cfa010c7b9840f0bfa3c8c707876504a220cc066407f803201b40218f730d3a183c7be406d808601b434f86a30c1e3eba036c06d0bfa010c128807f0802033c15e8259019a00649c9883d0ece1a0c3078f30819f17f4036804300fe0944056c40100324e4c37080ad019b18b4023862a815b20fc41e87d50ece0ba4708839d02a20d82046c2591e5901fe371800f0176103c7cd81730c1e420c02b8faf1d6601fc796406d80861b8c74686a300da003c05d8e85210605cc3078e6700ae3a4c739807f857a2d62036c2510dca010c74686a3072208fc371806d00fe50dc0238c950e1a21a43f4933880ff3a3c0218e8d0d461b8c3708e5104b210540bc406d835e1b841f883ef02e20afc0f194468087006437186e1011a01b405680df008639f4747817904ce01fc30783f11d261a7c3068e5080ff023400c80df008639f40bc82670dc61b840948e510d3e057c749404380da02b406f808d00321b8c37080431eee) (q (ReplayFast.packedGroup 6 0x1c00286e30d8a1b043708024803b001c00286e30d8a1b04370801d00460096013800c8047001c00c8810803b001c00c871d0e461aa400e802500563c5c00280e10dc21b940038fb500323ddc34f8391035e0184371841708ea106c060803100f20bcc4b0816b04c61e4c3cb802301de23d2018c0070d8a1b04a5e402b800e00947da80191eee1004774805d000a06f420d83ad1f59009600e80050e46107401892290aaa16c4226401d800e001436286e1003a009401584250a82097ca21808080570094002801d01ca1b0436384fb08361d1a012c00700321c8c38e86a9003a00140c581850b8a3a2a00ec01d000e001436286c100b60094013c25f0c25009601a87231ee2113200ec00700321c7439186ad0d821b1c7da8f771dd213ec2e08fb31f5a0af4231805d038a1a8406b81e10ab6204c20080ca800f00141318007000a107400e8007004e001420d8417004600ac00c871d0e461ac437084d3004a37a479186a31e5900ae00c871d0e461ac401386e10dca3dac7cd86a3028d009637186e109a617b46eb402380321c7439186b10dc61b847bb8f2f1f5a3e7435185ed1ca1007600e8023009a0014003841d1d95008e002818b00a90076372801d024a1c8c00c872500460ad400e8007004e1b8c370804f136e50f43b083f107fd008e3708027003a075400380190dc61b14391802308ee00940268ebd1d8617b46eb80c30a0a1d840418e5107e21a8c34786d508863b22012c0050dca3b1c079816f1e1e056c7714023800a105c003401d806e001e002800f0086062c0bf80071d96101c01a8ec6800f010c00280330e4600643928007056a0da415682690316007401386650e3a1b84372802317fa31e41868025005617142b88ded28b6334a012c6e10dc6375c00c8f2f120617b4aaa84491f39008e021800500661c8c00c8725000e0ad406c802503160074007871d004603ac7c6403384c60012003c005008605fc0c5801d001e009c00c86e30dc2012c0038b8f16f20f4c02980231f3a00cc50e40538e3a3b1c6208008800f0014021817f06ea0da400c80071d7a3b0c1428ec11f223b12003c01d000a010c0bf837506d2062c0078027000e015c029800880af00647bb8f8d050a3e447b04007801e3cbc003805380e23d64280890280970014021817f0316007400780270dc2012c084804f00a63c047508f2f03622a8c0384053800a010c0bf802708fe062c025800f0dc21b9410c836906ea2ff47c880231f19013e00c8ebd1d860a2c001404b801e001437186e10dca2e3c5bc80b307a6234c7634043801e009c00280190dc61c9438e86e10e461b941318045056a168c02782cb1d7a3b0c145825f0086041450e401d804e001400c87250dc21c8c37280e1030a098c0bd807b008a007402582b500860c8408482d104f6190c22940438e46006439282b50dc61b8475e8ec31d8e000c2f6828b171d009e0028043038e06140138057000a018437186e500920aa40298dd9149e30a464c811902d61e5c9dd405b883a001202bc66523f6009c0028043030a014e27e80050dc6012415490850e22237c7a7841b001d009e0028043030a038433280190dc61c7437087230ae2014c3ad800900ea16dc3588027105a0032029c00500860614371805305520322029c0190e4a1c8c002804304c6038435b82ad0dc6014c7bb8f2f1ec20a141548b9080a737e4021c0530086001400c81af009201dc0ed80790155014e02980430ae21994371800f00ae1d6c31380750c4a08ec3408e5280af14340384053800a014c0078057031605fc76585190dc6189c03a86250c3e37543408dd080af003c0028019008a098c0278ec300063af412f8ebf0c4e0e6a029c05300ae013c76586e3015220b2029c04f00ae014c0024057808615c433280050dca13f4212818b0eb6049400c871d0e461ac43718ec31d921a8c036405582fe3b2a029c1772541013e00286e502fe0492021c009000a0064392871d0e461b942e385c501ca10940c5818104c6097c0229509056a1e142298473021226a47618ec71d7a3afc00185ed039d00de03c8004806b001437188d280671124aaa40318dc20692003cf2f00563af2002c005063a001a015c6e10a0e136403840238a0201c2003c00500325552002c00900560014011818902fa071c1ba836900861b8c372879f0ae200c40038047020e4ea41cc8c7080630e547624007806a001c0218067009e00140a8802302fa06242ce86a300324e4c9778763102a3b247d684d10a4d00ae002836906ea050c37186e10ada2b440238aca8047010c033800f000a002438e8ee4800b010c37280310046001437186e105e50016021800500623d140278067006a17f4026802b1d9100c600386a3006900ae37186e10dca00cc039833d01ed001e01586e10dca0e4400c8043009e4e4c0338035000a1b8c01882bb006e0e741b1837505d20c5c3ea830d0e962e4c341806b000e00cc5b783290df21f743f4834725e2015a01bc03500860014033804f005600c43708037210a014c02d80550092356202dc6e5009254ec02bc1251d75015619e82bb00b6003c06a885900921b8438e8de903aa05940eb8e3d0b9214a470384af09ca3992029c33d1e26216477383511f1100de01a8043000a019c027802b00620aec37086e5072200649c9800f0dc6) (ReplayFast.packedGroup 6 0x237c025886b24ee4464138925f12d1012e938905680870a4402380430012084c129404386de00fc021804b008e46249288106809715c414884c500e9010e0238992807f0dbc01f8047001e189c612403f86de011c007807504ea187c61140398c3a003a01bc30d0ead00d606983ae8067189c018d3dd001d00b6311800e803b0b843cd4013802600740e140258fba49dc8fb87ff24da0d6c1d0401d86f6009442b401787a6003a009c049002e036c004801d0082004c2d4805903da0b8430d8039005e0a3a012c031004a00d4019802d00120b1c007803716162bac0208877260a14745888429161a460c3d3821124322c3a01bc031006e00b42b69301009231b201ac2a9005b00d400b81c1005a00fc1b580dc805b010c01a81cd0066003c00480dd282e040c00a93010059010e01a81cd01ba010c019800f001214d40818015182650a42518bad055e4c42021c03501ba4c041b5803f806a15b46364035806a03740198103001e002400a8a8114d600fc5888041285214bc5858a9b03fa2bea01fc0330206003c0049417161a1bc400b8ac70cd6508201ac033001e002406e94170f1200fc01a8b11161618545864035802a005c0048033001e1e24a0b8103006a2f3c6088c13039a09f201fc5350e6a19841188f5a806b005c1b580db260216a2019c015074a00cc0e18035058e1494a5a8cc8806b00cc00a8a8116260b1c292870d10d6207c01a802515d6460c93d82110d7a135c1e99571161500d658680330c3e2c4a019c03500662c3401f8b0b02961874588403f806a00cc30c8b0c806700cc00487350f6900d62b68151002a04940188115006600248068da70a1e0dac0a6834918d900ce004852b006600d401880250b3a00dc0e688af15d60dac54d810b020500de00b80da806b005c1468d288067002429583810062009427e836b00661e4c0b381330b5100ce012927703a100c600a810e805b09f4608402781a60c7a00bc017004e01240e1402786ce005a012c11502322baa00bc01706ee070a00bc017003a01f40044017803a040c00b869b002a00e41d285a9061a0b143fa887f2aba018c8f7930b04d21994a718a6d0699005e1bb81c3002e007602381ca802f0ddc00b8e270082384a00bc1110511004e00a83a4801b0cf40238a31001a0cf40238e9480230054614400d867a011c00a802700ea18c438480130ca2004416d8017005a007411f80250cca1a041bf8211001a08d400740258ca20c64354401d861a0b6c34d86ef004a21440d3866501a61aa400e873912e100b619e8075008e009c00a801300220b6c611831904f1005e15e82bb10a20c3418d40118d3618c419e80470dde45c49e2839f0cca200443687ed23e200441619339184600c4007936117e9004623186ef0cfa215491d8b93107e18ac292850d002e071409c8011062a3dd4923401786860d1c1898f7480270cf40238015004e01d4377803322e24f141cf87ff10021ff493b886d0fda47dc8f880170cde00b410481c5002500b65428567005a303a009c6ef061a3bfc92f9339041246e414981f302ae00fc0788012802f0cf40238015002d004e00983b480670cf402380150dde00cc01a80230d3e0b840a48a6f168a221492f880503660e8201ac33d008e3d8a019c015067a011c00b833d00ea0a0c0238015004e18c437780230d3e052443e887f110a49e43f688050f320e8455b84f9178100c61f887fd23ee0cf4023865114f200b417f4027801217f403a86ef0e12005401393c5073e199440087ed0c3e1804007933904720222013c0270c3e003a013c2db002a186c19e80471e1a2c9c1c8830d0dde009c300816d0366069a013c61f001e186c37790c123f64f1443e887f110a13f416d92770fda20141d081c7039a005478683911496497c10480790419009618686ef034e0bac99c85a50eb24eea006c09b008e1c24200861f047600346488b231a8a0f1c1fd8e2c80471f7493b91f70ffe358c39640198fda1a7c93a401780ea0e4467882a5002e2e3432b8022802f32541c88d490dd2005c9e2801902b9005e6a4839119e23254152801712f61ba403a863105ba0b7c00e801902924c1c43e82850439006611f80751a920e446788c95002e39142ee866d0cca510c00c8dfd0fba1434a8180c6803b21440d382eb08c619f40df883906a9005e37480750c621c2414f801d05b60b7c0128027002e08ac99c4023992a25ec6a4807500460a7c018801d814a0e7c300801c80631ba438482db004a0ae40138851034e0bac231802b81a606fc18f4027847e180411a8211260d0096384824728ae1fd410887ed27aa08d2011c6e90c6239142ee8023004a091c17e88bb0fea1fe493c87ed110a1ffc99c82090e5a49fc07683a10576055c07884630711009631882690c9219949838b9910a1008e37493c50f363a748b8846303ea1f2200ec8010fda4ce200cc3911bfa32541528292800f18743138a38800b0014011841b0046001403c86e5024a00140118079000e0064370871d0e461ab400e802509b205c41d1888b09fa06843cf80770dc611d4060803105e500960028023004a100400e8007003201c47668ec70746098c12f8ebd092a3afa012c005082e008e0118024803b001c00c871d0e461aa400e8007000a1b8c36286c10dc2009402d807902de3b2c12f808c804b)))) (q (q (ReplayFast.packedGroup 6 0xe52035c00504c60f0a032c00504b609840db405786f60012007c00f152d01060078994807f001439a824c805340340024013807a0e52007c009000a0074009800f18f600545ff837b14520c347ff88a2801f00141bd803d000a005400e801309b2050c0079417005200fc0208ba9045e08cc5fb4041800a00f400e8015002613640078029007e505c0a180570081016e09680048097001429a9417017212941a7404180962882014c005007a14d4a0b8735066a128c51d400f807a001400e80130286003c0a5802900b6275c50f835304320dfc0208efe80b700f400e814300af0734980811522fa30f2014c03d002a050c5d4822f0266073401083a110562002007c03d002a004c3798143003a00fc0148ba9045e04cc0e6802100920e8413e85830b0a20043fe87950fda47dc0b4834706864c2c007831305860cda014c03d000a007400a803f02861cd400984d90052275c0258a210dfa494c02b81b52846287c1358a2280af26c4017835f143d012e01e8143044e0d92014c03d003a005401f8013028607349808115005200e46394029800a0054092873509b21bf49298029007a050c0168c71005e09ac5a88c7505c219a48538983216500a601e80050e6a1bf492984d9190616d42dd801fa5e6204c1fb801f0792401c0148072807f00f40a1803f17f500761b5800480270014004856700260dac01e814318d600749808382803b00141bd8a188027001401e852b0dfe1cd400e8013030d00fe512930118ed00f61bb80048053204c1fb803d00524bda01ec057007e016c01e804b1fd5016e8ec8553227100fe01f80bf00b5015e02b803f017e409a02bd033007a4772028c0af102d013e18686f5034d012e81485532065012604c9126808f20ac43f4043802a2f52020c66505b642b2007c065001d00fe207800e807b102400740338a36003a010c50f001d004e2c58012803b12f4009400d8e2a004a003c4690ba500160208033000a0034073807d003a27bc0238043000e0c3c0d58e250cca09a4a2d8571098900760028043008e01040198669001201f438a801d0096001c0068057004200f41668853110a50c439684290de6066403d402180fa001c0238021010200342e7830f008200cc2b68623001e0fc401f84af0de6211c43f8f86808701b42b68048808300241a5801d802a002403e801d0066196c0278359071d00760038005001a020c10c804700fa01044f780430ada0124028807f06c6007402b4043808227bc0418005001a001c023807d007a01b4028807f06c606d402b4041810600140068007008215b4191806c808300140068083000e0c8c0244007802a01ac021400580fa00240208033000a001a035c56d00e9015e0e0806a808f01c42b68046806700cc2b68078800b1754982865f005e41b48c3835d275a001440980851fbe01bc04b91c6800b162c0024007800e015c004807d0cbe001c1ef849903fe01dc0dd4007800e003a002c715097a04ac38180050ab5021e37d8122801b00345324083801a2d92040c00d147101fe00680c480fb00340e1407b801a36ca03cc00d166d01d60068bfc80e300346f6406d801a334a035c00d15a101260068abc808f003459d4043801a2a3201fc00d160900f60068af6806700346f440278aba004a006c027029e0032018c0d3057a010a013c009006200340138363007a010403d800f0c4e1622018c00d00ea009c1b1803f042200f40358078804f0034018804100f2012404d82110066011c013406b80d64c9a013cb6316aa239c1bf81ed28da00dca008463057a07140134047806600f403c800d0136084401886e90db20124020859d0ada2b3c55288c506fe07b4a368037264e500423182bd05be071426f806c806700cc0064031807a003403c8049007e08440238c49264e14640188074808f011c0068049007e084403c8f210fce21c403e870d00e21e3c31383f1001d01f60068075007a01ae28c8030808f01d40068049007e084403c8041194e4d543f38871007a4d84018403d807a00340208deb006700cc03a403d801a010403c801500d6050c03a8363007e084401e87e710e204fc93884fd01221cf403d804703ca543a03dc1b9001901ae03a806b0092003403c803f04224c9c2b98c3c80d70034020806b006201243138c7680d713f403c82c5100221fc1d0930b24da071c33285711cae170c220813e807f121401f400d80920aa40068c71199a0aa46ec8aef0ace01ac009400d80fa0034024856d00f20aa48c48a9e801b01ec03c811b00920aa40068a9e80fb145403d807d05520da4645800d86ea003203ec519001e01ec42d800d055215b41b48a9e80f701e41548e950ada317c3748f2a80f30054154872b029e012403a85d7002a0e940ca93dd01160b4485b803e807b4d54790803c80ef162c29485c31e9e3dea039c55b002501c60248a3480db0ebc2b383b080d7014403a406792d60e4a031c08b0025012e331804a80c311dc029405b9fce154c81040598a7214d488c835f049d015e3be800880ab505c1404005800a0432029c0050489013e002819a809b00148d9404b800a2082023c047001e012c31381a2809700fc1088047002a003c3138391286e4c9c8c18c770232278201fc09b007d011e0a5803f808e00fc00689928087118c1d8403f801e0dbc01f8043008e) (q (ReplayFast.packedGroup 6 0x25200bc015002e002416c80be802f0074000801700460024014802b169a2ee402780350f19013e17093d7179100ae0008017003a008c0048029006a00ac3c640358ca602f408f402b975619a401a802b0ada508c53140359752508c5a0402ba8422cf2012c9b90ca6175c05e8120804700240008017005200e40638080802f000400a83908003007400b8001012615b404c401780ba000400b801d187e3e3c54c40178056009400b8001003a1bcc2b68a9100463e62015c025000200742c4402580ba005c000801d18ee31ac3798c3d05fa3e6413487dd24ee47dc3ff872d1f0e467c9e6866518ea31cca9a8b50802f000400e895280030c34000809300ba0acc04a4001a4be1f7493b87e90ffe0004012925f0fba000400b8505006600242648029017e01541bc86cd11563802013c81719a9009607e94748003000400bd25f0fba1fa40048029002e04cc40b947519a9005e004859d24be49dc3ff87dd0fd247dc6da8db1128a51d40b686f524da4c2c171919f002e04c42c08547058607ec19b4001a4be1f9441187dd0fd20c342b280090ad200a400084d70d6a12bc8dc8b07002f497c93b87ff0fba1fa48fb947502da49b4985813108c60b0c1cf803507410006004802924be1f748fb87e7061a0f442658025013e02b400b802b004e05b437a930b047e1afc33280010b96184c1404027801200a40528e091c02009c151951a80571f7492781330df6139a012c009014a497c3ee924f004a02a404d86cd0dce1a240048029050241b41bc8e00804f38041058b80801700542348052800f199400380b10002007433582e500ae01d44f04007803a000433580070016034464a400b80020074335800705ca19c4650866529c64864134821128ae311a003c14b003a0004338800b01a2324a000c015000e0004335866500fe02c400380010cd601fc338878d0017194418c85fd0cca002c353400780ba000400a8057045e009c33585fd00d23024004813300420294024882b0ae220041d081c70196001c2e3402780020054335866500ae01740588009015a2fec19e822f181204cc282814d00264432000c60100020c3433c8027248e05b402787eb0fda49dc4009355073e06cc05a40278002173418686f1068a1fac97c8093095e017a005c4691ee20fe41e586468003002c00086650cd6023433880970ca20244013802b00bf025402ec029001100ae2fe84d90171009e046865114f208f4045400b800219ac338814b00f21994a71826900161f745cd91ef00dd002e4ec9354800319c433585fd0016015c013830d0fba0c1c3f48001248d009e0a593550422486452b92730809000637886790cee000402f86030482009ca3a880110fe0e841cf926d05be06fc18685a10056497c3ee875109c2151c1d7402b82a606cc1d84027861a1fac3ac87ed24ee4be4442880126aa497c07a926d07420e7c10b81bf05be0e9c1d4882f096e12ec2d085868017000418686710cd6199401392470fda002c4008cf119de0e7c18c82d2804f0c3433b86790de2180c01387f524f20c1c3f687ff28ea0e847d0802a804f1bc433c86770002017c301805d00ae01c41b291ef004e0a148b840718de219e433b800100be180c02e8283061a19c4335866500b249b40138cf119de01c418c86511e0e019a013c571061a3c144cc818f0ffe4be4a3d84ad004d01c62fe8cf119de335c059833880bb0c34192803728da500477f87dd037e0b7c5cd875101f613841c281d7075e15442588f05199900ae18687f50ff249e41838847110a1ffc92f80f524da0e84071839e80171fac3f6927724f220041e040018ce219ac33280010016023406180728017052c03c92a700e10006186866b0cf21bc4015805d0002002c05091b928da1fb411088010f6231741cf402b8cd60c3433b86790de200ac300924680571d643f6888510021cbc1d0802b073d0166186887d10fe221493b87ed100a0c9ca659474803f01640c4809b0112032406280bf015616d400f40c78cbe02f61ae80c680eb01d462385e7154902d62e680bd042a086c06980b504320c3437a80d700be46e41b888510fd619ac97c82e70ea6168426685470add035e06980bd037e0c3418f836d233e1eac2d0887d10fe077493b87ed116502d60df830d0dea118c2bd930b10fa21fc93b92f90fda497ca3a8153016a1ea427b40bd8b9a0c3437a940124da0bac893890d2752085410c821b10fa090c0de80d324ee497c7d080b50faa18d2018c037280251b41bf8eff037e017401840b987fa02e405e40d598e604645d940cf9bd618546ec40cd8ae2032e05285c480b3026c05480a50011010e04d80a8807b00f4021400580b20012064c03d1cf5029e01e80a6818f1f6400240c5807a320a061c48f0009030601e845a817f505400240bba1c6001205bd417000902ce29780048163283c00240afa62a0012056c535000902ae29580048153494c00240a58e6a001204fc70f00090276380800481371bf40024099807a2a4a04bc03d1a8d025601e8236812700f40a14091807a2502046c03d1a91022e01e8d3a811300f40f54083807a2642040c03d17a901fe01e8bd680fb00f45e9407b807a2f6a03cc03d1aa901de01e8ba480eb00f462a4073807a2d82038c03d16c501be01e8cb680ab0014806805480db001401e90cf06d6) (ReplayFast.packedGroup 5 0xc00081190126001c0a9800f00b24c2c00c9474800f000400181190126001c0048029014a05441d0827d10021ff43f691f70016007c00885710b8e00340168017006e51d4322821108be48646d5401798ea0094638400d9f0e4fdc00640118e5e49b4006c6f318d5002e06a86450501001e00480030002046404980a5005202dc056804b000e0c3402c919f033e0a02003c09302a2244406a800704fa05340e3815302c2032c88681db2239000e0008003001600340e3805d001202fc3738011002e006c01086652835008600b815702a20cf40a684d1003e2fdc0038013221d006e04985050129005e5ff850518150046001833d0026002c00480ad02a20034001833d00ba05340e3910d0266008c6058c0904fa0152006c0090176002e001833d00120294014801b002e0084099800b186e0044024809b0ae215fc019400b80420024014815100060cf401a8141029a01ec099801b067a00345e4801306224434033809f0d46002c88540358006008409980090052006c00b80a5067a012406685710afe027c019c00d0016171a010c0090052006c00b815100060cf40008113181200e40a68281012a00b4602806b005e019405182e11685006e019802117dd005e00480290006007c0088017007230ba00bc003001200a400f8011038e005c003803d05020ccc5e14017803e071c01c94190079004661b8c2b1812001c09980472181000e0008151003a045a000c001003a00540018ba90ada29da001c0090052005400e800100061e341128bab00222fec5f78f8710fe1fb440b8bbc802300240148001002a00740a8856d029a29fc0a881330026049484940038012007400a80010022195c38980290006097c00d805b01360ecc029400380221c4c32b8151006a005c133800304ee030415580bb008900d61318029015e016c15380848007007400a800102a2004409280132176005c8628657050642d413381f3006a00ec001829d008a02dc05f86cd13f100ee01d876d19f900d632b8713015d005e00e80150002004c00886570e2618c4141815104ca0bb412d82610012029409290b51fa242ec86387ad0f5e3b6496d875f03ee463c70790bf21a601b414a804d0086087a008c011000200545e28001002200545a4801d05ca005c02e8c08802f0c445fd8565095e0144102808704d21e342e58062802300540088017000200fc03e8b4518520b8400480bf006a02740978bb0807f18540048035817e02b405b809d185e02045d9802b893200fa008c017002a0074000802d002201f45d88b450dea508c17093c50f1a04bc0048665184600a432a8d188047005400e80770266))) (q (ReplayFast.packedGroup 3 0x2e0018009014a082a003c0010dd5001600080930ada020a001c001000615b402040038002010400a822f110e020c4d389a3133a00240478029132e00744c6810b000a00ac1af4001802a007400180010232044c0038deb00ba002c00480a5001a02dc007802d1bb1003e04d80a9003e024c01780bd0baa01ac0328b7b0e32029c09e400d8002046463d830d0fd649dc19282111bd6378401c8485019d002e00080030232001c63d805d004e36d2003c003000204640038c770016191402e8db080170004001811901260164985926d08c60c344ac87eb0fda49dc93c8801064a0e841cf81c903a60af414d831e800f) (q (ReplayFast.packedGroup 2 0x182001c00900020c6405683e08003015c00a80010006001400480a5000e002c105822f137e0b8400e89e51dfe084490c8a5b27ae0d92005c007001216740028001002a08bc005801d001a084400789ab05c21e6c1b2400f8532249c018400d803a00040018005000e002c90c85db008215b44c494231341) (ReplayFast.packedGroup 0 0x15001200a400e80010632000c0c683e11126027c13280130fae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37090 : (runProg 6 (evenMask 217) (s37090,get4 s37090 0) p37090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h78 h79 h84 h92 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s37090 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z6800,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z4834,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5382,Z1818,Z1818⟩,⟨(R u52 Z2620 52),(R Z5806 u127 127),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R Z7005 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u93 93),(R Z4944 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2038,Z5479,Z2038,Z2038⟩,⟨Z2852,(R Z5994 u31 31),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z418 65),Z4292,Z7232,(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R Z5024 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2244,(R (R Z5585 u93 93) u127 127),Z2244,Z2244⟩,⟨(R u121 Z3048 121),Z6294,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z587,Z4709,Z7554,Z587⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5284 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2415,Z5688,Z2415,Z2415⟩,⟨Z3415,(R Z6570 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,Z6857,(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z4863 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1857,(R Z5402 u127 127),Z1857,Z1857⟩,⟨(R u52 Z2677 52),(R Z5831 u127 127),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4067 u78 78) u93 93),Z7064,(R u7 Z303 7)⟩,⟨Z1114,(R Z4961 u78 78),Z1114,Z1114⟩,⟨(R u102 Z2072 102),Z5503,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2888,Z6046,Z2888,Z2888⟩⟩,⟨⟨(R Z487 u78 78),(R Z4372 u93 93),Z7301,(R Z487 u78 78)⟩,⟨(R Z1282 u93 93),(R (R Z5041 u78 78) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2260,(R Z5613 u106 106),Z2260,Z2260⟩,⟨(R u126 Z3203 126),Z6356,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z4747 u78 78),Z7661,(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5312 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u46 Z2458 46),Z5705,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3454,Z6628,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z6889,(R u1 Z44 1)⟩,⟨Z932,Z4884,Z932,Z932⟩,⟨(R u102 Z1951 102),(R Z5423 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2757,(R Z5852 u127 127),Z2757,Z2757⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4107 u78 78),Z7112,(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u7 Z1145 7),(R Z4979 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5527 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z6122,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z523,Z4448,Z7400,Z523⟩,⟨Z1361,(R Z5198 u106 106),Z1361,Z1361⟩,⟨(R Z2292 u106 106),Z5636,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3317,Z6426,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),Z4784,(R Z7770 u31 31),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5334 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),(R Z5766 u106 106),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z6928,Z141⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4903 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1993 7),Z5447,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),Z5869,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4221,Z7169,(R u71 Z365 71)⟩,⟨Z1197,(R Z4998 u78 78),Z1197,Z1197⟩,⟨Z2202,(R Z5564 u93 93),Z2202,Z2202⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6200 u31 31),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z559,(R Z4584 u106 106),(R Z7460 u31 31),Z559⟩,⟨(R u92 Z1423 92),Z5241,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2346 u110 110),(R Z5664 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3353,Z6478,Z3353,Z3353⟩⟩,⟨⟨Z783,Z4810,Z7833,Z783⟩,⟨(R u102 Z1751 102),Z5355,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2548 121),(R (R Z5782 u106 106) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z6758,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z6818,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4839 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u52 Z1834 52),Z5387,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u99 Z2655 99),(R Z5815 u127 127),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3975 u78 78),Z7023,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z4948 u78 78),Z1082,Z1082⟩,⟨(R Z2054 u38 38),(R Z5487 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2858,Z6006,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z427 65),(R Z4311 u127 127),(R Z7259 u31 31),(R u65 Z427 65)⟩,⟨Z1232,(R Z5029 u78 78),Z1232,Z1232⟩,⟨Z2248,Z5590,Z2248,Z2248⟩,⟨Z3071,Z6306,Z3071,Z3071⟩⟩,⟨⟨(R u92 Z591 92),(R Z4734 u78 78),(R Z7599 u31 31),(R u92 Z591 92)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5291 u127 127),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2426,(R Z5692 u127 127),Z2426,Z2426⟩,⟨Z3424,(R Z6582 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z6869,(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R (R Z4867 u106 106) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R Z5407 u127 127),Z1871,Z1871⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z5836 u127 127),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4083 u78 78) u106 106),(R Z7073 u31 31),(R u7 Z309 7)⟩,⟨Z1121,(R (R Z4965 u78 78) u127 127),Z1121,Z1121⟩,⟨Z2076,(R Z5508 u127 127),Z2076,Z2076⟩,⟨(R Z2926 u116 116),Z6058,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4391 u93 93),Z7337,(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5045 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2273,Z5617,Z2273,Z2273⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6370,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u46 Z656 46),Z4768,Z7677,(R u46 Z656 46)⟩,⟨(R u92 Z1637 92),(R Z5317 u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u46 Z2465 46),(R Z5754 u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3471,Z6664,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z6895,(R u65 Z64 65)⟩,⟨(R Z941 u20 20),Z4889,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1963 102),(R (R Z5430 u93 93) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2767,(R Z5856 u127 127),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z337 7),(R Z4112 u78 78),Z7124,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z4984 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2137 46),(R (R Z5543 u93 93) u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u121 Z2953 121),Z6150,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4560 u106 106),Z7423,(R (R Z541 u67 67) u79 79)⟩,⟨(R Z1365 u28 28),Z5205,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2297 46),Z5640,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3321,Z6438,Z3321,Z3321⟩⟩,⟨⟨Z764,Z4791,(R Z7783 u31 31),Z764⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5339 u93 93) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2506 u110 110),(R Z5770 u106 106),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3525,Z6733,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z6940,Z163⟩,⟨Z1023,(R (R Z4927 u78 78) u106 106),Z1023,Z1023⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5453 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2827,Z5958,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z369 71),Z4248,Z7194,(R u71 Z369 71)⟩,⟨(R Z1207 u20 20),(R (R Z5012 u78 78) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u99 Z2217 99),(R Z5569 u93 93),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u57 Z3019 57),Z6218,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z571 u28 28),Z4624,Z7475,(R Z571 u28 28)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5253,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5668 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3372,(R Z6500 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4814 u93 93),Z7845,(R (R Z806 u78 78) u79 79)⟩,⟨(R u99 Z1793 99),Z5360,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2560,(R Z5786 u106 106),Z2560,Z2560⟩,⟨Z3572,Z6773,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R Z6830 u31 31),(R u1 Z15 1)⟩,⟨Z864,Z4844,Z864,Z864⟩,⟨(R u52 Z1838 52),Z5392,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u99 Z2659 99),Z5820,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4012 u106 106),Z7042,(R Z269 u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4952 u78 78) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2059 102),Z5494,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2873 u127 127),Z6016,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z436,(R Z4332 u106 106),Z7266,Z436⟩,⟨(R u57 Z1248 57),(R Z5033 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,Z5594,Z2252,Z2252⟩,⟨(R Z3118 u116 116),Z6328,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z602,(R Z4738 u78 78),Z7619,Z602⟩,⟨Z1584,(R Z5302 u127 127),Z1584,Z1584⟩,⟨Z2438,Z5696,Z2438,Z2438⟩,⟨Z3430,(R Z6592 u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3742,Z6874,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),Z4871,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1895 u38 38),Z5412,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2719,Z5840,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R Z4091 u78 78),Z7078,(R u7 Z316 7)⟩,⟨Z1126,(R (R Z4970 u78 78) u93 93),Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R Z5513 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2930 u116 116),Z6080,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z499,(R Z4399 u93 93),(R Z7362 u31 31),Z499⟩,⟨(R u92 Z1317 92),(R (R Z5050 u78 78) u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2277,Z5625,Z2277,Z2277⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6398,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z4774 u106 106),Z7706,Z663⟩,⟨(R u92 Z1644 92),Z5321,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2485,(R Z5758 u106 106),Z2485,Z2485⟩,⟨Z3491,Z6688,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3806,Z6900,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z4895,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5436,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2800 126),Z5860,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4119 u78 78) u127 127),(R Z7141 u31 31),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z4989 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2149 46),(R (R Z5548 u93 93) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2957 121),Z6172,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,(R Z4571 u106 106),(R Z7435 u31 31),Z546⟩,⟨(R u92 Z1373 92),(R Z5212 u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2308,Z5645,Z2308,Z2308⟩,⟨Z3325,Z6450,Z3325,Z3325⟩⟩,⟨⟨Z774,Z4796,(R Z7788 u31 31),Z774⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z5774 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,(R Z6739 u31 31),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3864,Z6965,(R u84 Z181 84)⟩,⟨Z1046,(R Z4932 u78 78),Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z5467 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2836,Z5972,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),Z4263,Z7203,(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),(R (R Z5016 u78 78) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z2224 99),(R Z5574 u93 93),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u57 Z3029 57),Z6236,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u92 Z575 92),Z4649,Z7516,(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5269 u106 106),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2401,Z5673,Z2401,Z2401⟩,⟨Z3382,Z6512,Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z4823 u93 93),Z811,Z811⟩,⟨(R u99 Z1799 99),(R Z5374 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2596,Z5793,Z2596,Z2596⟩,⟨Z3589,Z6782,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R Z6850 u31 31),(R u65 Z20 65)⟩,⟨Z882,(R Z4859 u106 106),Z882,Z882⟩,⟨(R u99 Z1849 99),Z5397,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u52 Z2669 52),Z5826,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4057 u78 78),Z7049,(R u102 Z289 102)⟩,⟨Z1107,(R Z4957 u78 78),Z1107,Z1107⟩,⟨(R u102 Z2067 102),(R Z5498 u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2877 u127 127),Z6032,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z456,Z4345,Z7282,Z456⟩,⟨(R u121 Z1270 121),(R Z5037 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,(R Z5609 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3197 126),Z6336,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R Z4743 u78 78),Z7637,Z620⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5306 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5701 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3441,Z6608,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z6885,(R u1 Z40 1)⟩,⟨Z908,Z4879,Z908,Z908⟩,⟨(R u102 Z1903 102),(R Z5417 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4099 u78 78),Z7091,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z4974 u78 78) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z5519 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2945 57),Z6102,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,(R (R Z4419 u93 93) u127 127),Z7372,Z515⟩,⟨Z1331,(R (R Z5055 u78 78) u127 127),Z1331,Z1331⟩,⟨Z2287,(R Z5631 u127 127),Z2287,Z2287⟩,⟨(R u126 Z3304 126),Z6408,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4780,Z7722,(R Z673 u30 30)⟩,⟨Z1659,(R Z5326 u127 127),Z1659,Z1659⟩,⟨Z2497,(R Z5762 u106 106),Z2497,Z2497⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3824,Z6911,Z87⟩,⟨(R u92 (R u84 Z998 84) 92),Z4899,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1981 7),(R Z5442 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),Z5864,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4199 u93 93),Z7158,(R u71 Z361 71)⟩,⟨Z1177,(R Z4994 u78 78),Z1177,Z1177⟩,⟨Z2189,(R Z5556 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2961 121),Z6184,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z551,(R Z4577 u106 106),(R Z7455 u31 31),Z551⟩,⟨Z1386,(R Z5227 u93 93),Z1386,Z1386⟩,⟨Z2336,Z5650,Z2336,Z2336⟩,⟨Z3339,Z6470,Z3339,Z3339⟩⟩,⟨⟨Z778,Z4804,Z7803,Z778⟩,⟨(R u102 Z1739 102),Z5350,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2541 121),(R (R Z5778 u106 106) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6749,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3880,Z6981,(R u84 Z187 84)⟩,⟨(R Z1070 u93 93),(R Z4939 u78 78),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z5471 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2843,Z5982,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z401 1),Z4283,Z7221,(R u1 Z401 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 Z2233 99),(R Z5579 u93 93),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z3033 57),(R Z6260 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u92 Z582 92),Z4667,(R Z7538 u31 31),(R u92 Z582 92)⟩,⟨(R u92 Z1439 92),(R Z5275 u106 106),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2407,(R Z5679 u127 127),Z2407,Z2407⟩,⟨Z3388,Z6520,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z825 1),Z4829,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5378 u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2611,Z5800,Z2611,Z2611⟩,⟨Z3596,Z6788,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z6801,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4835,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1830 52),Z5383,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2626,Z5808,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R Z7008 u31 31),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z4945 u78 78),Z1076,Z1076⟩,⟨(R Z2051 u38 38),(R Z5480 u127 127),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2854,(R Z5996 u31 31),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),Z4296,Z7234,(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R Z5026 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2245,(R (R Z5586 u93 93) u127 127),Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z6298,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u92 Z588 92),Z4716,Z7572,(R u92 Z588 92)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5286,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2418,Z5689,Z2418,Z2418⟩,⟨Z3417,(R Z6572 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z6858,(R u65 Z29 65)⟩,⟨(R Z890 u20 20),(R Z4864 u106 106),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1859,Z5403,Z1859,Z1859⟩,⟨(R u52 Z2678 52),Z5832,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4068 u78 78) u93 93),Z7068,(R u7 Z304 7)⟩,⟨Z1116,(R Z4962 u78 78),Z1116,Z1116⟩,⟨Z2073,Z5504,Z2073,Z2073⟩,⟨(R u52 Z2897 52),Z6050,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4373 u93 93),Z7303,(R (R Z488 u78 78) u106 106)⟩,⟨Z1288,(R Z5042 u78 78),Z1288,Z1288⟩,⟨Z2261,(R Z5614 u106 106),Z2261,Z2261⟩,⟨(R u126 Z3204 126),Z6358,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4748 u78 78),Z7673,(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5313 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2459,(R Z5706 u127 127),Z2459,Z2459⟩,⟨Z3458,Z6654,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z6890,(R u1 Z45 1)⟩,⟨Z935,Z4886,Z935,Z935⟩,⟨(R u102 Z1954 102),(R Z5424 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2761,Z5853,Z2761,Z2761⟩⟩,⟨⟨Z334,(R Z4108 u78 78),Z7114,Z334⟩,⟨(R u7 Z1148 7),(R (R Z4981 u78 78) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z5529 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2950 121),Z6126,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z529,(R Z4476 u106 106),Z7405,Z529⟩,⟨(R (R Z1362 u28 28) u31 31),Z5199,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2294 u106 106),(R Z5637 u127 127),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3318,Z6428,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z720 7),(R Z4785 u93 93),(R Z7772 u31 31),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5335 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2502 u110 110),(R (R Z5767 u106 106) u127 127),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3521,Z6725,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3837,Z6932,Z152⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4921 u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1997 7),Z5448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z5871 u127 127),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4224,Z7182,(R u71 Z366 71)⟩,⟨Z1202,(R Z4999 u78 78),Z1202,Z1202⟩,⟨(R Z2210 u35 35),(R (R Z5565 u93 93) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6202,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z561,(R (R Z4587 u106 106) u127 127),Z7462,Z561⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5244,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5665 u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3355,Z6484,Z3355,Z3355⟩⟩,⟨⟨Z802,Z4811,Z7834,Z802⟩,⟨Z1754,Z5356,Z1754,Z1754⟩,⟨(R u121 Z2550 121),(R Z5783 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,Z6759,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z6820 u31 31),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),Z4840,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1835 52),(R Z5389 u127 127),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u99 Z2656 99),Z5817,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3976 u78 78),Z7024,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4949 u78 78),Z1088,Z1088⟩,⟨Z2055,Z5488,Z2055,Z2055⟩,⟨Z2863,Z6008,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u93 93),(R Z7260 u31 31),(R u65 Z428 65)⟩,⟨Z1235,(R Z5030 u78 78),Z1235,Z1235⟩,⟨Z2249,Z5591,Z2249,Z2249⟩,⟨(R u52 Z3079 52),Z6308,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u92 Z592 92),(R Z4735 u78 78),(R Z7601 u31 31),(R u92 Z592 92)⟩,⟨(R u126 Z1541 126),Z5296,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,Z5693,Z2428,Z2428⟩,⟨Z3425,(R Z6584 u31 31),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,Z6870,(R u65 Z33 65)⟩,⟨Z897,Z4868,Z897,Z897⟩,⟨Z1885,Z5409,Z1885,Z1885⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5837 u127 127),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4084 u78 78) u106 106),Z7074,(R u7 Z310 7)⟩,⟨Z1123,(R (R Z4966 u78 78) u93 93),Z1123,Z1123⟩,⟨Z2081,(R Z5509 u93 93),Z2081,Z2081⟩,⟨(R Z2927 u116 116),Z6060,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4393 u93 93),Z7342,(R (R Z492 u78 78) u106 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5046 u78 78) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2274,Z5618,Z2274,Z2274⟩,⟨(R (R Z3232 u61 61) u64 64),Z6380,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4769,Z7682,Z657⟩,⟨(R u92 Z1638 92),Z5318,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u46 Z2467 46),(R Z5755 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3472,Z6672,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,Z6896,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z4891,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1966 102),Z5431,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2769,Z5857,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z338 7),(R Z4113 u78 78),(R Z7137 u31 31),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z4985 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2141 46),(R (R Z5544 u93 93) u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2954 121),Z6154,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4564 u106 106),(R Z7425 u31 31),(R Z543 u67 67)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5206,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u46 Z2299 46),Z5641,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3322,Z6440,Z3322,Z3322⟩⟩,⟨⟨Z769,Z4792,(R Z7784 u31 31),Z769⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5340,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2507,(R Z5771 u106 106),Z2507,Z2507⟩,⟨Z3528,Z6734,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,Z6942,(R Z164 u20 20)⟩,⟨Z1032,(R Z4929 u78 78),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z5464 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z5962,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z370 71),Z4255,Z7196,(R u71 Z370 71)⟩,⟨(R Z1208 u20 20),(R (R Z5013 u78 78) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u99 Z2220 99),(R Z5570 u93 93),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z3020 57),Z6220,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4636,Z7485,(R Z572 u28 28)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5254,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5669 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3373,Z6502,Z3373,Z3373⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R (R Z4816 u93 93) u106 106),Z7850,(R (R Z807 u78 78) u79 79)⟩,⟨(R u99 Z1794 99),Z5361,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u52 Z2564 52),(R (R Z5787 u106 106) u127 127),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3574,Z6774,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,Z6833,(R u1 Z16 1)⟩,⟨Z869,Z4846,Z869,Z869⟩,⟨(R u99 Z1845 99),Z5394,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R Z2661 u116 116),Z5821,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z4027,(R Z7044 u31 31),(R Z270 u38 38)⟩,⟨Z1103,(R Z4953 u78 78),Z1103,Z1103⟩,⟨Z2061,Z5495,Z2061,Z2061⟩,⟨Z2874,Z6026,Z2874,Z2874⟩⟩,⟨⟨Z440,Z4340,Z7268,Z440⟩,⟨(R u57 Z1250 57),(R Z5034 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2253,Z5596,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6330,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z605,(R Z4739 u78 78),Z7620,Z605⟩,⟨(R (R Z1600 u79 79) u93 93),Z5303,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2449 u79 79),(R Z5697 u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3433,(R Z6598 u31 31),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,Z6875,(R u1 Z37 1)⟩,⟨(R u84 Z904 84),Z4873,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1899 102),Z5413,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2735,Z5841,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R Z4092 u78 78),Z7081,(R u7 Z317 7)⟩,⟨Z1127,(R (R Z4971 u78 78) u93 93),Z1127,Z1127⟩,⟨(R u57 Z2091 57),(R Z5514 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2939 57),Z6082,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z503,(R Z4407 u93 93),(R Z7364 u31 31),Z503⟩,⟨(R u92 Z1325 92),(R Z5051 u78 78),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2278,Z5626,Z2278,Z2278⟩,⟨(R u126 Z3301 126),Z6400,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u46 Z665 46),Z4775,Z7718,(R u46 Z665 46)⟩,⟨(R u92 Z1649 92),Z5322,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2486,(R Z5759 u106 106),Z2486,Z2486⟩,⟨Z3498,Z6690,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,Z6903,(R u65 Z69 65)⟩,⟨Z958,Z4896,Z958,Z958⟩,⟨(R (R u102 Z1975 102) u110 110),Z5437,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z2803 126),(R Z5861 u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4120 u78 78) u127 127),(R Z7144 u31 31),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z4990 u78 78) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5549 u93 93) u106 106),Z2151,Z2151⟩,⟨(R u121 Z2958 121),Z6176,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z547,(R Z4572 u106 106),Z7438,Z547⟩,⟨(R u92 Z1375 92),Z5216,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2310,(R Z5646 u127 127),Z2310,Z2310⟩,⟨Z3326,Z6452,Z3326,Z3326⟩⟩,⟨⟨Z775,Z4797,(R Z7790 u31 31),Z775⟩,⟨Z1726,Z5346,Z1726,Z1726⟩,⟨(R u57 Z2521 57),(R Z5775 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3546,Z6742,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3866,Z6967,(R u84 Z183 84)⟩,⟨Z1047,(R Z4934 u78 78),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R Z5468 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z5974,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z392 1),(R Z4275 u106 106),Z7204,(R u1 Z392 1)⟩,⟨Z1217,(R (R Z5017 u78 78) u106 106),Z1217,Z1217⟩,⟨(R u99 Z2226 99),(R Z5575 u93 93),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3030 57),Z6244,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z577,Z4651,Z7518,Z577⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5270 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2402,Z5674,Z2402,Z2402⟩,⟨Z3384,Z6514,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R Z4824 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1805 99),(R Z5375 u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2607 u116 116),(R Z5795 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3591,(R Z6784 u31 31),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,(R Z6851 u31 31),(R u65 Z21 65)⟩,⟨Z884,(R Z4860 u106 106),Z884,Z884⟩,⟨(R u99 Z1851 99),Z5398,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u52 Z2671 52),(R Z5827 u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4059 u78 78),Z7052,(R u102 Z292 102)⟩,⟨Z1108,(R Z4958 u78 78),Z1108,Z1108⟩,⟨(R u102 Z2068 102),Z5500,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2878,Z6038,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4347,Z7287,Z459⟩,⟨(R u121 Z1271 121),(R Z5038 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2257,(R Z5610 u106 106),Z2257,Z2257⟩,⟨(R u126 Z3199 126),Z6348,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z621,(R Z4744 u78 78),(R Z7654 u31 31),Z621⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5307,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2453 u79 79) u127 127),Z5702,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3443,Z6610,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z6886,(R u1 Z41 1)⟩,⟨Z909,Z4880,Z909,Z909⟩,⟨(R u102 Z1905 102),(R Z5419 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5848,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4100 u78 78),(R Z7098 u31 31),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z4976 u78 78) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R (R Z5520 u93 93) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),Z6110,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z517,(R Z4431 u106 106),Z7383,Z517⟩,⟨Z1339,(R (R Z5056 u78 78) u127 127),Z1339,Z1339⟩,⟨(R Z2289 u106 106),Z5632,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3305 126),(R Z6414 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4781,Z7723,(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5328 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,(R Z5763 u106 106),Z2498,Z2498⟩,⟨Z3505,Z6713,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,Z6913,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4900 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1986 7),(R Z5444 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5866,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4205,Z7159,(R u71 Z362 71)⟩,⟨Z1182,(R Z4995 u78 78),Z1182,Z1182⟩,⟨Z2190,(R Z5559 u93 93),Z2190,Z2190⟩,⟨(R u121 Z2962 121),Z6188,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,(R Z4579 u106 106),(R Z7456 u31 31),Z553⟩,⟨Z1393,(R Z5229 u93 93),Z1393,Z1393⟩,⟨(R Z2342 u110 110),(R Z5651 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3341,Z6472,Z3341,Z3341⟩⟩,⟨⟨Z779,Z4806,Z7808,Z779⟩,⟨Z1741,(R Z5351 u127 127),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z5779 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,Z6750,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3881,Z6986,(R Z189 u67 67)⟩,⟨Z1072,(R Z4940 u78 78),Z1072,Z1072⟩,⟨Z2030,(R (R Z5472 u106 106) u127 127),Z2030,Z2030⟩,⟨Z2847,Z5984,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z402 1),Z4284,Z7223,(R u1 Z402 1)⟩,⟨Z1222,(R Z5021 u78 78),Z1222,Z1222⟩,⟨Z2238,(R (R Z5580 u93 93) u127 127),Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z6262,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z583,Z4681,Z7540,Z583⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5276 u106 106) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2409,Z5682,Z2409,Z2409⟩,⟨Z3390,Z6524,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z827 1),Z4831,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5379 u106 106),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2612 u116 116),(R Z5801 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3613,Z6789,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z6802,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4836,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5384,Z1831,Z1831⟩,⟨(R u99 Z2651 99),(R Z5810 u127 127),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,Z7010,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z4946 u78 78),Z1077,Z1077⟩,⟨(R Z2052 u38 38),Z5481,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2855,Z5998,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),Z4303,Z7242,(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R Z5027 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2246,(R Z5588 u106 106),Z2246,Z2246⟩,⟨(R u121 Z3059 121),Z6300,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u92 Z589 92),Z4724,Z7574,(R u92 Z589 92)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5288,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2420,Z5690,Z2420,Z2420⟩,⟨Z3420,(R Z6578 u31 31),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z6859,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z4865 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1862,Z5405,Z1862,Z1862⟩,⟨(R u52 Z2680 52),(R Z5834 u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4071 u78 78),Z7070,(R u7 Z305 7)⟩,⟨Z1118,(R Z4963 u78 78),Z1118,Z1118⟩,⟨Z2074,Z5506,Z2074,Z2074⟩,⟨Z2914,Z6054,Z2914,Z2914⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4383 u93 93) u106 106),Z7314,(R (R Z489 u78 78) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5043 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2262,(R Z5615 u106 106),Z2262,Z2262⟩,⟨(R u126 Z3206 126),Z6360,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,(R Z4749 u78 78),Z7674,Z653⟩,⟨Z1634,Z5314,Z1634,Z1634⟩,⟨Z2461,(R Z5707 u127 127),Z2461,Z2461⟩,⟨Z3469,Z6656,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R Z6892 u31 31),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z4887,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1956 102),(R Z5425 u93 93),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2764,Z5854,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z335 7),(R Z4109 u78 78),(R Z7119 u31 31),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z4982 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z5530 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),(R Z6134 u31 31),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,(R Z4553 u106 106),Z7407,Z535⟩,⟨(R (R Z1363 u28 28) u31 31),Z5202,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2295,Z5638,Z2295,Z2295⟩,⟨Z3319,Z6430,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4787,(R Z7775 u31 31),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z5337 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u110 110),(R Z5768 u106 106),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3522,Z6727,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3841,Z6935,Z159⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4922 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1998 u35 35),Z5450,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2825,(R Z5872 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),Z4231,Z7184,(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z5000 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R Z5566 u93 93),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6212,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z564,(R (R Z4588 u106 106) u127 127),Z7464,Z564⟩,⟨(R u92 Z1426 92),Z5245,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5666 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3357,Z6490,Z3357,Z3357⟩⟩,⟨⟨Z803,(R Z4812 u127 127),Z7837,Z803⟩,⟨(R u102 Z1757 102),Z5357,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2551 121),(R Z5784 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3569,Z6760,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z6823,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4842,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1836,Z5390,Z1836,Z1836⟩,⟨Z2657,Z5818,Z2657,Z2657⟩⟩,⟨⟨Z247,Z3988,Z7031,Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4950 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2056 u38 38),Z5492,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2864,Z6010,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),(R Z7261 u31 31),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5031 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z5592,Z2250,Z2250⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6316 u31 31),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z594,(R Z4736 u78 78),Z7606,Z594⟩,⟨(R u126 Z1544 126),Z5300,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2429,Z5694,Z2429,Z2429⟩,⟨Z3427,(R Z6586 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3722,Z6871,(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z901 84),Z4869,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1893 u38 38),Z5410,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z5838,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4087 u78 78),Z7076,(R u7 Z314 7)⟩,⟨Z1124,(R (R Z4967 u78 78) u93 93),Z1124,Z1124⟩,⟨Z2083,(R (R Z5511 u93 93) u106 106),Z2083,Z2083⟩,⟨Z2928,(R Z6068 u31 31),Z2928,Z2928⟩⟩,⟨⟨Z493,(R Z4395 u93 93),Z7347,Z493⟩,⟨(R u92 Z1315 92),(R Z5048 u78 78),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2275,Z5623,Z2275,Z2275⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6382,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z4771,(R Z7699 u31 31),(R u46 Z659 46)⟩,⟨Z1640,Z5319,Z1640,Z1640⟩,⟨(R u46 Z2469 46),(R Z5756 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3488,Z6674,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3803,Z6897,(R u65 Z66 65)⟩,⟨Z943,Z4892,Z943,Z943⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5433 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2770,Z5858,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z339 7),(R Z4115 u78 78),(R Z7139 u31 31),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z4986 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2143 46),(R (R Z5545 u93 93) u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2955 121),Z6166,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z4567 u106 106),Z7428,(R (R Z544 u67 67) u79 79)⟩,⟨(R u92 Z1370 92),(R Z5207 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u46 Z2300 46),(R Z5642 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3323,Z6446,Z3323,Z3323⟩⟩,⟨⟨Z770,Z4793,(R Z7786 u31 31),Z770⟩,⟨(R u65 Z1703 65),(R Z5342 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),(R Z5772 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6736,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,Z6953,(R Z165 u20 20)⟩,⟨Z1038,(R Z4930 u78 78),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z5465 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2831,Z5964,Z2831,Z2831⟩⟩,⟨⟨Z386,(R Z4259 u93 93),Z7198,Z386⟩,⟨(R u84 Z1209 84),(R (R Z5014 u78 78) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2222,(R (R Z5571 u93 93) u127 127),Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z6232,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z573,Z4644,Z7495,Z573⟩,⟨(R u92 Z1430 92),(R Z5257 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5670 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3375,Z6504,Z3375,Z3375⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4819 u93 93),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R u99 Z1796 99),(R Z5362 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u52 Z2576 52),(R (R Z5788 u106 106) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3575,Z6779,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3683,Z6835,(R u1 Z17 1)⟩,⟨Z873,Z4847,Z873,Z873⟩,⟨(R u99 Z1846 99),Z5395,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u52 Z2667 52),(R Z5822 u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4055 u78 78),Z7047,(R Z271 u38 38)⟩,⟨Z1104,(R Z4954 u78 78),Z1104,Z1104⟩,⟨Z2062,Z5496,Z2062,Z2062⟩,⟨(R Z2875 u127 127),Z6028,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z452,Z4341,Z7278,Z452⟩,⟨(R u57 Z1251 57),(R (R Z5035 u78 78) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2254,(R Z5597 u127 127),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6332,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4741 u78 78) u106 106),Z7622,Z609⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5304,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5699,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3434,(R Z6600 u31 31),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,Z6878,(R u1 Z38 1)⟩,⟨(R u84 Z905 84),Z4874,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1900 102),Z5415,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2738,(R Z5842 u127 127),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),(R Z4095 u78 78),(R Z7086 u31 31),(R u71 Z318 71)⟩,⟨Z1128,(R (R Z4972 u78 78) u93 93),Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R Z5515 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z6084,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z512,(R Z4411 u93 93),(R Z7366 u31 31),Z512⟩,⟨(R u92 Z1326 92),(R Z5052 u78 78),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2285,Z5627,Z2285,Z2285⟩,⟨(R u126 Z3302 126),Z6404,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z667 46),Z4776,Z7719,(R u46 Z667 46)⟩,⟨(R u92 Z1651 92),Z5324,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2487,(R (R Z5760 u106 106) u127 127),Z2487,Z2487⟩,⟨Z3500,Z6698,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,Z6905,(R u65 Z70 65)⟩,⟨(R Z969 u67 67),(R Z4897 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5440,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5862 u127 127),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4191,Z7146,(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R Z4992 u78 78) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2154 46),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2959 121),Z6178,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z548,(R Z4575 u106 106),Z7440,Z548⟩,⟨(R u92 Z1377 92),Z5219,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2332,Z5647,Z2332,Z2332⟩,⟨Z3331,(R Z6460 u31 31),Z3331,Z3331⟩⟩,⟨⟨Z776,(R Z4798 u127 127),(R Z7791 u31 31),Z776⟩,⟨(R Z1735 u38 38),Z5347,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2535 121),(R Z5776 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z6743,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,Z6976,(R u84 Z184 84)⟩,⟨Z1049,(R Z4935 u78 78),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5469 u106 106),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2840,Z5978,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z396 1),(R Z4276 u106 106),Z7209,(R u1 Z396 1)⟩,⟨(R u84 Z1219 84),(R (R Z5018 u78 78) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2230 99),(R (R Z5576 u93 93) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z3031 57),Z6248,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u92 Z578 92),Z4663,(R Z7533 u31 31),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5272 u106 106),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2403,Z5676,Z2403,Z2403⟩,⟨Z3385,Z6516,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z817 1),Z4826,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1808 99),(R Z5376 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2608 u116 116),Z5796,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3593,Z6785,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z6852 u31 31),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R Z4861 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1853 99),Z5400,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u52 Z2672 52),Z5828,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4060 u78 78),(R Z7059 u31 31),(R Z294 u78 78)⟩,⟨Z1110,(R Z4959 u78 78),Z1110,Z1110⟩,⟨(R u102 Z2069 102),Z5501,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u52 Z2884 52),Z6042,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z461,Z4359,Z7289,Z461⟩,⟨(R u121 Z1276 121),(R Z5039 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,(R Z5611 u106 106),Z2258,Z2258⟩,⟨(R u126 Z3200 126),Z6352,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4745 u78 78),(R Z7656 u31 31),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1606,Z5310,Z1606,Z1606⟩,⟨Z2454,Z5703,Z2454,Z2454⟩,⟨Z3445,Z6614,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z6887,(R u1 Z42 1)⟩,⟨Z915,(R Z4882 u127 127),Z915,Z915⟩,⟨Z1914,(R (R Z5421 u93 93) u106 106),Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),Z5850,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4103 u78 78),Z7101,(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R (R Z5522 u93 93) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),Z6114,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z518,Z4440,Z7384,Z518⟩,⟨Z1341,Z5193,Z1341,Z1341⟩,⟨(R Z2290 u106 106),Z5633,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u126 Z3306 126),(R Z6416 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4782,Z7727,(R u7 Z710 7)⟩,⟨(R u1 Z1677 1),(R (R Z5330 u93 93) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2499,(R Z5764 u106 106),Z2499,Z2499⟩,⟨Z3506,Z6717,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R Z6923 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z4901,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),Z5445,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),(R Z5867 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4215 u106 106),Z7162,(R u71 Z363 71)⟩,⟨Z1184,(R Z4996 u78 78),Z1184,Z1184⟩,⟨Z2193,(R Z5561 u93 93),Z2193,Z2193⟩,⟨(R u121 Z2963 121),Z6190,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z555,(R Z4580 u106 106),(R Z7457 u31 31),Z555⟩,⟨(R u92 Z1421 92),Z5235,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2344 u110 110),(R Z5652 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3351,Z6474,Z3351,Z3351⟩⟩,⟨⟨Z780,Z4807,Z7809,Z780⟩,⟨(R u102 Z1744 102),(R Z5353 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2544 121),(R Z5780 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,Z6752,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,Z6988,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u93 93),(R (R Z4942 u78 78) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2035,Z5475,Z2035,Z2035⟩,⟨Z2848,Z5986,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z405 1),Z4289,Z7227,(R u1 Z405 1)⟩,⟨Z1223,(R Z5022 u78 78),Z1223,Z1223⟩,⟨Z2242,(R Z5581 u93 93),Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z6272,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u92 Z584 92),Z4683,Z7552,(R u92 Z584 92)⟩,⟨(R u92 Z1443 92),Z5280,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2411,(R Z5686 u127 127),Z2411,Z2411⟩,⟨Z3412,Z6530,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z830 1),Z4832,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5380 u106 106),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2613,Z5804,Z2613,Z2613⟩,⟨Z3614,Z6794,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z6812,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4837 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1832 52),Z5385,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2652,Z5814,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3973 u78 78),Z7022,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z4947 u78 78),Z1079,Z1079⟩,⟨(R Z2053 u38 38),Z5486,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2857,Z6000,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z424 65),Z4308,Z7244,(R u65 Z424 65)⟩,⟨Z1228,(R (R Z5028 u78 78) u127 127),Z1228,Z1228⟩,⟨Z2247,Z5589,Z2247,Z2247⟩,⟨(R u121 Z3060 121),Z6304,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z590,(R Z4732 u127 127),Z7582,Z590⟩,⟨(R (R Z1472 u30 30) u61 61),Z5290,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,Z5691,Z2423,Z2423⟩,⟨Z3422,(R Z6580 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z6860,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z4866 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1870 u116 116),Z5406,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2683 52),Z5835,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4076 u78 78),Z7071,(R u7 Z306 7)⟩,⟨Z1119,(R Z4964 u78 78),Z1119,Z1119⟩,⟨Z2075,(R Z5507 u127 127),Z2075,Z2075⟩,⟨(R Z2925 u116 116),Z6056,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4384 u93 93) u106 106),Z7326,(R Z490 u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5044 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2268,(R (R Z5616 u106 106) u127 127),Z2268,Z2268⟩,⟨(R u126 Z3208 126),(R Z6368 u31 31),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z654,(R (R Z4750 u78 78) u127 127),Z7675,Z654⟩,⟨Z1635,Z5315,Z1635,Z1635⟩,⟨Z2463,(R Z5753 u106 106),Z2463,Z2463⟩,⟨Z3470,Z6658,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,Z6893,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4888 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1957 102),(R Z5428 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2766,Z5855,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z336 7),(R Z4111 u78 78),Z7122,(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z4983 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u106 106),(R (R Z5542 u93 93) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2952 121),Z6138,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z4559 u106 106),Z7417,(R (R Z540 u67 67) u79 79)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5203,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2296 46),Z5639,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3320,Z6434,Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4789 u106 106),(R Z7782 u31 31),Z758⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5338 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2504 u110 110),(R Z5769 u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3524,Z6731,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z6937 u31 31),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4925 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2007 71),Z5452,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z5954,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),Z4241,Z7191,(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),(R (R Z5001 u78 78) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u35 35),(R Z5567 u93 93),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3018,Z6214,Z3018,Z3018⟩⟩,⟨⟨(R Z569 u28 28),Z4599,Z7474,(R Z569 u28 28)⟩,⟨(R u92 Z1427 92),(R Z5248 u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5667 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3359,Z6492,Z3359,Z3359⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4813 u93 93),Z7839,(R (R Z805 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),Z5358,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2556,(R (R Z5785 u106 106) u127 127),Z2556,Z2556⟩,⟨Z3570,Z6771,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,Z6825,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4843,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1837 52),Z5391,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u99 Z2658 99),Z5819,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z268,(R Z4011 u106 106),Z7038,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4951 u78 78) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),(R Z5493 u127 127),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2872 u127 127),Z6014,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4331 u106 106),(R Z7264 u31 31),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5032 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2251,Z5593,Z2251,Z2251⟩,⟨(R u92 Z3107 92),Z6318,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z599,(R (R Z4737 u78 78) u93 93),Z7618,Z599⟩,⟨(R (R Z1547 u78 78) u93 93),Z5301,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2432,Z5695,Z2432,Z2432⟩,⟨Z3428,(R Z6588 u31 31),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z6873,Z35⟩,⟨(R u84 Z902 84),Z4870,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1894 u38 38),(R Z5411 u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z5839,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4089 u78 78),Z7077,(R u7 Z315 7)⟩,⟨Z1125,(R (R (R Z4969 u78 78) u93 93) u106 106),Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z5512 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2929 u116 116),Z6070,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z496,(R Z4397 u93 93),Z7349,Z496⟩,⟨(R u92 Z1316 92),(R Z5049 u78 78),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2276,(R Z5624 u127 127),Z2276,Z2276⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6386,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z4772,(R Z7701 u31 31),(R u46 Z661 46)⟩,⟨Z1642,Z5320,Z1642,Z1642⟩,⟨Z2472,(R Z5757 u106 106),Z2472,Z2472⟩,⟨Z3489,Z6686,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,Z6898,(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R Z4893 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5435,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2771,(R Z5859 u127 127),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z340 7),(R Z4116 u78 78),(R Z7140 u31 31),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z4988 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2147 46),(R (R Z5546 u93 93) u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2956 121),Z6168,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4568 u106 106),Z7430,(R (R Z545 u67 67) u79 79)⟩,⟨(R u92 Z1372 92),Z5210,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u46 Z2304 46),Z5644,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3324,Z6448,Z3324,Z3324⟩⟩,⟨⟨Z771,Z4794,(R Z7787 u31 31),Z771⟩,⟨(R u65 Z1704 65),Z5344,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R (R Z5773 u106 106) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z6737,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,Z6955,(R Z166 u20 20)⟩,⟨Z1044,(R Z4931 u78 78),Z1044,Z1044⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5466 u106 106),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2834,Z5970,Z2834,Z2834⟩⟩,⟨⟨Z387,(R Z4260 u93 93),Z7201,Z387⟩,⟨(R u84 Z1213 84),(R (R Z5015 u78 78) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2223 99),(R Z5573 u93 93),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3022 57),Z6234,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z574,(R Z4648 u127 127),Z7506,Z574⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5268 u106 106),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 (R Z2370 u38 38) 46),(R (R Z5671 u106 106) u127 127),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨Z3378,Z6510,Z3378,Z3378⟩⟩,⟨⟨(R Z809 u79 79),(R Z4820 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u99 Z1797 99),(R Z5373 u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5790,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,Z6781,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z6848 u31 31),(R u1 Z18 1)⟩,⟨Z881,(R Z4848 u127 127),Z881,Z881⟩,⟨(R u99 Z1848 99),(R Z5396 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u52 Z2668 52),Z5825,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4056 u78 78),Z7048,(R u102 Z286 102)⟩,⟨Z1105,(R (R Z4956 u78 78) u106 106),Z1105,Z1105⟩,⟨Z2064,Z5497,Z2064,Z2064⟩,⟨(R Z2876 u127 127),Z6030,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z453,Z4343,Z7279,Z453⟩,⟨(R u57 Z1253 57),(R Z5036 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2255,(R Z5608 u106 106),Z2255,Z2255⟩,⟨(R u126 Z3195 126),Z6334,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,(R Z4742 u78 78),(R Z7634 u31 31),Z615⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5305,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5700,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3439,Z6606,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,Z6884,(R u1 Z39 1)⟩,⟨(R u84 Z906 84),Z4876,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1902 102),(R Z5416 u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5844,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4096 u78 78),Z7089,(R u71 Z321 71)⟩,⟨Z1129,(R (R Z4973 u78 78) u93 93),Z1129,Z1129⟩,⟨(R u57 Z2097 57),(R Z5518 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2941 57),Z6100,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,(R Z4416 u93 93),(R Z7369 u31 31),Z514⟩,⟨(R u92 Z1328 92),(R Z5054 u78 78),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2286,Z5630,Z2286,Z2286⟩,⟨(R u126 Z3303 126),Z6406,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z670 46),Z4777,Z7720,(R u46 Z670 46)⟩,⟨Z1656,Z5325,Z1656,Z1656⟩,⟨Z2489,(R Z5761 u106 106),Z2489,Z2489⟩,⟨Z3501,Z6700,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z6906,(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4898,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1977,Z5441,Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z5863,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4195,Z7148,(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z4993 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u58 58),(R Z5553 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2960 121),Z6182,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z550,(R Z4576 u106 106),(R Z7453 u31 31),Z550⟩,⟨Z1384,Z5220,Z1384,Z1384⟩,⟨Z2334,Z5648,Z2334,Z2334⟩,⟨Z3333,Z6462,Z3333,Z3333⟩⟩,⟨⟨Z777,(R Z4803 u106 106),(R Z7795 u31 31),Z777⟩,⟨(R Z1738 u38 38),Z5349,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 Z2538 121),(R Z5777 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3548,Z6744,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3875,Z6978,(R u84 Z186 84)⟩,⟨Z1053,(R Z4937 u78 78),Z1053,Z1053⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5470 u106 106),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2842,Z5980,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z398 1),Z4279,Z7211,(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R (R Z5019 u78 78) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2232 99),(R Z5578 u93 93),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z3032 57),Z6252,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u92 Z580 92),Z4665,(R Z7535 u31 31),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5274 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2404,Z5678,Z2404,Z2404⟩,⟨Z3386,Z6518,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),(R Z4828 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5377 u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2610 u116 116),Z5799,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3594,Z6787,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R Z6855 u31 31),(R u65 Z23 65)⟩,⟨(R Z886 u20 20),(R Z4862 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1855,Z5401,Z1855,Z1855⟩,⟨(R u52 Z2674 52),Z5829,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4063 u78 78),Z7062,(R u7 Z302 7)⟩,⟨Z1113,(R Z4960 u78 78),Z1113,Z1113⟩,⟨(R u102 Z2070 102),(R Z5502 u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u52 Z2885 52),Z6044,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z462,(R Z4371 u93 93),(R Z7298 u31 31),Z462⟩,⟨(R u121 Z1277 121),(R Z5040 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,(R Z5612 u106 106),Z2259,Z2259⟩,⟨(R u126 Z3201 126),Z6354,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4746 u78 78),(R Z7659 u31 31),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5311 u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u46 Z2455 46),(R Z5704 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3446,Z6626,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z6888,(R u1 Z43 1)⟩,⟨Z917,Z4883,Z917,Z917⟩,⟨Z1923,(R Z5422 u93 93),Z1923,Z1923⟩,⟨(R Z2745 u61 61),(R Z5851 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4104 u78 78),(R Z7109 u31 31),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),(R Z5525 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6118,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z519,Z4443,Z7394,Z519⟩,⟨Z1355,Z5196,Z1355,Z1355⟩,⟨(R Z2291 u106 106),Z5635,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3315 u127 127),Z6418,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4783 u127 127),Z7729,(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5333 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2500,(R Z5765 u106 106),Z2500,Z2500⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,Z6926,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4902 u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1992 7),Z5446,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5868 u127 127),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4216 u106 106),Z7167,(R u71 Z364 71)⟩,⟨Z1196,(R Z4997 u78 78),Z1196,Z1196⟩,⟨Z2196,(R Z5563 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2964 121),Z6192,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z557,(R Z4583 u106 106),(R Z7458 u31 31),Z557⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5237 u106 106),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2345 u110 110),(R Z5663 u106 106),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3352,Z6476,Z3352,Z3352⟩⟩,⟨⟨Z782,Z4808,Z7812,Z782⟩,⟨(R u102 Z1750 102),Z5354,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2547 121),(R Z5781 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,Z6753,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R Z7003 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u93 93),(R Z4943 u78 78),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2036,Z5478,Z2036,Z2036⟩,⟨Z2850,Z5988,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z415 65),Z4291,(R Z7229 u31 31),(R u65 Z415 65)⟩,⟨Z1224,(R Z5023 u78 78),Z1224,Z1224⟩,⟨Z2243,(R Z5584 u93 93),Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z6292,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4691 u127 127),Z7553,(R u92 Z586 92)⟩,⟨Z1464,Z5283,Z1464,Z1464⟩,⟨Z2413,Z5687,Z2413,Z2413⟩,⟨Z3413,Z6532,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),Z4833,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5381 u106 106) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u52 Z2617 52),Z5805,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3615,Z6795,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37090 ok37090)
