import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s36402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874315) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 123157516910646) (lf 11611185315) (lf 11611185315)) (node (lf 117661167575234) (lf 1130485979774369812) (lf 117661167575234) (lf 117661167575234)) (node (lf 1153054011731837104) (lf 8781370837496880168982) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1155085) (lf 8855337958876459368472) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 119861129461846) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 1130534359360454692) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 8781541979780278698016) (lf 3187075) (lf 3187075))) (node (node (lf 6641530511650192507012) (lf 8412580074508629049372) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 1116998268758081600) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331868874) (lf 7305577260705321746440) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3326247)) (node (node (lf 88521223397525) (lf 8265105209906579554348) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 9150666044325327929434) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 8191020978444014092300) (lf 127008828350631) (lf 127008828350631)) (lf 3408225))) (node (node (node (lf 1597573) (lf 1026943867054456839) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 900819989488533558) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 1130491477466808342) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859795) (lf 936849887629803542) (lf 1859795) (lf 1859795))) (node (node (lf 647175) (lf 1008889886529028120) (lf 647175) (lf 647175)) (node (lf 4228243495) (lf 15033253984) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 1130514568553513002) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 8412679153700431380508) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 8486529204579442917448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 7231844327605877866504) (lf 69825364418639) (lf 69825364418639)) (lf 3424565)) (node (node (lf 1319063) (lf 9150404814656219037748) (lf 1319063) (lf 1319063)) (node (lf 5033746499) (lf 8855473108646722584676) (lf 5033746499) (lf 5033746499)) (node (lf 8121016393) (lf 7305631306099873546252) (lf 8121016393) (lf 8121016393)) (lf 3342703))) (node (node (node (lf 9463472261) (lf 8264916047727113371672) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 8486511180285328752694) (lf 12416589961) (lf 12416589961)) (node (lf 12175328519692063694858) (lf 1130496975293464602) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16712130775) (lf 7010528444612839030810) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 7895981168451274506268) (lf 5570207763) (lf 5570207763)) (node (lf 16174817457) (lf 136355548954736) (lf 16174817457) (lf 16174817457)) (node (lf 14430134423) (lf 138003608961118) (lf 14430134423) (lf 14430134423)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223))) (node (node (lf 101715094462601) (lf 8486529180390187106332) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622837) (lf 8412697199984778100822) (lf 16711622837) (lf 16711622837)) (node (lf 17248821457) (lf 891813890416492552) (lf 17248821457) (lf 17248821457)) (lf 3473729)) (node (node (lf 53330676293657) (lf 8486403092794760036404) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 1130484879457419272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 8191264172823892541452) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 13745036271621) (lf 10201415704) (lf 13745036271621) (lf 13745036271621)) (node (lf 11544125602) (lf 123158187999296) (lf 11544125602) (lf 11544125602)) (node (lf 129756332376204) (lf 1130511269347491872) (lf 129756332376204) (lf 129756332376204)) (node (lf 2105581) (lf 8781397864592202580000) (lf 2105581) (lf 2105581))) (node (node (lf 10182728842672787832836) (lf 819740902544556060) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996995749) (lf 8412697187890150195264) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843401) (lf 1130534361642156102) (lf 1843401) (lf 1843401)) (node (lf 3391773) (lf 7305793463174249873470) (lf 3391773) (lf 3391773))) (node (node (lf 1270064574820999178) (lf 105564659515436) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 1432179870104207406) (lf 1080981566769725526) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1876069) (lf 7674755336560062316552) (lf 1876069) (lf 1876069)) (lf 3260747)) (node (node (lf 2886000675) (lf 8412724202890844700724) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1130484879725854732) (lf 15369543813) (lf 15369543813)) (node (lf 16108085478) (lf 6494019607249497178132) (lf 16108085478) (lf 16108085478)) (lf 11543085063)))) (node (node (node (node (lf 548869) (lf 16643981319) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 131953610063926) (lf 12148121765) (lf 12148121765)) (node (lf 126458200121538) (lf 1130494775867523092) (lf 126458200121538) (lf 126458200121538)) (node (lf 1153054011597390000) (lf 7231862349700968775702) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 95118293049477) (lf 8265105198911463276568) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 131955757547606) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461298454544) (lf 1130507971215212582) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))) (node (node (lf 10256632912558071889926) (lf 9150449837458353291292) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957927) (lf 8043744296414825070664) (lf 101717107957927) (lf 101717107957927)) (node (lf 794715) (lf 7305586267904576503816) (lf 794715) (lf 794715)) (lf 3309867)) (node (node (lf 103914386186389) (lf 8265123224305089069100) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 1026943867457142880) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 6493929530858903093260) (lf 135805189808295) (lf 135805189808295)) (lf 3375461))) (node (node (node (lf 106663500726404) (lf 123153758814219) (lf 106663500726404) (lf 106663500726404)) (node (lf 15503646887) (lf 8486466144289054965814) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 1130500273559961622) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023543) (lf 8781505945485701529622) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 8486529178191163850776) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622125) (lf 126459138850916) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 138001058758704) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7305703380186586021930) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 8265123215508996046876) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 1026930674659786824) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 8191075019440519381000) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 1564827) (lf 123157382692916) (lf 1564827) (lf 1564827)) (node (lf 13624713411) (lf 1117018059967381604) (lf 13624713411) (lf 13624713411)) (node (lf 8121098313) (lf 7305676342096147333132) (lf 8121098313) (lf 8121098313)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 8486313005409049673752) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 8855464076158700388406) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027415749) (lf 1130511268944838682) (lf 14027415749) (lf 14027415749)) (node (lf 16577650871) (lf 7010555466210603302938) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 7896017197248293535772) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 8043681241621995257920) (lf 3557187619) (lf 3557187619)) (node (lf 14430036119) (lf 1130514569895690302) (lf 14430036119) (lf 14430036119)) (node (lf 3162391) (lf 1071961177267748926) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 1026906485403975708) (lf 10805780629) (lf 10805780629)) (node (lf 9150449853405433594008) (lf 9150566962934502342742) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1153045214564843680) (lf 7231979435594699227144) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195205)) (node (node (lf 10805813401) (lf 8043744285419708792884) (lf 10805813401) (lf 10805813401)) (node (lf 125907571876035) (lf 1130493675550572552) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929839) (lf 828747003763834900) (lf 62129856929839) (lf 62129856929839)) (lf 3506559))) (node (node (node (lf 79791760533807327459983364) (lf 7379562404179991855128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 131954281152576) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1130525562998865952) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 855785095008075808) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537312403) (lf 119857237147676) (lf 10537312403) (lf 10537312403)) (node (lf 101716973625493) (lf 981890280339488832) (lf 101716973625493) (lf 101716973625493)) (node (lf 1646745) (lf 1130525566220091472) (lf 1646745) (lf 1646745)) (node (lf 3211553) (lf 8191246185913173721150) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 125355869110316) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 8855446081551400173658) (lf 12953575607) (lf 12953575607)) (node (lf 129757741859012) (lf 5682263784414951669772) (lf 129757741859012) (lf 129757741859012)) (lf 3260753)) (node (node (lf 15235063971) (lf 1008905281033994292) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 1130493675819008012) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 891813891221798932) (lf 1974385) (lf 1974385)) (lf 12080021515)))) (node (node (node (node (lf 286731) (lf 1080969471201902599) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 7896071254737473241142) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 1130507970007253012) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 828755799991205910) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 94568470126724) (lf 8265123213309972791320) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 125358956118106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353737) (lf 1130517866820010022) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 8265042150715703230492) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 8265123239698251857992) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 7231817306008113594376) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 103914654638221) (lf 9150593961442522431532) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595545776) (lf 8855473106447699329120) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108012517094375590) (lf 828747003226963980) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 8043483061248158040088) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 8265123229802647207990) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 1130512368188047382) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 8855473066865280729112) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 15301853284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1613973) (lf 1130514568956166192) (lf 1613973) (lf 1613973)) (node (lf 3260685) (lf 7453340383171314171946) (lf 3260685) (lf 3260685))) (node (node (lf 1261021641035644936) (lf 9150566931048665137180) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 136902151184567) (lf 1035937873914544200) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338129) (lf 7231862342004387381256) (lf 6510338129) (lf 6510338129)) (lf 3211583)) (node (node (lf 1827007) (lf 12080627764) (lf 1827007) (lf 1827007)) (node (lf 14161600707) (lf 1117019159479009382) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545428901930) (lf 7010555458514021908492) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249))) (node (node (node (lf 13221666949) (lf 8486322012608304431128) (lf 13221666949) (lf 13221666949)) (node (lf 58827026571307) (lf 9150620988537844842550) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624713357) (lf 1130525562596212762) (lf 13624713357) (lf 13624713357)) (node (lf 17249018103) (lf 7453340374375221149722) (lf 17249018103) (lf 17249018103))) (node (node (lf 12013756563) (lf 9150395794262824747036) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 9150485886046581620800) (lf 12148170899) (lf 12148170899)) (node (lf 1843415) (lf 1130512371275055172) (lf 1843415) (lf 1843415)) (node (lf 3293463) (lf 1071964475802632260) (lf 3293463) (lf 3293463))) (node (node (lf 10805780617) (lf 9150666010240467468316) (lf 10805780617) (lf 10805780617)) (node (lf 12685058221) (lf 8855446079352376918102) (lf 12685058221) (lf 12685058221)) (node (lf 7181459523) (lf 8781505937789120135176) (lf 7181459523) (lf 7181459523)) (lf 3211591)) (node (node (lf 15100813465) (lf 9150548929844295155764) (lf 15100813465) (lf 15100813465)) (node (lf 1646789) (lf 138001058430984) (lf 1646789) (lf 1646789)) (node (lf 69826572574799) (lf 828750302298767380) (lf 69826572574799) (lf 69826572574799)) (lf 1008889885857349643))) (node (node (node (lf 10268778629) (lf 864774698452910104) (lf 10268778629) (lf 10268778629)) (node (lf 1351104630041640972) (lf 119860189937736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 1130500274499485732) (lf 6375989323) (lf 6375989323)) (node (lf 17249018097) (lf 999900283084193824) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537345173) (lf 10469851164) (lf 10537345173) (lf 10537345173)) (node (lf 828761849185206420) (lf 8855446067257749012544) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 7674755369545411149892) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236565) (lf 11543756844) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 8855464095949909688410) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757741613220) (lf 6272559594774731063308) (lf 129757741613220) (lf 129757741613220)) (lf 3424599)) (node (node (lf 12013887651) (lf 8855473082258443518004) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 138001058463756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7583965233) (lf 7453340371076686266388) (lf 7583965233) (lf 7583965233)) (lf 100064014286859)))) (node (node (node (node (lf 548899) (lf 1008923970718318603) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8265042165009354391606) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 1130517865612050452) (lf 5436416069) (lf 5436416069)) (node (lf 2023603) (lf 8781442895090918227990) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 9150566928849641881624) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 138001058709546) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 9150485866255372320796) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 8486511190180933402696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 6272613635771236352008) (lf 69825498701911) (lf 69825498701911)) (lf 3260721)) (node (node (lf 846764701413228684) (lf 1116987274044571692) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602263833815416992) (lf 123153758896224) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121016421) (lf 7453178237092054122508) (lf 8121016421) (lf 8121016421)) (lf 3457387))) (node (node (node (lf 4630618117) (lf 8855139800492854706200) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 8855419040162426601526) (lf 12416508041) (lf 12416508041)) (node (lf 58829979639883) (lf 1130534358420930582) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798679) (lf 7453205266386399789082) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 83571340296216) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333661712) (lf 15436071014) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12618104422856248672326) (lf 138001461477438) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 7453340386469849055280) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 1008892085552283676) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9150666034429723279432) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457250336) (lf 6494019600652427411464) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3350935)) (node (node (lf 53328528777241) (lf 8486367063997741006900) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 1117024657037197418) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177901) (lf 7453340366678639755276) (lf 16175177901) (lf 16175177901)) (lf 3539321))) (node (node (node (lf 188423) (lf 119856968712216) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 1116992771602710582) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906513037) (lf 1130496975696117792) (lf 15906513037) (lf 15906513037)) (node (lf 2056411) (lf 6272640670563140157472) (lf 2056411) (lf 2056411))) (node (node (lf 29138736029715) (lf 8043600157037493141532) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 8412679173491640680512) (lf 1482805) (lf 1482805)) (node (lf 15101255881) (lf 1130534361507938372) (lf 15101255881) (lf 15101255881)) (node (lf 3195163) (lf 936859785516154954) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1026938371241181270) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 8191237149027105013768) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 1008911880453062808) (lf 8486484157588052852788) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13490495621) (lf 1130514566271811592) (lf 13490495621) (lf 13490495621)) (node (lf 110620845065368920025317422) (lf 7674566191972782178324) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026906483658555403))) (node (node (node (lf 106507) (lf 8043681219631762702360) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 13422641224) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1130512369127571492) (lf 7449862223) (lf 7449862223)) (node (lf 17248952513) (lf 8191210140623480274976) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516339626117) (lf 7379562406379015110684) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680279) (lf 1026926276613275712) (lf 34638307680279) (lf 34638307680279)) (node (lf 6107521051) (lf 6493884492663606050824) (lf 6107521051) (lf 6107521051)) (lf 3211559)) (node (node (lf 18143888187405) (lf 8486403088396713525292) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 8855473103149164445786) (lf 175926222913568) (lf 175926222913568)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (lf 3244383)) (node (node (lf 55528894275619) (lf 105565330604086) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 1130514566540247052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507191877809) (lf 6493974572352735019030) (lf 132507191877809) (lf 132507191877809)) (lf 14630469643))))) (node (node (node (node (node (lf 90117) (lf 868359) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 125356540198966) (lf 12148056227) (lf 12148056227)) (node (lf 126457260597442) (lf 1130488178797658132) (lf 126457260597442) (lf 126457260597442)) (node (lf 1085498367919390896) (lf 6272631657866327261206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 80999653353768227677749252) (lf 9150485864056349065240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 123159664394326) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 1130496976098770982) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195139) (lf 8781650066171335786528) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 8486367050803601473564) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 105561572851776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126021967331868826) (lf 7674512142180183867400) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162411)) (node (node (lf 88521223397517) (lf 8412679162496524402732) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744825) (lf 1080983765792981082) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726941383) (lf 8781316788803793485836) (lf 135805726941383) (lf 135805726941383)) (lf 3490145))) (node (node (node (lf 1335443) (lf 1026943867054456843) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8043744286519220420662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 1130493676490096662) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 999900282413105174) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 8855446045267516456984) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 1130517867088445482) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913))) (node (node (lf 963870386017198226) (lf 8855401011470265925660) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653868811560468630) (lf 1026930673317609544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756520526) (lf 7305631303900850290696) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3473717)) (node (node (lf 1564833) (lf 105565196386356) (lf 1564833) (lf 1564833)) (node (lf 5570650179) (lf 9150621013826612281444) (lf 5570650179) (lf 5570650179)) (node (lf 8121098341) (lf 7305649320498383061004) (lf 8121098341) (lf 8121098341)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 8486276976612030644248) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 1008906379203444790) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 1130500273828397082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 7674611231267590848538) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 8855211860285916020764) (lf 1812127763) (lf 1812127763)) (node (lf 131954281685164) (lf 16107159664) (lf 131954281685164) (lf 131954281685164)) (node (lf 14967038151) (lf 138004682702958) (lf 14967038151) (lf 14967038151)) (node (lf 3195157) (lf 909831590682116158) (lf 3195157) (lf 3195157))) (node (node (lf 10268893321) (lf 1026906484061798428) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 8486484176279750525014) (lf 12953526425) (lf 12953526425)) (node (lf 15101206689) (lf 936849886690279432) (lf 15101206689) (lf 15101206689)) (lf 3522881)) (node (node (lf 10625612834976674545680) (lf 8855337974269622157364) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1459221259681832964) (lf 1130485978969063432) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 62129856929895) (lf 828744804740546580) (lf 62129856929895) (lf 62129856929895)) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 131951596797976) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400994) (lf 125357211287616) (lf 1400994) (lf 1400994)) (node (lf 129755929673868) (lf 1130512368859136032) (lf 129755929673868) (lf 129755929673868)) (node (lf 2105533) (lf 8191120068630932701216) (lf 2105533) (lf 2105533))) (node (node (lf 86321931657363) (lf 105563585773596) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915996995733) (lf 981890278997311552) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040033) (lf 1130517869235929162) (lf 2040033) (lf 2040033)) (node (lf 3440925) (lf 7674728344649111994430) (lf 3440925) (lf 3440925))) (node (node (lf 1270064574753816586) (lf 109962706092076) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1432213955031851054) (lf 1117010363788755030) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 6778806309) (lf 8191291192222633558024) (lf 6778806309) (lf 6778806309)) (lf 3178833)) (node (node (lf 11208532131) (lf 8486511179185817124916) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1130485979237498892) (lf 15369543813) (lf 15369543813)) (node (lf 1966319) (lf 7010555462912068419604) (lf 1966319) (lf 1966319)) (lf 11543085067)))) (node (node (node (node (lf 286727) (lf 16643981323) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 136351656640566) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 1130496974890811412) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 8781388851895389683734) (lf 974899) (lf 974899))) (node (node (lf 10537246853) (lf 8412679151501408124952) (lf 10537246853) (lf 10537246853)) (node (lf 8707655931444491223180) (lf 136353804124246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101206729) (lf 1130511269750145062) (lf 15101206729) (lf 15101206729)) (node (lf 3260675) (lf 855785095276511268) (lf 3260675) (lf 3260675))) (node (node (lf 10256777027746147745798) (lf 864776898818342940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957911) (lf 8265105225299742343240) (lf 101717107957911) (lf 101717107957911)) (node (lf 745501) (lf 7674521149379438624776) (lf 745501) (lf 745501)) (lf 3391789)) (node (node (lf 103914386186381) (lf 8412697176895033917484) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695649) (lf 8855464099248444571744) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720846534) (lf 828744804203675660) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391845))) (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 8855401025763917086774) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512009) (lf 138001058545686) (lf 13490512009) (lf 13490512009)) (node (lf 8523817079) (lf 8191246163922941165590) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 8855464059666025971736) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 15301689444) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 891813892698193962) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 8412697168098940895260) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297269) (lf 1035937872572366920) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967070935) (lf 8781370829800298774536) (lf 14967070935) (lf 14967070935)) (lf 3408183)) (node (node (lf 1826971) (lf 125356405981236) (lf 1826971) (lf 1826971)) (node (lf 14161584323) (lf 9150666049822886068324) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445350457416) (lf 8191120057635816423436) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 8855247886883911794712) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 9150611981338590085174) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906513099) (lf 1130512368456482842) (lf 15906513099) (lf 15906513099)) (node (lf 1117028512710705334) (lf 855785094605422618) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161191059) (lf 8412526031313100505116) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 8265042170506912530496) (lf 3557187603) (lf 3557187603)) (node (lf 16577650839) (lf 1130517868430622782) (lf 16577650839) (lf 16577650839)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543))) (node (node (lf 10268876937) (lf 8855473069064303984668) (lf 10268876937) (lf 10268876937)) (node (lf 12953559221) (lf 981902374967394390) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 7305766411889671651336) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 12953329821) (lf 8265105214304626065460) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 1130494775062216712) (lf 1614019) (lf 1614019)) (node (lf 69826572574823) (lf 7010456383720266088468) (lf 69826572574823) (lf 69826572574823)) (lf 3539327))) (node (node (node (lf 9740205138888510980100) (lf 7896071238244798824472) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1130534359092019232) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640414) (lf 882806692772347936) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147925139) (lf 123155772080156) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 8412724209487914467392) (lf 103915996881045) (lf 103915996881045)) (node (lf 2039961) (lf 1130534362313244752) (lf 2039961) (lf 2039961)) (node (lf 3244321) (lf 8781541996272953114686) (lf 3244321) (lf 3244321))) (node (node (lf 14698111123) (lf 126455380754476) (lf 14698111123) (lf 14698111123)) (node (lf 12886466742) (lf 9150593986731289870426) (lf 12886466742) (lf 12886466742)) (node (lf 129757741858980) (lf 5903624713299868942348) (lf 129757741858980) (lf 129757741858980)) (lf 3342673)) (node (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1130494775330652172) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211025) (lf 936849887495585812) (lf 7584211025) (lf 7584211025)) (lf 12214255627)))) (node (node (node (node (lf 548875) (lf 105561572507659) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 8412580088802280210486) (lf 15369281669) (lf 15369281669)) (node (lf 5436416071) (lf 1130511268542185492) (lf 5436416071) (lf 5436416071)) (node (lf 2056439) (lf 8781415873493153955862) (lf 2056439) (lf 2056439))) (node (node (lf 139275) (lf 8412697165899917639704) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430984) (lf 1130525563401519142) (lf 131956429430984) (lf 131956429430984)) (node (lf 3326211) (lf 828759099599880230) (lf 3326211) (lf 3326211))) (node (node (lf 100615582834835) (lf 8412616103305648078876) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 8855419050058031251528) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 7305604282303086018568) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 103914386137229) (lf 1035922479409578028) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 1035951068054077536) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720617126) (lf 7010456379322219577356) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 8412417942723020161048) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 8412697182392592056374) (lf 11208532105) (lf 11208532105)) (node (lf 14027399305) (lf 1130514567211335702) (lf 14027399305) (lf 14027399305)) (node (lf 8523800679) (lf 7010483408616565243930) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957257) (lf 9150620972045170425880) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 15435907174) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14094467220) (lf 1130517867491098672) (lf 14094467220) (lf 14094467220)) (node (lf 3293453) (lf 8191210146121038413866) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685128) (lf 981870489130188828) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416639129) (lf 1080973869248757832) (lf 12416639129) (lf 12416639129)) (node (lf 6510338081) (lf 7305649318299359805448) (lf 6510338081) (lf 6510338081)) (lf 3244351)) (node (node (lf 999903581619568790) (lf 7379562419573154644020) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15235342531) (lf 9150666050922397696102) (lf 15235342531) (lf 15235342531)) (node (lf 1630361895557480490) (lf 7305703363693911605260) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 1035927978309894198) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15906463885) (lf 1130534358689366042) (lf 15906463885) (lf 15906463885)) (node (lf 16712130745) (lf 7674728324857902694426) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 810733703289798684) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 900825487046672448) (lf 12282388643) (lf 12282388643)) (node (lf 1761481) (lf 1130514570298343492) (lf 1761481) (lf 1761481)) (node (lf 3408153) (lf 936857586492899398) (lf 3408153) (lf 3408153))) (node (node (lf 12416458905) (lf 1080949680932519964) (lf 12416458905) (lf 12416458905)) (node (lf 12685058205) (lf 9150593984532266614870) (lf 12685058205) (lf 12685058205)) (node (lf 7181459491) (lf 7305793433487435923464) (lf 7181459491) (lf 7181459491)) (lf 3227975)) (node (node (lf 15101075617) (lf 963869284760207412) (lf 15101075617) (lf 15101075617)) (node (lf 15369576645) (lf 1130507969201946632) (lf 15369576645) (lf 15369576645)) (node (lf 69826438324327) (lf 7010483405318030360596) (lf 69826438324327) (lf 69826438324327)) (lf 774704900767711243))) (node (node (node (lf 13490004101) (lf 8855301930079440338968) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510409228) (lf 123158724870216) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 138001058660388) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 1071957877122252832) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516071190661) (lf 131951865233436) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 9150593972437638709312) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376087627) (lf 5903588682303826657288) (lf 6376087627) (lf 6376087627)) (node (lf 3195173) (lf 8191291225207982391364) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 7379562415175108132908) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 9150612001129799385178) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 15235113123) (lf 9150620987438333214772) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1130507969470382092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192107217) (lf 8191210134026410508308) (lf 132507192107217) (lf 132507192107217)) (lf 12885426187)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940568519524359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 8486403093894271664182) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1130525562193559572) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056419) (lf 855785094336987158) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 981868290106933272) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 14630764634) (lf 3154468903) (lf 3154468903)) (node (lf 1761491) (lf 1130507971483648042) (lf 1761491) (lf 1761491)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567))) (node (node (lf 12282159251) (lf 900805695837372444) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 8855446071655795523656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 6493974564656153624584) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 846763051944411276) (lf 100067638165556) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 9150666047623862812768) (lf 1597507) (lf 1597507)) (node (lf 6913040457) (lf 828750301761896460) (lf 6913040457) (lf 6913040457)) (lf 3539307))) (node (node (node (lf 2483200005) (lf 9150287705672744402968) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 9150566945342316298294) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 1130491477735243802) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986798647) (lf 7010501423015074758682) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 9150666008041444212760) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 16107044970) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 138001998348358) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 8191210149419573297200) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 8855446047466539712540) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 1080973870188331080) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321425) (lf 7010555456314998652936) (lf 15101321425) (lf 15101321425)) (lf 3375425)) (node (node (lf 53330676293661) (lf 7896107282434980642868) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 136347898544234) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 8191210129628363997196) (lf 1941733) (lf 1941733)) (lf 3187075))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (node (lf 11544125602) (lf 109964048269376) (lf 11544125602) (lf 11544125602)) (node (lf 15906414733) (lf 1130500274231050272) (lf 15906414733) (lf 15906414733)) (node (lf 2105595) (lf 6494001599448057430048) (lf 2105595) (lf 2105595))) (node (node (lf 29139004497941) (lf 8412535038512355262492) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856932) (lf 963875880487796800) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101255833) (lf 1130514570432561222) (lf 15101255833) (lf 15101255833)) (node (lf 3244315) (lf 999913478834339920) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 8043600165833586163756) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356211759) (lf 9150621006130030886998) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 7453376393276635529224) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 1335331) (lf 8855419039062914973748) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1130517864806744072) (lf 125907571875973) (lf 125907571875973)) (node (lf 110621361578709332299202606) (lf 6272631656766815633428) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 85769020735499))) (node (node (node (lf 221195) (lf 8265042148516679974936) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 131954818023496) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 1130514568150859812) (lf 1712209) (lf 1712209)) (node (lf 17248821441) (lf 7305793446681575456800) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537312389) (lf 7896071240443822080028) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1035933474525855808) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905995) (lf 5682263782215928414216) (lf 52232909905995) (lf 52232909905995)) (lf 3227943)) (node (node (lf 2214830101) (lf 900814490588217388) (lf 2214830101) (lf 2214830101)) (node (lf 106115691421881) (lf 1035947769519194202) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231)) (lf 3277151)) (node (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 1130517865075179532) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507057660081) (lf 828750302432985110) (lf 132507057660081) (lf 132507057660081)) (lf 15301640199))))) (node (node (node (node (node (lf 155653) (lf 868363) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 126456051843126) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575462789314) (lf 1130491477332590612) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9445818464107209818288) (lf 6493992586751244533782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9887580933094851559428) (lf 900803496814116888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739076749) (lf 125358687682646) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540187664) (lf 1130500274633703462) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 47832447000599) (lf 864776897476165660) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 1080969472141819968) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331803290) (lf 828744803935240200) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195179)) (node (node (lf 103914654638235) (lf 963864885371519020) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557105825) (lf 1117012562812010586) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 6051207673089068548108) (lf 135805726941351) (lf 135805726941351)) (lf 3514795))) (node (node (node (lf 1597587) (lf 123152416636939) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 8265105215404137693238) (lf 12282290339) (lf 12282290339)) (node (lf 110514274869385) (lf 1130494776001740822) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 1071957876451164182) (lf 1728691) (lf 1728691))) (node (node (lf 9961593105863934033926) (lf 9150593950447406153752) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 1130525563669954602) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 7305766428382346068006) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 9150548916650155622428) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 8855464086054305038408) (lf 106115288719541) (lf 106115288719541)) (node (lf 12913288357932669026382) (lf 7453205256490795139080) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3506485)) (node (node (lf 1826977) (lf 109963242962996) (lf 1826977) (lf 1826977)) (node (lf 6644392003) (lf 1035953267077333092) (lf 6644392003) (lf 6644392003)) (node (lf 7584129097) (lf 828753600296828940) (lf 7584129097) (lf 7584129097)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 8855446061760190873654) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 138001058578458) (lf 14698504387) (lf 14698504387)) (node (lf 16577781975) (lf 8191120065332397817882) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 16644030584) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1130511271360757822) (lf 14967038103) (lf 14967038103)) (node (lf 3227925) (lf 936853188446388286) (lf 3227925) (lf 3227925))) (node (node (lf 12416393367) (lf 8855464061865049227292) (lf 12416393367) (lf 12416393367)) (node (lf 16711688377) (lf 981902373625217110) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 999900281473581064) (lf 17248821409) (lf 17248821409)) (lf 3547567)) (node (node (lf 10625756950164750401552) (lf 9150485879449511854132) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490495683) (lf 1130488177992351752) (lf 13490495683) (lf 13490495683)) (node (lf 69826572574827) (lf 7010438369321756573716) (lf 69826572574827) (lf 69826572574827)) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 136349643374616) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 126456722931776) (lf 1417261) (lf 1417261)) (node (lf 129756332327052) (lf 1130514567882424352) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941693) (lf 7010555469509138186272) (lf 1941693) (lf 1941693))) (node (node (lf 10268876947) (lf 109961632350236) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 8855419045659984740416) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843353) (lf 1130525565817438282) (lf 1843353) (lf 1843353)) (node (lf 3522845) (lf 8191237178713918963774) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 119858310889516) (lf 10537361555) (lf 10537361555)) (node (lf 11732696719620923899950) (lf 8412724223781565628506) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 6778560549) (lf 8781650052977196253192) (lf 6778560549) (lf 6778560549)) (lf 3211601)) (node (node (lf 11476967587) (lf 8855446060660679245876) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1130488178260787212) (lf 1630279) (lf 1630279)) (node (lf 16108085478) (lf 855785094202769428) (lf 16108085478) (lf 16108085478)) (lf 900814488306286599)))) (node (node (node (node (lf 548871) (lf 1032203) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 12214845494) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 1130500273425743892) (lf 44535120453701) (lf 44535120453701)) (node (lf 811059) (lf 828753600967917590) (lf 811059) (lf 811059))) (node (node (lf 11610988677) (lf 8855401009271242670104) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 14362329174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948553) (lf 1130512369261789222) (lf 16174948553) (lf 16174948553)) (node (lf 3285391) (lf 936849888569327652) (lf 3285391) (lf 3285391))) (node (node (lf 10256777044238889312274) (lf 7896107269240841109532) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 105015777091751) (lf 8855401035659521736776) (lf 105015777091751) (lf 105015777091751)) (node (lf 794653) (lf 8191029983444245594120) (lf 794653) (lf 794653)) (lf 3440941)) (node (node (lf 88521223348365) (lf 981879283881033772) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 9150612004428334268512) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 7453160222693544607756) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613))) (node (node (node (lf 872488965) (lf 7379400274593406222360) (lf 872488965) (lf 872488965)) (node (lf 126456052375714) (lf 9150548930943806783542) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399365) (lf 1130507970141470742) (lf 14027399365) (lf 14027399365)) (node (lf 8121147495) (lf 8781650060673777647638) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957261) (lf 9150611964845915668504) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 131956697071716) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728709) (lf 1130511270421233712) (lf 1728709) (lf 1728709)) (node (lf 3195149) (lf 909828291207708714) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 8486484144393913319452) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526455) (lf 8855473093253559795784) (lf 12953526455) (lf 12953526455)) (node (lf 123160269373654) (lf 6272631650169745866760) (lf 123160269373654) (lf 123160269373654)) (lf 3424567)) (node (node (lf 1564823) (lf 12080463924) (lf 1564823) (lf 1564823)) (node (lf 15235326147) (lf 1080989263351119972) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 8781415867995595816972) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 100065759117336) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 1026920779055136822) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027415693) (lf 1130514567479771162) (lf 14027415693) (lf 14027415693)) (node (lf 2039929) (lf 909828290133966874) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 8486313007608072929308) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 8412616123096857378880) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 1130525565012131902) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 936856486981271620) (lf 3227927) (lf 3227927))) (node (node (lf 12416393365) (lf 9150620974244193681436) (lf 12416393365) (lf 12416393365)) (node (lf 12953559213) (lf 8412724221582542372950) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 7674701293364533772296) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 15100813469) (lf 8412679166894570913844) (lf 15100813469) (lf 15100813469)) (node (lf 15369543875) (lf 1130496974085505032) (lf 15369543875) (lf 15369543875)) (node (lf 62129856897103) (lf 7231817312605183361044) (lf 62129856897103) (lf 62129856897103)) (lf 10200743947))) (node (node (node (lf 9740205143286557491204) (lf 8412580072309605793816) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055082509) (lf 12885934144) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1130494776941264932) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640382) (lf 891813892027105312) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 86321931657349) (lf 125354795368476) (lf 86321931657349) (lf 86321931657349)) (node (lf 846777897163571364) (lf 8486511185782886891584) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711950489) (lf 1130534363252768862) (lf 16711950489) (lf 16711950489)) (node (lf 3277089) (lf 8191291221909447508030) (lf 3277089) (lf 3277089))) (node (node (lf 119857237680274) (lf 11543593004) (lf 119857237680274) (lf 119857237680274)) (node (lf 1581121) (lf 1008926171754922074) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 6051198665889813790732) (lf 125909249589412) (lf 125909249589412)) (lf 3359063)) (node (node (lf 12013854883) (lf 8855464075059188760628) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1130496974353940492) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584210993) (lf 999900282278887444) (lf 7584210993) (lf 7584210993)) (lf 864791188308672523)))) (node (node (node (node (lf 286739) (lf 1008916274136809479) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 8486367065097252634678) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 1130512368053829652) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023651) (lf 828759098526138390) (lf 2023651) (lf 2023651))) (node (node (lf 139271) (lf 8486484142194890063896) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 14630600794) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 8781442903887011250214) (lf 3350935) (lf 3350935))) (node (node (lf 12282175639) (lf 8486403079600620503068) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 981894678385999944) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 7674539163777948139528) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 720662262378037388) (lf 1080958476085968940) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9445602264933595480224) (lf 1080987063388291168) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 7231817308207136849932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 8486204919017992585240) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 8486484158687564480566) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 1130517865746268182) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800663) (lf 7231844337501482516506) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288604689) (lf 1035911485635477528) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 131956831289446) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 1130525564072607792) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 891813893100847152) (lf 3326221) (lf 3326221))) (node (node (lf 1261025489527668744) (lf 8412724189696705167388) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 16711622839) (lf 1117002666804592712) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 828753600028393480) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 1318945) (lf 8265006135112823734324) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1080990362862747750) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 891813890684928012) (lf 16175177957) (lf 16175177957)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 100064014712886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513093) (lf 1130493677161185312) (lf 15906513093) (lf 15906513093)) (node (lf 17249018041) (lf 7010501426313609642016) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8043744292016778559552) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 1130517868833275972) (lf 2040023) (lf 2040023)) (node (lf 3490073) (lf 999907981276201030) (lf 3490073) (lf 3490073))) (node (node (lf 12416393353) (lf 1116978477951549468) (lf 12416393353) (lf 12416393353)) (node (lf 12684992669) (lf 1008923972731666518) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 7453367386077380771848) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 123708011454621) (lf 8265123228703135580212) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490495621) (lf 1130511267736879112) (lf 13490495621) (lf 13490495621)) (node (lf 61030076833871) (lf 7231844334202947633172) (lf 61030076833871) (lf 61030076833871)) (lf 810733698323546123))) (node (node (node (lf 13490135177) (lf 9150449835259330035736) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1130507971080994852) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 7231979448788838760480) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268876933) (lf 136349911810076) (lf 10268876933) (lf 10268876933)) (node (lf 846777897163456660) (lf 1008911878103760960) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376087579) (lf 6051162634893771505672) (lf 6376087579) (lf 6376087579)) (node (lf 3227941) (lf 8191291226307494019142) (lf 3227941) (lf 3227941))) (node (node (lf 2214830107) (lf 8043645201829859950636) (lf 2214830107) (lf 2214830107)) (node (lf 175926223028256) (lf 1026940570264436826) (lf 175926223028256) (lf 175926223028256)) (node (lf 7449927751) (lf 828743704692031500) (lf 7449927751) (lf 7449927751)) (lf 3178845)) (node (node (lf 8338730055520019054755) (lf 9150666023434607001652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1130511268005314572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141303419363537) (lf 8781650059574266019860) (lf 141303419363537) (lf 141303419363537)) (lf 13422362635)))) (node (node (node (node (lf 1204357) (lf 1026940568519524363) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 8855337975369133785142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4899512329) (lf 1130534358286712852) (lf 4899512329) (lf 4899512329)) (node (lf 2056403) (lf 882806692101259286) (lf 2056403) (lf 2056403))) (node (node (lf 647179) (lf 8412724187497681911832) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 1130511270018580522) (lf 1794259) (lf 1794259)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 14429642899) (lf 8043744272225569259548) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 9150593976835685220424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 828750301493461000) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 846764701413179532) (lf 8043600170231632674868) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4765294659) (lf 1080987064327864416) (lf 4765294659) (lf 4765294659)) (node (lf 8121098343) (lf 7010483400919983849484) (lf 8121098343) (lf 8121098343)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 702645113209454616) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 981884782781349942) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 1130493676758532122) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 828753601236353050) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1080947481909264408) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 16643981418) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 138002266783818) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 8191291214212866113584) (lf 3260687) (lf 3260687))) (node (node (lf 10268893333) (lf 9150593952646429409308) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184565) (lf 1117002667207360584) (lf 136902151184565) (lf 136902151184565)) (node (lf 17248821471) (lf 855785093397463048) (lf 17248821471) (lf 17248821471)) (lf 3408193)) (node (node (lf 35736342700049) (lf 8265042163909842763828) (lf 35736342700049) (lf 35736342700049)) (node (lf 1459205866317692932) (lf 1117024657439916144) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906676909) (lf 7453376395475658784780) (lf 15906676909) (lf 15906676909)) (lf 3219847))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (node (lf 11544125602) (lf 117660629778496) (lf 11544125602) (lf 11544125602)) (node (lf 129756332376260) (lf 138001058627616) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056429) (lf 828753601639006240) (lf 2056429) (lf 2056429))) (node (node (lf 29138736029701) (lf 8486322014807327686684) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856916) (lf 963875881829974080) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711868617) (lf 1130517868967493702) (lf 16711868617) (lf 16711868617)) (node (lf 3277083) (lf 1071971072872398928) (lf 3277083) (lf 3277083))) (node (node (lf 1270030489893355530) (lf 8412535047308448284716) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 69823350956087) (lf 1035945570495938646) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 7674737322161552801800) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 2617548835) (lf 9150566944242804670516) (lf 2617548835) (lf 2617548835)) (node (lf 1876165) (lf 1130525561388253192) (lf 1876165) (lf 1876165)) (node (lf 16108085478) (lf 6493992585651732906004) (lf 16108085478) (lf 16108085478)) (lf 1080949679992307723))) (node (node (node (lf 352267) (lf 8412616101106624823320) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 136352864600136) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412361) (lf 1130517866685792292) (lf 53331750412361) (lf 53331750412361)) (node (lf 1157561459784024256) (lf 7674737335355692335136) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12147990677) (lf 8043645193033766928412) (lf 12147990677) (lf 12147990677)) (node (lf 34638307581975) (lf 8855473088855513284672) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 5903624711100845686792) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 2214830093) (lf 900814491930394668) (lf 2214830093) (lf 2214830093)) (node (lf 106115691421873) (lf 1080983764853407834) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 55528894275589) (lf 117659958689846) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023060679) (lf 1130525561656688652) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419117745) (lf 7231844335302459260950) (lf 141303419117745) (lf 141303419117745)) (lf 15301640203))))) (node (node (node (node (node (lf 286725) (lf 16107044875) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 12214681654) (lf 125905692565667) (lf 125905692565667)) (node (lf 126458200129735) (lf 1130493676355878932) (lf 126458200129735) (lf 126458200129735)) (node (lf 1153054011731607728) (lf 828752501456273430) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 9887652990688889487364) (lf 8043744270026546003992) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 126458199326806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716473473078771728) (lf 138001058676774) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3227907) (lf 7305676355290286866468) (lf 3227907) (lf 3227907))) (node (node (lf 47832446984211) (lf 8855301932278463594524) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512780695877238806) (lf 1116998269160849472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126020317460381850) (lf 7231799291609604079624) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244331)) (node (node (lf 86322065875085) (lf 963864886713696300) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 8486529217773582450784) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 6272568601973985820684) (lf 131407143297191) (lf 131407143297191)) (lf 3539297))) (node (node (node (lf 1597603) (lf 1080987063388209163) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 8412679167994082541622) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1130496975025029142) (lf 14027399367) (lf 14027399367)) (node (lf 1126035161941164210) (lf 8191210135125922136086) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1140957193) (lf 1008889887871205400) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 15033417824) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1130534359763107882) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 8781505954281794551846) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 963856090620674076) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 9150611991234194735176) (lf 12416639157) (lf 12416639157)) (node (lf 12913288357382577635406) (lf 7674566185375712411656) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3522869)) (node (node (lf 1269911) (lf 119858847760436) (lf 1269911) (lf 1269911)) (node (lf 13356277955) (lf 1080989262411546724) (lf 13356277955) (lf 13356277955)) (node (lf 8121000009) (lf 7010528436916257636364) (lf 8121000009) (lf 8121000009)) (lf 3391859))) (node (node (node (lf 13221568645) (lf 8412526029114077249560) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 9150593966940080570422) (lf 96768164659336) (lf 96768164659336)) (node (lf 14631395522) (lf 1130507970409906202) (lf 14631395522) (lf 14631395522)) (node (lf 16577781943) (lf 8781415875692177211418) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 7379508363183486566428) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 7896107289032050409536) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 1130512370872401982) (lf 16577650887) (lf 16577650887)) (node (lf 3277077) (lf 999903583229689918) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 9150611967044938924060) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 8855419057754612645974) (lf 16711622809) (lf 16711622809)) (node (lf 141302345375905) (lf 1071957875511640072) (lf 141302345375905) (lf 141302345375905)) (lf 3178821)) (node (node (lf 10625756967207516176400) (lf 900818889976905780) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13490495683) (lf 1130491476527284232) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929871) (lf 7674521155976508391444) (lf 62129856929871) (lf 62129856929871)) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 10201579544) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 12885770304) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1130517866417356832) (lf 5436465227) (lf 5436465227)) (node (lf 140754267504828) (lf 8781442900588476366880) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447573) (lf 9150566950839874437184) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040009) (lf 1130534361910591562) (lf 2040009) (lf 2040009)) (node (lf 3178785) (lf 7674737351848366751806) (lf 3178785) (lf 3178785))) (node (node (lf 14698127515) (lf 123156845821996) (lf 14698127515) (lf 14698127515)) (node (lf 1432213954964668462) (lf 8486511200076538052698) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1603336999258325028) (lf 5534689831825006821388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3244369)) (node (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 1130491476795719692) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958118) (lf 882806691967041556) (lf 1958118) (lf 1958118)) (lf 1008900880973791243)))) (node (node (node (node (lf 155659) (lf 105560230330375) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 7379562420672666271798) (lf 12148056197) (lf 12148056197)) (node (lf 4899528773) (lf 138001058529300) (lf 4899528773) (lf 4899528773)) (node (lf 679987) (lf 6494019608349008805910) (lf 679987) (lf 679987))) (node (node (lf 11611119757) (lf 963853891597418520) (lf 11611119757) (lf 11611119757)) (node (lf 8707709974640019669132) (lf 123159932829786) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079633) (lf 1130514568285077542) (lf 16175079633) (lf 16175079633)) (node (lf 3293443) (lf 999900283352629284) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044238889312262) (lf 8043681221830785957916) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015777091735) (lf 963880279876485192) (lf 105015777091735) (lf 105015777091735)) (node (lf 191321466421276) (lf 5903651732698609958920) (lf 191321466421276) (lf 191321466421276)) (lf 3457325)) (node (node (lf 103914654638229) (lf 8855446056262632734764) (lf 103914654638229) (lf 103914654638229)) (node (lf 7121298999747529801888) (lf 1026943868799320160) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1071983720075411622) (lf 6272586616372495335436) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 7895909108658213191704) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 963870384271835190) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 1130511268676403222) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 1026904286380720152) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 136354743648356) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728661) (lf 1130512369932877872) (lf 1728661) (lf 1728661)) (node (lf 3244301) (lf 999900283755282474) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685140) (lf 8855419025868775440412) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115288719513) (lf 9150620998433449492552) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 1826967) (lf 136351522422836) (lf 1826967) (lf 1826967)) (node (lf 13624729795) (lf 1117018060370149476) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 828759097855049740) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 11074183301) (lf 8412535036313332006936) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8855473083357955145782) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 1130517866014703642) (lf 15906463941) (lf 15906463941)) (node (lf 25233924214) (lf 936849887898239002) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 8855247889082935050268) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 900825485704495168) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 1130534361105285182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 999906881764573252) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349897) (lf 1116978477548781596) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559197) (lf 8486511197877514797142) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 8191210127429340741640) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 12953329817) (lf 8855401024664405458996) (lf 12953329817) (lf 12953329817)) (node (lf 15369543875) (lf 1130500272620437512) (lf 15369543875) (lf 15369543875)) (node (lf 62129856897071) (lf 7305604288900155785236) (lf 62129856897071) (lf 62129856897071)) (lf 900803493189845003))) (node (node (node (lf 9740205143287027277830) (lf 8486367048604578218008) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1351106279510458380) (lf 117661166649416) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1130496975964553252) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563509310) (lf 936849888300892192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339658901) (lf 126454307012636) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163571348) (lf 1008911876761583680) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1117015867253129368) (lf 5460866824533992112136) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3326241) (lf 7674737355146901635140) (lf 3326241) (lf 3326241))) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 1026940568922259546) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062975421309026468) (lf 6124985642184786214924) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408215)) (node (node (lf 15235080355) (lf 1026919679543509044) (lf 15235080355) (lf 15235080355)) (node (lf 56630687948871) (lf 1130500272888872972) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856716849) (lf 7305766418486741418004) (lf 62129856716849) (lf 62129856716849)) (lf 1008906378532012043)))) (node (node (node (node (lf 548883) (lf 1008916274136809483) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 864791191127326774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 1130514567077117972) (lf 4899528713) (lf 4899528713)) (node (lf 2023635) (lf 7010555464011580047382) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 8855419023669752184856) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1130500274902138922) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 14429659287) (lf 8855337961075482624028) (lf 14429659287) (lf 14429659287)) (node (lf 105015642742935) (lf 8412724213885960978504) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 6125039683181291503624) (lf 53332690001999) (lf 53332690001999)) (lf 3244337)) (node (node (lf 846764701413228692) (lf 94566456573996) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933327044768) (lf 1117015860944126048) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584145509) (lf 7305604284502109274124) (lf 7584145509) (lf 7584145509)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 702645111867277336) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 981884781439172662) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1130525562327777302) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 7305631313796454940698) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436088337) (lf 1080947480969691160) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 136354877866086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1130534360165761072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 936849889374634032) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 8486511165991677591580) (lf 88520954929301) (lf 88520954929301)) (node (lf 136901614297241) (lf 109959619362888) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510223393) (lf 7010510420318724866056) (lf 6510223393) (lf 6510223393)) (lf 3309887)) (node (node (lf 35736342732825) (lf 8412580087702768582708) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 1117019159881777254) (lf 15235375299) (lf 15235375299)) (node (lf 1974509) (lf 936849886958714892) (lf 1974509) (lf 1974509)) (lf 3506553))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (node (lf 10994736874783114616842) (lf 9150666024534118629430) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14027366541) (lf 1130494776672829472) (lf 14027366541) (lf 14027366541)) (node (lf 140754200477880) (lf 7231862355198526914592) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 8265105220901695832128) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761433) (lf 1130525565414785092) (lf 1761433) (lf 1761433)) (node (lf 3162395) (lf 1071965575314260038) (lf 3162395) (lf 3162395))) (node (node (lf 6789122479188201341064) (lf 100067101294636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864795044384964764) (lf 9150611998930776129622) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369789635) (lf 7674728314962298044424) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 123708011454617) (lf 8412697181293080428596) (lf 123708011454617) (lf 123708011454617)) (node (lf 15369576645) (lf 1130512367248523272) (lf 15369576645) (lf 15369576645)) (node (lf 69826438324303) (lf 7305631310497920057364) (lf 69826438324303) (lf 69826438324303)) (lf 10469212171))) (node (node (node (lf 109961364447364) (lf 864774699795087384) (lf 109961364447364) (lf 109961364447364)) (node (lf 97318390292621) (lf 126457259802696) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1130511269615927332) (lf 7449731143) (lf 7449731143)) (node (lf 17248952545) (lf 7453340377673756033056) (lf 17248952545) (lf 17248952545))) (node (node (lf 12147957909) (lf 10470015004) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 8486529200181396406336) (lf 1499191) (lf 1499191)) (node (lf 6107586635) (lf 6272523563778688778248) (lf 6107586635) (lf 6107586635)) (lf 3162407)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 1035947768177016922) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7449927719) (lf 7010429357724455305228) (lf 7449927719) (lf 7449927719)) (lf 3211615)) (node (node (lf 1351717) (lf 1116991672091082804) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1130512367516958732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141303419363505) (lf 828747003898052630) (lf 141303419363505) (lf 141303419363505)) (lf 14362001419)))) (node (node (node (node (lf 1335429) (lf 119855223881739) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 9150485880549023481910) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416009) (lf 1130488178931875862) (lf 5436416009) (lf 5436416009)) (node (lf 2056371) (lf 891813891356016662) (lf 2056371) (lf 2056371))) (node (node (lf 385031) (lf 8486511163792654336024) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 1130512369530224682) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 8265105201110486532124) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1008916276150272072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 7010483398720960593928) (lf 69825364451407) (lf 69825364451407)) (lf 3391797)) (node (node (lf 1319067) (lf 8412535051706494795828) (lf 1319067) (lf 1319067)) (node (lf 5033730115) (lf 1117015861346893920) (lf 5033730115) (lf 5033730115)) (node (lf 7584145481) (lf 7231844329804901122060) (lf 7584145481) (lf 7584145481)) (lf 3309935))) (node (node (node (lf 4630814725) (lf 94568200896536) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 8412724203990356328502) (lf 12416491657) (lf 12416491657)) (node (lf 12175328513094792527882) (lf 1130494776270176282) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130791) (lf 828755800259641370) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 7379472334386467536924) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 1032298) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 138002669437008) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293455) (lf 882809992917844030) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929289) (lf 1008892086894460956) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 8265123247394833252438) (lf 12416622745) (lf 12416622745)) (node (lf 15101321377) (lf 882806691161735176) (lf 15101321377) (lf 15101321377)) (lf 3440961)) (node (node (lf 53328528744465) (lf 8412616116499787612212) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953940559313576148996) (lf 1130480481410842632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941677) (lf 8781541968785162420236) (lf 1941677) (lf 1941677)) (lf 3416479))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (node (lf 1409195) (lf 119859653066816) (lf 1409195) (lf 1409195)) (node (lf 114362766885004) (lf 1130507970812559392) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056381) (lf 7231871362397781671968) (lf 2056381) (lf 2056381))) (node (node (lf 83417800140907063963435012) (lf 8855256896282189807644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 169328347742228) (lf 8265123235300205346880) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711868569) (lf 1130525565549002822) (lf 16711868569) (lf 16711868569)) (node (lf 3293467) (lf 1071978769453793374) (lf 3293467) (lf 3293467))) (node (node (lf 10404368996933625331722) (lf 9150404810258172526636) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 69823350956079) (lf 9150666042126304673878) (lf 69823350956079) (lf 69823350956079)) (node (lf 1035953273856082082) (lf 8191246156226359771144) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3244363)) (node (node (lf 2885984291) (lf 981883683269722164) (lf 2885984291) (lf 2885984291)) (node (lf 1613957) (lf 1130534357481406472) (lf 1613957) (lf 1613957)) (node (lf 16108085478) (lf 828753600833699860) (lf 16108085478) (lf 16108085478)) (lf 85770362912779))) (node (node (node (lf 614411) (lf 8486403077401597247512) (lf 614411) (lf 614411)) (node (lf 103915728511117) (lf 13422805064) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434569) (lf 1130525563267301412) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 8265006121918684200988) (lf 12147925125) (lf 12147925125)) (node (lf 65425170161687) (lf 1080969471202246720) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066955) (lf 828743704423596040) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 10477894764999764770828) (lf 8043744281021662281772) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 119855224012890) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 7674512144379207122956) (lf 131407143526567) (lf 131407143526567)) (lf 3375457)) (node (node (lf 10773348923200854310916) (lf 119858981978166) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 1130534357749841932) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153054011731837136) (lf 7674566193072293806102) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 15435874311))))))
set_option maxRecDepth 524288 in
private def p36402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197414486590c36184c1338095131a0c341b5822d06da0ac42c587131e7a1a0438182550b5a30cc02c88c0931b265c04ac095016a02e44c68c67089a31924cbc29f00fa265c38986810d6e3e5e6158cc100b211e40524997853e0acc2f78c2b197e01644c6844d197926560d181a9035a06c464b8c41184e329462c829900f6016423c80b5014a1adc340871319320a64186836b06da264e2f682b68dbb1e7436e498d853e01f432c84730b5a263412a87050d0a1ae405280b5187613f4634400d8352009c00f865f0cba3f1c144872f0cb61964112822706d60db404881b1035a068c0b78447073208e4300800d132630a46118c1f186630dc13385ad09fa26324c9c059118216b47cb8997132a172c4c94f978b5a11cc32c8f9704ce30f463f84fd0bda2df27cbcc5b18862f3c65a812b015e3ea2006c00d184d31de63b8bc9082231e2460c29f00fa32c463d8c6519ca099c05a84791f09003662c8c971882329465080b5053201ec061847909fa0032397c65f0cba23043978f971f8a3f261448fc783d6098a7e2cf971f7e330a7e1c1df00fa115c2268cd919ce00fc1cf801a9f8315cc1fc4fbf86fe3ede186836a9f2f32547df8cb71f8223047db8277194e0a6c03e805b036233b47ba80a50d761a2437d8f8705ee3e5a7e0cfbf196e068c63580af17be06b47e08f979f2e0daa7e0c61f0c26090418f4fbf8e5e320464a81dd118209940d48c5300f63f047df80b5034631aa7e0cf75036233b27dfc29500b602947c286bb06da1a241b586fb05ee086a397cfb71182099413c827d194e32dc03e8293036206b40d18ced187231ac7ba8059016a029435d86890df61cbc64a8f851f0e3ef61b682f706d51cbe7db88c104f2329c03e827d196e0a4c0d88ced1eea06b461c8059034631ac05a80a50d6e1a04389826505620db4397836a9ef73dec37b4fbb8f761bda7dbcbff11823ed40d18c6b015201e432f865d1f6e329c14781b1035a06a46768c3918a605cc7de812b1f753ef602c8f7508fe029414d822f19293eee11e8bde9f731ef436c4fb797fe23047da81a318d602a403c82650cb209d41318c81004e00dc0d48c5302e6020c35586810dae06c40d6844719da30e467380c309fa057a7dac65f0cba3ece1468fb185223ebe0f282629f5b1eec3a74fab88d2017405286b70d761a0434487630ea6120c28983f08d1b1b643de86b8801b057c36c86dd0d0a1a3435c8761014a003421e48c19182330a7d4c0c300b201f432c847f014a094455f815d152a1b5c28a86811f4f1b9c0e2447f8186016423f48c184be329c0d18c6b118232dc1bf836b05ee0c3c1868c39192a01640f0829b0476090410d8c8117be1bdc01880af02563e96340869f00cd230612f8ca71182099c640826917fe012c635823f17be3e940b780909f4b015c05a829300fa06c40d681a919da30e46298f7502563e8e06180a508ff1adc35c86bb0d021a1434486e70db21b340e2815f0a26042a1f5c0b500b6070c37386eb0dda1a04344868d0d6e1bdc3518719014a08740378067056e15cc1f5847f006633846758f1b19b13e8610d8f9f8d9e3e763ce86fc9f3704240338f958d923dee3dd869e9183230432c861d0c2606c40d681a919da30e47bd8ce71e7a3e527ccc0411e513e5667084cf096e25fa460c8c10cb2187430981b1035a06a46768c3918a613f46738f3d1f2a33827cbc37f19853e5626784b7130d3e4e675844d17fd3e4634886fe930307542a448c18cbe196c32c861d0c2606c40d681a9034633b46298c6b0a3a145427e8f7919ce3cf426788c11302066422685489f1f3cf42674f8d8f8a1e5e3df87969f171bfc7c4c0a50d221afa7c3c1e104353e161588f83814a3e063898f7f8f761ada7bec65901720ac438986810d6e029423384691ee53dee629865909fa25927bcc16f02e205cc60e8bff1eef01240484f758cb211d42388f7399c23cf46734f71866a195a7b7c5110a913db61ee85689ed7186c30982290b193d9e1088f3a8e5f0c34661469b8bce18020f7c69b0e5d07b60f681ef0c4d1f063158f670d3b1a743e04f6982320c7a7b3c62b0cdd3d9632782dd1ec71ec438fc7bf0e3d1db63b6869d8d3a1ebc3274f618c720fb425c4f5f859a0bba7aec0d705b93d6e33886569eb318ac3274f579e5600a27aac6370cdd3d4e0e083749ea31cec394c7c30e511c8607881968d2f1c841ba86970e7d3d3e3e087c30e393d3616382dc8f53041418246d58f52184234cc6990da93d2e34b872d06093d263e1876c9e8f3d0c3134f458f6a1c827a1c023004a157a7a0c5bb07ba117279fc2e50192040279ec3af088d3cee19c8f3986960bb279bc0c5020100060038001052a087479ac2b31e671bdc3dd87129e63100c3228400828f051c03b4f2f8eaa3cb63ce86ce9e57079c0f486269e530544793c43300ed3c8679084849e4b054421880769e47069478e4f218e9e3c7e3dd87628a8f151c3334f1d97b213f45ee4f1b88420e9c2014f198852100a217c42f00ed3c5e21484009e2b10a42494f1386aa199a788c61d1e1f0d3c3334f0d83d6096a3c5c7bf0f153c2e2df86669e13189430b81a703520c72783c5871ded3c163368f038f5e3c063e187c09dff18bc3274efd8c62193a77dc49f094200a277cc64f0c160b6a2e4c5c70b92029277bc1eb0459) (ReplayFast.packedGroup 6 0x11c423a846b2057408c66440df9972099463a82db047e08ec5e98cab01be2fcc1348c9b0d87079413040df816241b40d38c2d20d6304405e812920561b0c06f507984be310283bc1a1187541d632f865b20e7067c1c95071848208fc6218267187941be05b80a481bf19648358c1101be05bc0b6801d012141ae32c906aa0db1964016802f17e63044835c0c7030e05b2361c6c30f7a1a82834cc410b5a313278ecf1d1789416e30485e285730ae4153865f0cb641a482d836aa0d30ae480b861f0c26419e0d6831ea0cb186c30990638b22179a82ec293052a320a80bc2a70126197c32d901720b7068c1cc501786d608a42f342b984be0a9c32d865d202e024c0d181ad035206c42f385e31f9e17a4304847b20b608e4114858715fe0dac1b682b90e2e1eb43519063184e2f0c6108c370526015c82e8f82a0c72bfc02c905f18b231a4631829308ea3e0a82fc05920c20a4c7c1905d19be417c5ee506180b22f3464f905f8256105c037505d88ea11c45eb905319b5416e32c861b0c2630946418c571926164402c8293016a3cf47c18471191d40f623a84712079416682c905b17c205c45f2505b82f205cc6015059980a30ec0bb8be6a02f40c480b5057816a2f9a80bd05920aa068c10c825f0c36184c82b80ab017202d42f38be718ce405c2c84c07980e049c6115059a0aa068c12f8aff20af0a5410c805b0c36184c0d885e70bc617a40d485911f9e0f9482b8f83209e11c46525057852a016c2f385e30ae617a479a8ff2a0ab0a9c04950478212030c05e8c02a05b411c8168beca0a7196479e9023186200b4828c12b00cd413e32c8ca11e7a327a826d023209700b404250498f5a1bea823c26d04d231ba822c7ad0d45410e0b881c2a08319645ec8f3d17ad40ae02d902aa06701ec819503f8cb211cc23b903d991e3cf4646502f80b202947ed8110a053030c8194093801a1cbc32c861b0c26024c814902f191e3cf42ca8c8d0cba196c30085ed0aea2ad281dc6592073098c0138446a06f0ea4232503580f209b40435033835230fa811c6591e7a408a57fc0b501622f1a57dcafb15fe172c581503186860ccc1b55029a05240be3978093001a197432d861b0c2618042c685ed0aee2ad2816c26717d1051e0218146a05700bc03350298e5e003404981ad2052320c2d6865d0cb618042f68abaa053309402c847300fe0a6412f82650346315c460c0b51181409e647857b19b540963de86ac9f073e0c159502399ba11345fb50218cb230fc626857b1e7a312a80fc0b5034a315a80ec5751919406e0258090a03301f402d81e11fe6095437c87bd0e09405e020842900ed3f667ec86faa02b016c7f9501382e6029404290118d6e1eec355500f80820242806cab90b8a2aca09fc65f201a01dc09f8139032d403632f80410086066a805c47308ee336a34ac7590d23029434a86c08d031bdc37f86810d221a7c3ab8702a0131aec0524689814a1adc35d86810d121a7c3a987038e0601aa803c0a507e61aec802c7ad0ea5400e37f877d0ead400602d805d19193ffe10e8ff983b6098a7f9c1e10439024e0d680928d0b16b427e8440812730a47fc80931fe61cbc7f8800d190a0a8c30d8613036206a40d18cb51886316c06180b7015e32cc5e78ffd047e16342bb86849ffb197c32d861f0c260c7c1cc836a8d0b016c63881dd043a1be437f86850d221a0c3ab8ffd0736006c01f845719593ff632c84471e3232c46578ffb874212dc1fc4ff98e5e3fc40068c850546016c0d48c4300f6029435d86890df615dc10e81db03c2098c64b4ff78af60fca7f9c72f1fe2003464282a300b63ed45f7825f192e3fcc0f082a300b61aec34486fb1feb15dc10e4ff380f2068c05280a918b53fc632c847308ee32c479e8cae932b16b41d084fd088502862d683a1087d00363978995001a068c32f865b01420e641b58317036232a414f807d17e209a40558cc1185611e402c88c1814a1adc34087130bda0aca050c29f00fa3ed412f8231061a08e41b5836d036206b405088c100162f9c5f18be9132e2efa460cc5b18e22f3c4cb8c28801701f413480ab0015028632c80a108e611e423b88c11fdf3cf466f4995801a3ed412f89950e5d3fb636681089fd711e40d28ca49fd3030c0d48c409fcf312c79e8c4c9fcb019c00281089fab3f540524fe38d5a3e5e3de8714801b0034118800d1f8e1cbc32f865b036206b40d481a307320dac17b823318563e5c6544fe19fb602927cbcfcf1f2d3f5e7eb80a49fbf1eb43664aff960a2bfc2e98afc9fbb197432d86009fb71b347ecc7ad0d753e5e5e88059053202c462e8c451f2e04ac0618fd78d7a3cb40844fd58d7e0ad47e9c6910e351c0e00483f280170a6432c82b11f0a1c4c005805900ba1a046138c310e063cf412a8fd18b5a30ca7e7c07b00fa31027e6c3cd0ad13f167e28c729f9706347bb4fc584ce32627d4c7bb0d91003632f865d1f8e0a2439781b1035a06a40d1899500fa0a7c0068c71184630f462a8c7f016a11e47bf8fa3025631cc11c8bc89eff05bc0b880910092301a006c72f1f8e265414f807d034606b40d8800d18b630a465a8479132e3dfc5e74fa380b23e8a7bfc2391951265e02c8031015e04ac4c6c067012b02947bf869e801b1cbc7e3800d132a077c14f807d034606a40d681b10cbe)) (q (ReplayFast.packedGroup 6 0x31ac2f385e30bf216446338549083e28941fe8a18a1bb431c0d381a90c3e184c10c832321b5435686381a70352187c30982190646067c0d580570cb241b462f8ccd015e04ac033869f0d461a943dd87ad0f3a1b2437590d70212043c51e80bb0a32435286dc65913fd43666328f3d18c5435e37686cf00ae19640958109021e02ec28990d582da434e0b781c4a1a31af43ce8734a19f316413a8c54a18b015c32c812b0212070c05d90c4a18f431c0cf81a9034e015c32f865b184230b405782a1219e0e54860836f0fe642160d3819f184206a4616836f035630dc86480a50d6e1eec38982b70bd2421453650cf834e06ac61b90c9035230b4150819f184202bc02b8659219a029435b87bb0d56433c5f1802d21a2425460080c702da05bc04250d1834e433c5f1802d035630dc86481a9185a0a840cf8c21015e015c866898c9f4b3e9435b50cf834e06ac61b90c9035230b4150819f184202bc02b90cd014a1adc3dd869f20d63004017812d00cd433603e8079184e432e85a8be2a1931964238847518663cf461850c7833e06a402b865905fa41b462f80af0256019c34f86a10f761ef435b86c90d5a430c04d8295053632ac64d825f216a098c1328bf30046020c862c16f02d9430e0d4819f18be04ac05781ab199a015c32c90c3182202f408584b7198e3cf4664807f08e20292861c1a9033e317c05781ab199a015c32c906b018e2fcc0b6807902de0294238846b08ea413466450c199560bf461450bf818601f417e90bd82ba42947ef86daa177201453347098d7e094c3be87089f5f31c47d78c96861f0c3c79a427583ca09d285cc44719611d2e3d6874aa16f1b041fb87598e721d6285ac27704bd404680880a4a1671ae4052468d814a1a340ae4f1f814a122478f86b6a16302bc0cf8c56a15f02fc05e8c3f034e3092823c659208e042405d816ca15b42341bc50ab82de05cc8478bf084eb09d4130509582524252838c61b0c2641c2853c057014e429a854c0af014e316c62a908f17cd429e0418069208a1aba852c0c30211428e03e8252a143197c32c801d009e012c0b6909f833e067284ec6bf0d660294235847108ea4134632509b88ae33a284cc057015e070c08490979fbe1baa84ac12d1841424e3b587390d694246384877d0d65423e13e901aa11b1ecc39f46918d221daa845c41118914226384801b210f1df43475085834e06ac2f18c370cd230e2841c01d008206740b650818f3a1af209bc65f0cb604ec09b8392a0f717e42f14f3586fe0daa3d9c7b50f65290e35f80a4946f311c0d38c2c91831dcc3c287c88557049c16e40df8cb2037c1558f35146e069c5218cab185a01640cf8c5f016a06ac66688c11936098c7e380271912111c14a8cc900fe11c47c185e90bc6405e2f68cce918302d403e82931182333c2f185e70bd215cc7c1901908ea32242c38cc6918311e44604f63888e3322460c29300fa2302555c231197129561318c9a9487069c32f865b1ec6197c30f86130cba25b44028323063a3f1c5554805900a2afa51bcf35188e0aac06f865f0cb6290c61f901707220e541968a3694873f1c32f865d12da0a241188c44946f19640d081a503a6307c62882fd14aa28dc28a8a42a0ef016c7c3821b1ff2310280bcf3520f6405c83b507b987e311c30f8613183e0c8c17e8a06a02f0aac6218f35188e3cee1b78a669e6b0aac06f80930352310c79d8c3f00b60a5480b836b0bce0bdc0d185730bc630ec11085e9016a3cd280bc2ab01be06a46218f3b01260db480b50758df6086a80bcc3f052a016c32c81a3036230ec8328c51016a3cf4626807f08e23e1279dc2b90cbe19747e39017155708c414442ab81be187c3098abf12da0af415d8abb14ce0aac79d81a715560c748434aab9576186c309865d046a08ec2b58aab0b2e2acc838c5e30b193cee55f861b0cba311c1ae8a07188a08ec19a856b157a168c55542ab83520aaa06fd08301bd0aae62281a3187640c412081ad2102218206fc2ab157e187c30d865d01be311c622823b187a15ac55581fb135a3cec1938a67100b0d7450340df957e187c30981a701be0c745039075210a299a06fc1a7054e2afc30f861b0c26197411a823b064615ac5038aab01be299c1a282c1157a168c55d40df84ca097c0d3835d06e630b464d8c890e7a0a6c17d871f01bd0aae55f861f0c36184c32e908320e2069c84482ab19562014533835d140e0c8c1938231135a31c42b581fb1555201632f865b10090aae32f865b05563d8e5338805833e0e52401cf6305b50aae84481a7157e187c309865b0cba0ab455d82ab06ba281c19182290d350aae15582a904ca097c0d38805100630b464d907b04ce09a46448c7517e6078411f906b04b22f4c608870720da04a43d686a300cd42260d38abf0cbe187c309865b07220c745339087940e42161ae8cb8a0e33114621908320e2311a302c48f0c0941c614b880510062afc132825f1882099c8388c3d178a08c40588c3f03c2096438387050f5a1ef437d87151f0e3fcc1ae85730aee0adc62985e90bbd420e132825f035231046229031034606b483888611876420660f812b178941fe31a85190cdd41f665c907b846208d463a82671955037e0d4826504be326c03e81a7185a32e406f826704d632ac1208bd30356067c6668c5f132e) (q (ReplayFast.packedGroup 6 0x29435d83f50f5a00147f649979f8e3164309865b0c3a0a9414b8ca7192e179c2f185f90b0e152465184cf1f4a327a1fad0c7033e3f1c62c812b015e265a128d0c7033e06a40d380570cb20fd412890950256317462f86ad180a0a7401680c7014a05b435b816f0f761aac0418269218509461fa809d218e06a402b8251000a41b4084829d1fc109461fa809d218e015c32c825102da02ec7cd43f5833e017c0578aff014e0fd462d4251833e017c12890d50352094485090a780ae2632850c29d052632aa128c107218e067c0d581a9034e015c309865b0c3a09441fa8997014a0a7414f8c5f199e179c2f185f90b0e152466584cf198e3e9629a84b71505265e02b8fa48d5b2f9c8358c0487eb056406f819f015e02cc6338be7089a4284632425182de056406f8057014e0fd4128898c87eb029c083809d218e06a402b8083214e1abc356840b0f5a1ef436686b9021e029425a84b7053a0a7c6638ccf0b0e101a083cfc7013a431c0cf81ab0352015c6668c69194a02bc03e829d020e029435b86bb0f761eb437386cd218a0dbc66082351969041e7e381ab194a01f4863819f18d204ac32c90fb19ca3cf42238cdf004a0ea4234847702da335c6748ced02de00cc208844d0bc62ff42fc90a704d232d204ed0c70fda067c0d581a900ae196417b809d192633346348fc7015e04ac6528cc100fa0a741188c7f0062077c4cb80670d3e1eec3a7867f21f6339479e844719be009c1cd83a9045a006c66b8573020e10441fa50fb88de11cc66f8ced21f3161c2f350f799da43ce2d68ce4813b431c3f6819f0352015c32c809d2162322462b812b18f6414482f8c8304be098c1328023004e05b4223816f191e01fc87987bd0d5a020c5f590b5190a0dbc14b8f84a1e71ae437480a506b6070a82fc7ed20a231ec863819f18ae04ac0d48c892162015c03e829d13194146016802f17d641ac604503d80ae00cc20e806898f7196481e409da18e067c32c8fc718f60274238847908d611d47ba904f0bce178c2c38cdb18c633742239023025611242fc8025005a3344657816d083a09a40b790a698f7431c0cf81a900ae31ec3a787bb0d3e417c01890f320a2317a879d05f006231ec3a787bb0d3e3f1c863819f00ae43cc62c9051815e414287ac2a5194d43ce63d87530f5a1aec0cf805700be01f414e90f7014a02bc57f90c3846a316a850c5ad20f631aa82fcc7b0ea61eb435d819f0352015c82f823121e631d462a807d053a43d282fcc7b0ea61eb435d8fc7033e06a464c905f00fa43dc63a505f8352431c7e38c9918f61d543ce86cf0ea61eb435d874f0f761a7c35582f702b2037c0cf81ab034e017c32d865d03c608b411790a1197a01fc2d690ed0bc6161c2f4860908f643dc62f90c3195602bc128905ea1ef015c14e8c5d21eb02bc05250f19f8e196c32e85e90c02161c64f8caf18c6331c14e80b121d30dbc15b50a18356069c32c861b0c26187479e84cf0b16178c32d865d0c12184c32b90a1033e197c32c861b088e1134224848d091e0094146856902da085c0ce80ef09dd31ee17b90c700ae196487490f118ee078c118822d197a15cc79e844719760e6c20b83f298ef015c02f865918f63cf42238c7907360ea425b8c7707e143ce7e38c99046231ba878d0c700ae06a417b90e91f823f1c32c90f31942413c87884469f8319646648f3d088e331c013839b096e3f0411650f380fa43a4863819f00ae196414e899718ca3cf42238c6321e30e6c25b841707e143be25b8a8ca1d33f1c863815901be067c0d4807f21d216b464d8c59054a326411890eb932e31ba874c2f7218e015c87490eb0ae63fec876858718f208c465d50ed990208c466150eb845a179c0f18c80a1d301fc7e390c7033e06a487585e700fe3f1c02b85731ff6161c6638c6321d2327a875cccf18d6329c874c29d132d431e3f6815901be067c0d581a9034e015c6128c21185a30dc7e380af2192309c03e829d014a1adc35d87bb0f5a1a7c3a990c705ee437461985ad0e0630e286ec0570cb23cf42238c31004e0e6c1d4822d185e15cc866c41107e5431e0d381ab186e43240d48c2d0fda30947e38c27053a067c61080af00ae01f405286bd0f3a1cd435d87ad0ea61adc3dd869f0e0630e4334836506de30ac11a8c288e07015c2f385870ae630c420b8702a13b14d424447ed833e06ac0d481a700ae431c84e8c21185a30dc05782a121921fb486680a50d761eb437d90859f0e086c7fc8c268fdb069c0d4909d185a0a840cf8c21015e431c30f861304320c8c02b865f0cb60e54614836f0fda421284ec19f00be437484e90d5815e2bfc62d509da18e067c0d581a700ae196486a82a121c242540958c0518d241ac0638be702da01e40b790e70dfe1df484e50e79f0e086c872cff918b1438602b8fe50efa1bfc10d8015000e3e6a86ed0c7033e06ac02b90d50542438486e8c6902563f943be86ff1f0e086c871cff919493f9602b86a70da23f92870d0d50542431c0cf8057015e029c5f3906b216a301462c8129017a3e1c7cf8108a1bb435415090c700ae43743ce86bd0dfa086c11080110ae602942f390df88f23dd286ed0d5218e069c0d4861f0c26086419190dd21ae437c5064fd99fb2088286fd0c7034e06a430f861304320c8c0cf81ab0c36196c334851d0a2a) (ReplayFast.packedGroup 6 0xac415b80a5043a09942f485cd0122178c5ff425197de32b422b8cb2829b02bc09581c302de071c604865b04a20bdc1b5865f036a0bfc1cc81b1013a015c0a6807b018605cc4cb810b0e2e1c6c23f87ad0efa32d45fe86a30d7e0a54033806f014a00cc23e909b19ad053661e8c5108fe042c05d80bd1806013c174814d0201302632d825105ee0dac32f81b505fe0e6409580af013a015c17c869f0d461eec3d686c90dd61c5c0e381c3132e310c14a82b104ca099c83c499782de06c4061817102e6042c23f8cb517fa306c14a82b104ca3dda23fc6590a261464818889a85ff094417b81b1025602bc04e80571e6a3114660807b01860bfc639803103ba0be434f86a30f761eb433f86c90dd6006c08581c7073612d425b8535197632fc213840085ff0274622807b025602bc02b8275215632640e1847f05361bb4052879d08d611c423a86b1209a32f217cc0571fc9041e04a812b015e027402b810705f2265c17f8c471956030c85290990d9205bc0b987bb20962fcc34f8069211e00c463a42ff820e0be409580af0542438217cc107036a040c04e81b3012a04ac0578057187e322406190a520be42643668beb02de05c43d68c090e663ddc8628c83053a0d82083c1b5020602740d98511012a04ac0578057020e30fc64482ff05f2321c82f8beb217a05bc0b88c091eee431481f9051029a214a81fc09d187e3224641829d04ca3024643807b00ae197c32d865d190a0e5414482e913460b7439387450f9629b47c2903f0cd543161328057216a09e46428c6d052e00c415880672187411438b50bd813a30fc09580af00ae1c8282fc09d187e04ac057805702e61c82828c07b216a423c6418c6d053a077c390817118123ddc13282bf04a6178c3828c950f7a40fc8594721818601ec7cd815c820f06d404e812b015e015c32f865b05fa311c65c8a5500f6030c083816f033241440e183950dd61bb485a87ad0f3a326c34386a30d9a1af414d810b014a12d439080690036102c1f4839b0802331a390c031047631d2083c09d05fa311c03d8a55015e040c02b904b20be332c858802b005a00c40198bf318ea3314048908f04ca11448608cc9052a119c7c24095825602bc081809d00ae0db408382f706d61c8417e8c4700f641448258a5520be332c858802d006200cc5f98c75198a423c22890c119920a54233809500dd42c604e8c47018601ec09580af00ae1964034869f0f7619fc364801b02160e6c25a844719920e7c1d08cc5198e42562118400a0bf412c04e8c47018601ec0da8103036604ac05780570cb24174034869f0f7619fc364801b02160e6c25a84470a5a3324297905ea0bb00b4019905d17e5417e04e8c4700f602bc02b80690d3e1a8c3dd87ad0cfe1bac00d81c5073e42f46624a5583b6078452a504b836a040c04e81b30cb24254665904b198a104466384c320bd425620a90950986331a825c09d188e030c03d81b5020606cc09580af00ae42c408586c90f761aac85e845720962fca85ec17308ae2fca858c659096a417e29d852ca0a3027417b836b05fa311c06181b5020606cc09580af00ae19640b7905f038a1bac3d686a30d9a414408584b50a5a4254857c53b1995425620584150836331c662906d874e100282fc65f036a02740cc82f706d60bf462380c3020606cc09580570cb214bc29684b502161b243dd869f20a2130c6638411082a331422b8ccaa0bb115c6625051825602bc7f6c05700dd3e6e32c86db0db21eb43de86cd0dd2042c0e287ed896a14bc296472186da041c17b836b025606d404e865f19120d7464388670e42027461f88f702e205346044107825602bc081809d00ae041c1288c3f00f6429436486cf0f761e7434f86bd0fda02947cd8c6d1fcb00c40334f9b815e015c033802b005a2fac8478091190a09e482e4819805a3e6a3f6c6590c3e186c309903f18f6325464985e703620c8c64490db100a10e46478f3d0b21094609580af013a265c1288c43103230f413a87ed1881206609580af013a015c0ee90e11fca0a8c3be8c530dfe3fb2128c99704a204ac0578057214a1b243dd869f10322fbc0168066932f04ac057829521c1206602b812b214a1b3c3ce86fd0d921eec34f80af1032438403382a3000e00c44cb8fed843e3e962b985e69f3705cc0414997994e09d46404819825602bc3f6c29b21c10fd62f38cb6820f041c32f81b5013a0664128c0570256094485286c90f761a7c367879d0dfa04ac057805721c2019c14a829b0546001c0188faf043e42d42b985e7194d094609580af013a438414a829b188642d46204107813a05bc0958057187e01ec06190bc813b196430f8613034e06a40d5819f0fda431c04e8107064642c46448c9318ae414482f8c8304be098c1328023004e05b4223816f191e01fc128836f21b6321486b90b50f3a2fac358808284a304ac82890b10386426437690af0f3a3024358906b01062faa083d0c7033e06ac0d481a70cbe196c32e8fc7020e0fd4128847108f211ac23a8f75209e179c2f1858718c6331c66e8cdb0bf2408c2268449072a0a34657848d19a20dbc134841d12e50fd632c86130cb6187403e807900fe31645f68ca1209e3cf422684b7099e15246518535103109460838fc7013a431c0cf81ab0352069c02b825119363164057812b132e)))) (q (q (ReplayFast.packedGroup 6 0x40c04e8c09036607442e64c0985fa0a8402b81a521ce300e37d87ad0e660d823f8c65908e611dc86c45cd86b202740d98cc1196a0e1c4fc4061812a053417d800b05fa040c30f861306b20c8c1bf8057054e02c403087f105fa0dfc1ac865f0cb606941ca83eb0b9a285a3f8c07b054219644ff8a0d0fe2281a030c2a105fa0dfc0e8806087f3434405243a58bce178c2b985e9074a08821bfc2a1013a147c83b86ff0dee1bec3be87bb0f5a1afc35387130e660d943348c530bc617a41bf8c4301620ada1bfc5e3013a015c2fc8c4f016611ac20f80a5000601aa005c09d06fe311c04a8c5f029a040c30f861306460dc438c82fb181232e400583f9199e179c32c861b0c26164479e8cc909fa297a1fcc09d188e01ec52a810300ae1964151847915f643042bb821d0dfe1df435f8757014a0fe40538cc917e613f485a8ae30b5a326a57dc2a300ae02c405286b70d761eec3d687130df60adc10e85e90b8615cc57d400b813a311c03d8a5500ae072c1c390c101620a544cb8ccf08f23e14132825f1936002c1338bf3203631d24cbc2950bce178c2b985e9043a0e9679982b686ff02541b8871905f6053404e81a31876300c1bf829505360a8c62d8c5918d6097c15f85e286ff015c62e837f18b602c41d28c6b0bce178c2b985e9056e1c5c3d686fb043a3fcc872447f84c631621d2c5c101250bee04a809d08fe0dc417d8c47034630ea1b8c1a50362317a17dc103012a11fc38c836d029a187c3098c030646317c60482fb052a0a6c151899721810bee52a807b00ae196417d8ccb016611ac05286b70d721aec3dd87bd0f5a1a7c3ae86fb043a15cc2f38ccf0af6331c79e8cc909fa10f41cd80090603100c205806a85f7317c604830105f629540618057074a087437f877d0eae0fe4664847106e10fe632c8f3d088e331c1cd84b708ea0fe21d2c5730bce15dc667437180f6015c35f868f014a02c482e837100361cf41d183a50f4f1efc3d3861098132954061807b00ae1964604821b0dfe1df435f86d1022212dc6638f3d199211c427e80a5147a02cc28c8ccb0a8628c2604c29505360a8c65589979936265c6674c03829a02540d1836b05ee018414a829b0546316c62c8c6b132f097c15e85e280c3015c061899718ca13f4238807b00be439c37f877d0d7e1a3c36886df014a4294088815f15fe02cc03084b5096e05bc6338c632152109c0ee84010736006a4cbc6591e7a111c6318027096e098c0888c590d9e0a6c7ce8f868e3333340d18c6888ff0db40a680950206027402b861f0c260d6415082fd0646436c402847f0a3e01ec2e68719196a02c450687f18cb21fc411086ff0efa1afc05284390bae33946768f3d20c91c661ac8103013a06cc17e82a100ae283438c877d0dfe08843f8c5730ba6179c6764719818601ec02b86a70da21b7c852815d024a05bc66081d90476150c63f8ce90062107c059806a8b9b0bf415085cc8d93099412945cd834a030c03d80570cb21b2463185cd18ce14ec29684b502221b3c3ce86fd21cd17360d28057016611a42e646c9834a01ec02b86591e7a130c632852d087214ec63380b30b9b029435d87ad0df6439a28fcc51034a30ea23fc80505fa436c150835902060274309861d0a2206cc23f851f0cd2145428e8c53140227f42f384cf07fa150c4fd841f189d147e04e80570fe2173425b851b1896147c05286bb0f5a1bec83b45cd8fe21444081809d00ae1964309861d145e133c79e8c4d08e2147c052902f0d7600543d690748a3f196479e809d0162029c0598c4317ca313c85a8543084e41a424985f918a511fe1ac8103013a14440d981d1a1b6030c03d8a0d0a3e145428e902f140227f40e884d9109a01944fd414d812a040c04e86590c3e184c30e8c3f18ae068c0d283231912324c0a682ff09fa323c79e8c8d099e12dc4fe835d15190bfe32c90db06ba2a6a0a6c09518ae06946498c7b0346322404e8c3f00f6015c32c814d192a178c2f482ff1906098c12f802704ca111c64784fd07d60afc64280b1052e3f521f5c65914bd0bfe04a8c57034a324c081809d187e1964309861d05fe29b452f84fd0a3a323c7c78a5c85ff025462b81a319120a740a68c950bc617a40d28c9318f6072c17f8c85070e321a17fc09d187e01ec02b80b11faa0994134826717d6406c636414d812a315c0d28c930206068c644861f0c260c8c04e8c3f0cb218743348a0d14da2a6c0e784fd10ce323c0828f3d020f133c5464095812a041c0a682ff07d60bdc79a8c8687d70bfc04a8107029a06c46498c7b205240cc04e8c3f025602bc02b90a521321b2436781730f761e745f586e70d7a42d40e380a5190614d414f8c9120f6325217fc107036202540a68c93205204ac05781b50206015c32d865d1ffa024c2f1860904a2019c81e802d1916115c5f542518d3e1a8c3dd87ad0d921bac085847f038d05360d8812b015e015c17f8c09029a1bac37687ad0f3a1a8c36686fb0d7a1c64033812b00ae001408584b5025602bc02b806f081609447d78cb505363fcc25b8573080e32ba128c02d000e000c01580af00ae0a544cb82b7014a08740b785e90b9a178c1f5414d85fe06c409580af00ae071c0e1816f029a1b2436787bb0f3a1a7c38986bd0dfa019c0158003000e00b40198997196a14d41284997852a) (ReplayFast.packedGroup 6 0x172404a81a100c2027402b81d1192a314c6358ced1eea01ec05286b70f761a7c3788301194e098c12f81db03ca0994640803106fe01ac2cd81fe86030274629807b00ae3dd405286b90f7a1c1436c865903c2094c1328f7902ba058400b800509fa339c79e844719c20ea48098cd917fe10442268fab19d507462e480610cb20744649830108e611dc409cfef19c90c061808ca503c20274628807b00ae196405286b90d761ef43d687050ea609642d68ce51e7a111c66f839b075215ec2ead0cd19ad0c0604e8c5100f6015c32c8263004e076c0f2844718fe3394018847306fe02942b9857b0d6e337c3dd830083a3172404a81a1035a015c32f86590cb611e440c839503a2204c03d80a50d761eb43a985d515f6315c6448c8f190a19a46454afb95f6196c32f81ad03420e5432c81db03ba29541318faf0cd231646508c8b86de13f45744afb88f2015c03d80a50d7a1e743bd86bb0f5a1bec35b87bb0e26196c32f81ad03420e541bf821b0af60bdc799866919162bec63284fd05fd3cce2b984791992331c64d8cab09fa098c12f802704ca102415984b50b96149a645c66915f60dbc60182fe95f701ec23c865915d22bec601c4fd1961204e32d865f012a06b40d0839508f2027461f8c471876310c620866906de098c40981db15f5074632d865f012a06b40d08819072a11e404e807d03a230fc6238c3b188607841b78afa903311e42e4809d00ae196440c80df187e300c7e78c4120d202942d68f3d088e1aec8108c4b07360ea43d68c490ea64332601c09d00ae098c85a802703b62f9403c802d014a0dfc35b85730af61eec62583018d3e0c0240cc4790b9202540d081ad00ae01ec05286b70d761af43dd87ad0f3a1a7c3a986fb0ef607442ea881918ae317c6328c59219e19a427e826305f2149c01190e7024a12d417b8122903311e42e4805700f6029435d87ad0ea607442ea86bd0f3a1dec35b87bb0d3e1aac04a81ad18063ccc3348c8b09fa328412f90b504ca20645fc4f3380f6326c12f90b504ca20645f94c8b8b9202540d0861b0c26149c29284b50a6a322c64f8ca3084e32ce2c684069917027432f8659216a09d40cc8933037205cc17c8be8980711e42e4805700f6029435d87ad0ea607442ea86bd0f3a1dec04a81ad0c36184c1f28595180632246478c098cd213f42998524980711e402b807b014a1aec3d686fb0af63ffc359c6591936328433484fd16f5175602b8659086e111c013839b0752098c64e8c830d66413a0e8c4790b92015c03d80a50d761eb437d87530d721ef43ae86d90d6e1eec3558095034206b432c861b0c26074479e84470b2a0e6c2ea83a908f611346018c8b18122fdc0b9904c991701ec6458beb006605cc0424c0980ae15ec7f94c0380ae315c6318c610d6715ec86645d58cb202540d681a108f2015c03d80a50d721ef436c875d03a2111c1cd8f3d0d761eb43a985d518ae319c63184151fed175603080950342196c2a48659035a11e402b807b014a1ae43de86d90eba1af43ce873503a23cf435b87bb0ec61aac2ea866906c62ae455381bb0a6a41342bd8c908bab332c663853509eb105424141d180f611e40a684f5199213f42d681d089eb196433484f51535053632c814c8b9b16b454a45c9812a0684030809d0cb202bc05880a7016630ec6348c6b18b62f9c63390b5089a31640a6cc650b5a13f454a409580c2002c04e8057183e309461b807b029a432404a8c270b9230e4151857706fe02c405390cb18511726005809d183e018461b8095184e309412f90c9029a01ec02b85e70bc615cc17d837f052a0af4614437f9f16087204ac00b00c230dc8648c25029a027460f807b00ae0a6c04a8c390bce178c2b9821d0dfe1df435f80a505f702c40598c290bf230d204ac00b184a0a6c0308c372192027460f807b00ae196404a8c3309fa16b45bf8669185a068c61080af014a1ae43de86d90eba0746221801702ea057a04ac0570cb23cf42238c3107360ea42bd8c2f006610441f9874f0f761d1c1de4061801606bc612814d013a307c03d81b1185a0a840d28c21015e187c309832300ae196430d806106de201417f8c29012a30e42f385e30ae617e410e8591186a1bfc79e877d18661afc23380a4812b053404e8c1f00f60a840578057012a1bfc3be86bf0d4e029421c846d08ee414c619409585423fd2030c00b035e30940a6809d183e01ec0d88c2d0542069461080af00ae1964030821d0ae607442f38c29187215ec6188f3d186611cc05286b70d721eec3de86ab0e0a025461385ad04b107460a6809d183e01ec61080af00ae197c32d82a7072a299c4cb8c390baa2bea0a6c1db03c2098c613406180ae002c0d781b1185a027460f8c25034a3084057806100f60a8432f865b0dfe1bdc3be87bb0d7e1c4c0a690c1072a0adc53385e90b92178c61c414d835e002c0d28c21015e027460f807b184a06c461682a100ae1bfc3be86bf014a1bec3d687330e0e1acc32c861b0c26025461381e106c609642eb8c390bce178c2fc8591186a3cf42338c32812b02740d78c1f00f6069461080af04be42d4132881917c501861508c032109002e30f8613020602540a682fb00160d64191806103a10d9632c86ff0df61df43d686d10e6604441b285190a3a0fac0e98a3083a30bf41bf82a106b2)) (q (ReplayFast.packedGroup 6 0x6840d28c3919da030c7ba80a50d721aec3de87ad0db21d4c0b184fd19ce3cf42238ce107360ea425b83f108223362083c057013a002c030800d1f8e07442e88fcf0cb21bc408385ad0fe2029435d87ad0ea62aac4028c3b0a3e31340d08f3d088e307c625839b075212dc84583f095571fc402b86590cd2174c2ea81a518ca3cf42238c6307360ea41f9841118c1175602b865919ca3cf42238cdf07360ea42ea47f18cb21fc423c8aaa900b196454d8061013a002c7e38fcf00ae029435c86bb0d7a1ef43d6879d0db21d4c39a836705ee3df40d088051f03030c285815c9efb3f1c32f865d18ba08c462a828904ce25c2402c00b21ba30ca083cfcf0cb2184c30e8c5918823fac0d081a5014a309c65286b90d7a19a43de879d0db21dec3818ca1209e3cf425b81068e0719a406184fd02be143429246f19f9e196406f880505ee1bc462c8feb034206946138ca5018640bc33484b716fe13f482746f18cb22afc33486f10e061c143de86b9014a1fc4555c477034a204a461cf3d19c91c0e32d865d04ae0ab43008aba8de31964342c4f9152917467e38fcf0b8f0dc462f8c47199e326c66681a1103230b405280c30d721ef43ae86851032029435d87ad0ea619646648fc11e7a0bdc66384b7205d09560058fc7193602747e780570cb200c40ef801b04aa0e6c2d68f6280c3002c03085e3001a1bc42e3836f202d171e030800b0bc6003432d865f036a0e5437887031f8e074404e8fcf00ae196432e85d10b8e094452f8a67051a3e147be843919d6113467345c7813a002c7e38fcf00ae171a2e8c09d00163f1c7e78057199e171e7c285c70ba22c0a381c2ad14ce0ab42f1800b1f8e29b42e28ca704ce43b2378c65b0cbe06d400580610bc600341ca86f114d23f1c1b7907d19351bc60058fc700c2178c00681d10cb6197c0da8395013a1974534836f0de2311c040817303320a3446146f186de333c378846d08e611dc81546f1813a002c7e38fcf00ae3e0a030c65b0cba018430042b7a01633842378ce6856b33340d78c2c80c3018404e800b1f8e3f3c02b865b0cba179c2c38609056a0adc149826704d21c0c55581b117fa1bc4226869f19ca1eec87d8c7b8d6e0292381c00b0e0606bc63f823119812aae15a82b704d2196c32e800b0c12179c2c386f1056a0adc13482930cb6197400586090bce17a40da809d1f8e3f3c02b869f0d461eec3d686b70e2e029487890e908de2fcc45fc44d19911c0e0958c23046230aa378c05700de40f420b8cd108ae2fda15bc00b0bce161c03085e91f8e017c65281b1035e074464d8c2721d2430c83042b58cb6197400586090bce161c03085e9013a3f1c7e780570cbe1bc4146844d056a329464f8ca1036211bc0e88f82856b196c32e800b0c12197c7e386f1051a113403085e905260adc0d882b4856f002c2f38587013a3f1c7e7805719be33942378f82856b0a4c32d865d0016182432f8fc70de20a3422685e70b0e01842f481b5013a3f3c02b8659072a0adc1b78fd5056a297c53387170e2a10e43d687bd19b61a8c382841704a6001c03546f1801601842f481b51f8e197c32d82b9072a074412882b78016179c2c38057199a331c0d78417185a0acc095871b00de1df4353425186de2582030c1b500163f1c04e865f0cb61974030846b08f211c423a8c8b1eea413c2f385870c12336c2268449204612340cc828d19a205cc134841d117d01862f4865b0cba180404e800b1f8e3f3c02b806103a2029404a86b70f761c4c8748aaa83a3428414b8c9a812b02947c186b70f761c4c8748c9b04ce31d2030c00b0bce161c04e8fc71f9e015c0308fb706da025414982b7014902560058fb706da06b47e3805700be309c7f4812b04a24182030c00b035a06d47e3865f0cb60e641b582f700c20a4c64c4061813a002c7e38fcf00ae029435b86bb0f761eb434f87530d9a1c0c09590a51889002e04e805700c202540d681a103a2178c2f486f1001630fc62b8c89192631ec03d80af014a1adc3dd87131f0243a46424f81812a06840058c57015e027461f807b0de2015c0308c9318f6029435b87bb0ec607442f185e90bf2324452ac535083e1222005c6f103a2179c2b980950342018404e8057001629546288c6900f602bc7c58f8f196a0dbc4cb81db03c23e027c7c5e30bce196430d86130bf216446748f3d08ce33927c5c0a50d761eb437d837f1fe6438a7c0c2631949295637881d10bce15cc04a81a1013a015c32c8a55187602bc6458f3304c6009c0ed844706fe01fc6264f339f9e31040f0837e9917196423884751fcd295637881d10bce15cc2f180950342015c32c807b14aa11fc57d837f08e211d486c4afb816202cc62d85f918cd11fe0ed81e108fd295603d800b0de207442f385730bc6015c32c861b0c2602bc2c883e51e7a29540ed801503c2098c827847109fa029435c87bd0db2058a52ac5e906fe087423584710dee338c3dd85f90e2643a46584a37814a0dbc15bcf81056d002e37881d10bce15cc04a81a1035a01840058057146e317c52a8ccd00f602bc1bf88198cb211c423a8cc91e7a331a378c1d10bc602540d686f105420a5414d8c9b0b9232aa378c1d10bc602540d68c89053a0a5c6418c850b930af412f41d1812a06b40e8830186020a8c1528c88860332541508cce83a3) (q (ReplayFast.packedGroup 6 0x15c09587209f3b0034005805719da06940d78c6b187204ac22b87209ec70f9432c86130c3a14447b181a1099e3e2c3348c3919ce12dc27e8a809f171874288861307ca133c32c8a9b151a13f425b8c329efb002c7e3809d1eeb037c8348c529ec73d8c22b8f7502e605346354f7597f22ffc27e84438b5a110a7b1c65f02c213f4673866911ee115c0cc4f218c360f943a7861d077202740058fc71f9e1a2402b806117e2029435e879d0ef6329c6208ca1183e115c6684c0998fa30246524c7d813a002c7e38c4100ae31f2668c00b1f8e316404e8c4100ae197c5f6819902e624cc6528c7d835e175461349338cb219a427e8932983f06840d28c27194a12dc33484fd0a4d2fc614e90f48e9f1a24030809d00163f1c7e780570cb2111c224844d0e9e329c64e82a515572014052474f87361a24030809d00163f1c7e78057053a02943a7880519b231245fa8669005a2aac80981a118c12aae28883e50c26187426790ef185d201635b87bb0d3e015c402474f813a002c7e38fcf0d12015c14e80a50d6e1eec34f874f034a335c402c0330fe31044035474f813a002c7e38fcf0d12015c14e80a50d6e1eec3a3874f18c200cc20883bc8e9f0a74344809d00163f1c7e780570e9e06bc6288cd70fe22ff23a7c29d06b21a2404e800b1f8e3f3c02b81b30e9e30bc5f18c1f0fe300cc809474f813a002c7e38fcf0d12015c14e80a50d6e1eec34f800d02561c846248033082201a2390c72102e608d45f8468980c20f9404e805708ee11d423482b718a633b4675844d034a06bc5ff8c6b187205cc2eac12b0e4101861f2800d013a015c02f86590c3619742f185f900c211d4237846919d2313c67181a5035e105c2238c67186a0ea409584350ad23354232872114ea05bc2b2908f18f90186030800d0bc617e42f485e70ae602740058fc71f9e015c32c84170d121d3c2ea87f107ee0fcc25b839b0742111c61981a118c91fc67e787530f5a1aec052829d090a328a2eac05700163f1c04e8fcf0bce15cc03084170d1200342f185f90bd21fc40d28ca50baa33a23f8c74f00ae002c7e3809d1f9e179c2b98061082e1a2400685e30bf217a462c8c670bab0a7424480a50a5e1b043ac85d48e9f015c0058fc7013a3f3c2f3857300c2105c34485e30bd219643f8874f091214bc2ea87530eaa1eb43ce86bb0d9e029414e8c41194a06bc2968c27096a04ac061810a8bab015c32c83f707e612d41d0852d0ba91d3e20b8061001a178c2fc85e70ae602740058fc71f9e1d3a3f8c05700163f1c04e8fcf0bce15cc03084170d1200342f185f90bd242743a7cca3053a171a344c6590ece1dac3d687390ea61b041f980a507360e8414e844719410186006800b013a01846238fbf1889018600685e30bf217a42f3857300ae105c03086850d12317c66581a1185a12dc79083f68e331eec3b184848d1300340058fbf03463172342c3710e31018620b800d0bc617e42f485e70ae6015c32c80610a2206c415a8ccb0256030c34283f30e9e1d543dd879d0ec61b3c24487ed02151a16004801921610186006800b00c233347df8cc080c3105c00685e30bf217a42f3857300ae1a240d6868501860182344c659199614d424487670f5a1d4c1f9839b07423d8a342c1b5001a002c04e81b31f7e30aa1fad0450ecd018602b812b0d090036005809d00ae018462183f51956068c0d681b1001a316c6148cb50bce43e409580c30ae632bc20b84750d0b12dc0858f2f07ed0fd60058061013a310c32f865b0cba0fd47f88cb70bc643e43048caf082e11d42378cb5196206942268c5b091a06645f7817311c90fd60058fc700c2325c04e8c430cb20fd46578f3d196243e465b85d18b5a1a1228fc29d002e00640b1843b04b10fd604e800b1f8e3f3c0308c97053a015c05286bb0f5a1d4c32c841707ea0fcc1cd83a121710fd62b9857507e9041e25b86691519018604e800b1f8e3f3c32d865d020e179c2f185730b0e17a4304847b0a3e0a5c03081a1034a174434484170b8d1a2604e800b1f8e3f3c14b8057014a1ae43de86d91896337c64f8c310186058c7c184fd04d2408c66d45d18cb61974304847b00163f1c32f85d119be327c2388cdb20461134224848d04d20a34668841d12c5174632d865d0c12002c7e3865f08ea11bc6528ce5082e11342468bfd051a1742030c51f052e196c08385e30cba002c30485e70b0e15cc030809d1f8e3f3c32f8c5918c6105c2e3846f18ca1134246828d17ce174613489628b8f015c344451f820e002c2f385870ae6018404e8fc71f9e015c1b8851f18b2317c6318c69052606b420b84751842029425b90b68a3f01841b881070016179c2c38573013a3f1c7e780570342068c61681d1198e333420b84b708ea1a541fb410780c202740058fc71f9e015c00681d10b8e041c0058fc7001a0744030809d1f9e015c32f865b0ba21bc4052851f0d7631641ca87ad14da299c3a985ad15551bc623987f08a3f0694030800b001a3f1c0e881070ba202747e78057014a1adc3dd87130de219a46528cc10462147c63f46f1813a002c7e38fcf001a074402b80a50d7a1e7439a810706c5174604e800b1f8e3f3c02b8c6b194e06946768f75014a1adc3dd871321da147e13382b0820f002c7e3800d03a2018404e8fcf00ae19640838c5318d6) (ReplayFast.packedGroup 6 0x1a160b7800b1f8e018405081ad04aa0a7404e8fcf00ae196405286b70d721af43dd87bd0f3a1d8c3828735056a1a1466f8ced04af31a479e817102e6339460d8bfd0b5a3ddc13282568d0b095414e865909fa10fc33483630d0a318c79e814c8d0b05c40db8867028a04f4607443f8cb23dca15ac061001a002c2f190f90bd217e466f8c6314aa337212ac659198e333479e84fd1991028682784fd1949018604e800b1f8e3f3c02b80610d1202846298c4117d20a7c05240a1814201840058fc70cb2095454a82b50362326c667872106e316b466442b58cb21a1412a8a9515360ad403083e5013a186c30981b30e5e174c2c58a9284ab0ad4050805704aa10fc0d883710baa30b221fc685056a1a24030809d00163f1c7e7805703661cbc21f80a5053e26540618c26887f0954342874e84ab1a1415a868900c2056c12a81b1132a10fa342c2b5014201841f2800b1f8e1964309861d036a068c0d286851936333c3908c2d099e12dc66485ad09fa2d124cac00b1f8e027402b865903661cbc14f8c59184e329425b84fd19b2328436784470f3a0e6c1d4875507e2104464e474f8d761eb436686b70f761b9c15a800d0016027402b81b31f7e31743a788058256070c7de90a48e9f0ad432c8c3709fa30cc2238805075230ba15ac0a10d12018404e800b1f8e3f3c02b8103035a0ad464d8ccf053e029435c87bd0eba1c844ca8cc88e4302740058fc71f9e1a2402b80a100c2333c64d829f014a196422388050752331221fc255035a00340058fbf0d1202747e38fcf00ae029435d87ad0d9a31746158cd9096e330212ac16f01421a24030800d013a002c7e38fcf00ae326c6678c5f053e05c40b980a518222fcc35c908f1eee1ef463a82650d061c1412a40a18d120184006809d00163f1c7e7805717e2029435c87bd0db21c145f4874f03420694050815d1826005405f80c304a63004132822f1f96308c1358be2814305bc04e800b1f8e3f3c344805700c22fc40528be90e9e06940d080a10d761eb43a986b90f7a1c1436c800d182610fc5fa822f0e423074132825318ee077c6114c1d8cb219740488021009a111c22e47218c3a184c1f284cf0e422ffc0838be297eb187430983e5099e02040bb8721183a041c600443f801602747e38fcf001a1a240308bf100ae02945f4874f03420694609843f01421aec3d687530d721ef438286590cba08bc6378f2118ee09947bb8bf50fe2118263bc09d00163f1c7e7825304ae077c6408c7f0b5a31da637c00b00c202747e38fcf0d122fc4016843f014231bc20a84b119a931be04e800b1f8e3f3c344805700c22fc460fc0a50d6e1eec34f806a9827187430983e5099e329c613810719492fa6030809d0cb23df42238805075231223a7cc130e9e02740058fc71f9e1a2402b806117e2029435c87bd0e0a1b640ae801504a609945f44c138e9e028404e800b1f8e3f3c344805700c22fc405286b70f761d8c6518c59082a31f4652853509051d3e04e800b1f8e3f3c344805700c22fc405286b90f7a1c1436c816f0a161d3c82c8aab087e058c00a80bf04a6304c1328c09809a0242555cc5902e2302a3a7c50b02de028404e800b1f8e3f3c344805700c22fc405286b90f7a1c1436c800d18de1d3c0b18c1f002a3024129826501222aac20a8bfa98df05bc050809d00163f1c7e7868900ae01845f880a50d6e1eec3b1869f001a328c62c841502e62fb48478c6f0062120c0dc80689e43309c5f18c231eee1b260ef86c899b3015c095810a983f05cc62c8c5503be09ac1294c0980163f1c0308bf10d1202747e78051009210fc5fa47f18752111a3a7c22f0015028604e800b1f8e3f3c344805700c22fc405286bd0f3a1dec3a78f7d0142329c6508c1f18b2334460486b70f761a7c006800b1f8e015c0b7908f18de00c422b87f119390286030809d00163f1c7e7868900ae2fc405286b90f7a1c1466c825304ca028266cc061013a002c7e38fcf0d12015c5f880a50d6e1eec34f8007082e01aa050c0a100c21d3c7be8be9882e2aae04e800b1f8e3f3c344805700c22fc405286b90f7a1b6435b87bb0d3e0034117806b000a00b4018815d18aa3dfc5f4443f80ae2aaa050c0610e9e3df404e800b1f8e3f3c344805717e2029435d87ad0ea61ae43de875d034206940508cd919ae33b4672839f087d336602b8f8b0cd233646738c3908220e7c25b83f0814306940d080610e9e3df404e800b1f8e3f3c344805717e2029435c87bd0db21a0c050802b00a2014c02687211f1619a46738c3919020e8406181df00351c8661b8c1b17fa030c0bb815c814306940d080610e9e3df404e800b1f8e3f3c344805717e2029435c87bd0eba1c1436c80a103b6096487b8f631f160e8479040a1834a0684030874f1efa1c8404e800b1f8e3f3c344805717e2029435c87bd0db200a405d816301423e2c27e8f218cd2339a050c0610e9e3df404e800b1f8e3f3c344805717e2029435c87bd0eba3e740508ce48e4301843a78f7d013a002c7e38fcf0d12015c5f880a50d721ef43ae86d907ca186c30e839b07723c847b18f9d0e4206840d28c370186057428581628e43196439081af0ba23392390c09d06b219640d987210ba230ca390c09d00163f1c7e78057014a1ae43de875d08ae1c84632843f8b5a10fa390c00d0016))))) (q (q (q (ReplayFast.packedGroup 6 0x1074669413780de01840d2800b001a02c405380b3020e1cd47e380a109fa16b466f800d0166069467480a717fa109c53c8457083a335a083c5e321f2053466e406f80c206940d181a1001a02cc053800b1f8e1964309861d07ca133c09b806f04ae0ad454a8a81153610fc2d6866905f6041c61b443f99da12dc61c42b58c3a184c1f284cf0cb233346168ccf19962fcc25b844d06e22d1212bc61d0c260f9426786591936309c6528ca7096e19a45a5406f826e187403081a50c2606841f284cf0346003405980a70162095c15a810705f613f40378cb4820f3e4c0838bfd089a33a217dcce719ca19a47c5406f80163f1c00680a7016601840d2815b0342095c0618137012e02747e783a109fa33b42d6806f045e31fa15acccd19962fcc27e88be84af230c5f1844d1869056e6528bed194613f42268ca0826f187403081a50c2606841f284cf001a02cc05886590bc60bec09b82570bf2056c65a42578cb233a40adc4b7150104de00680b10bc601840d280a7026e05362fc8bef196a1134601413780c2068400685e305f618740d2861307ca133c05980a700be33a45fd84fd096e105c6718a6f08a210d2030c00d015e029c5f380b318ce11346328061073e115c6304061801a02bc0538be70166319c2268c6500163f1c62c806118d616b40588c5b012e02747e7814d18d206bc61080c300de08bc62a406f80ae00c40ef908904b1018600680af15f6178a006c00b013a1964030800d18963cf487c8f7c801b0184006809d00163f1c7e7805702b601bc0d081a3034a1d3c34480a50d721af43de879d0db21c143ae877b026e43e432c81371e7a095c15a8363888230e212bcc9b209e309c6528703194d04de2208c3080df056c030809d00163f1c7e780570cb204dc0d881af0e9e01bc12b87211e7a058436c87bd0d7202944028a9b152a17542eb8c6a84af01bc09b81af02b6018404e800b1f8e3f3c02b865902de095c1b184431e7a20140618a9b152a058c2eb86db18d610fc3d6817308ce1a1c5ff8ceb1f8643b2221cce118c60adc236817320450d8e0b7825700de002c030813703621d3c0d7815b001a02747e38fcf00ae196405286b90f7a1b64382875d0d0a0d8c79e82b5856a11060618162856b30b4619851f0885095e037800b00c204dc0d8874f035e3f1c351825680df002c030813703621d3c0d790f900de1c8209bc00b1f8e04dc15a80610e9e1cbc14f800d1f7e326209bc2b500160034030868902b602747e38fcf00ae029409b8fbf035a1cbc04e800b1f8e3f3c02b80a50d721ef43ae815b0cb211043608f3d0de2005c061844318651bc6360844118ba196479e809d00163f1c7e78057014a1aec3d686cd0d721ef43ae86b70f761a7c0ad8c2b19b204ac25a86f1088632f2378c05707360024200840b00d11b060308cba8883002c7e38c98826f1af43ce877b0d721ef43ae87050db23f3c0d981610cb204dc34286c1198e3cf466485ad08811b0632c836315362a5479e866921e51a166358f7904ca058c00a8252826f196464d8c591556329465386690a4a06ec0dc8ae9026e226a15ac00b001a0184344809d1f8e3f3c02b82b50d0a1dac0d687390e9e1b04052415b80c2003404e800b1f8e3f3c02b865902b606840d181a50e9e1a2405286b90f7a1b643788f3d1f02230e61b84fd18651cd667684fd087d1bc611a8cba82b70184005865902b606c40d7850b0e9e1cd43908f3d21f220142ea86f0900b30e42398c328bab015c2ea4721835e018404e800b1f8e3f3c02b8c6318621c84061812b1f351d3e3a7829d053e331c87c8cce8e9f3f1c64d8c9f21f22fc239ac50b02b606bc030809d00163f1c7e780570cb2029435c87bd0db21c143908f3d21f21cd40ae8015018609647e88c388e6b002c7e38c7d18b11c8661880c302b91bc63788c6a8d931eb434346a3a09e11cc653406f80c2003404e800b1f8e3f3c02b85e321f217e46318c31193e337420f812b06c61c1c3d6806e86c705bc631817102e630545fb908f1eee1b2463c4257813a002c7e38fcf00c2003464d904f18b2309c6538cd1211e43aa0adc061001a02740058fc71f9e015c050868906c606cc342872f053e029435b86bb0f761eb437386cd02b6095c61b880518d1095e0ad800b1f8e0184050809d06c606cc342872f053e00343448fcf0cb213f43518f3d18ca095c61946a380c202740058fc71f9e318c618825782563e8a0adc09d00163f1c7e7800d00c21a2402b80a106c606cc342872f053e029435c87bd0e0a19640b7815b04ae337a0adc16f013a002c7e38fcf001a0184344805701420d8c0d986850e5e0a7c05286bb0f5a1b343a986b90f7a1c1432c84fd02b63cf46328c3302e205cc60b8bf9211e3ddc1328c7682b713f40ad865b18c630c466d8cd902e6408c289851d08f615245534685801a002c04e81b31f7e018487c8cba80df1a8c03743638016003403086891f8e028404e8fcf00ae19640d68255053a029434286b70d721eec3de87630db21c1415a815d000a0054129825904ca0d8c66f8ced1e7a43ca1b1c09d00163f1c7e78057014a1afc3be879f0d7a1e7439a86b70f761a7c030800d0c36197427e843f0cd20d8c1b682c3045e17a4035856b0bb6166c55846898cb21a2486f8cdf21f6230a344c5e321f217e466f846b19b9) (ReplayFast.packedGroup 6 0x17240f088130446339437f86fb034a1df43d68c650da21b7c399810902ba06dc1b045c98b923282409c2fd01860a8402d865903c227fc50682230a3a33ac37f46c199c60f940d081af18ca32bc6728813014a1adc3dd8763213a102c20c8cd305f70e9c26484008143178c2e4861f0c26028419185e70ae6178c83d824f00f630bc17d81a51ec610fc3608c251922315c02c80c308ce02dc05286b90f7a1b640ae816f0d930af460e46c1834a002c36082fd19ba2f0a360c1e100b6179c2b9907b0cb2197450389ff0446117421c86ff074e01343be86bf014a327421280770d67135c200443f834a01ec6518c591906309c23380b7062f016c17e8aaa85f7187c30980a1064641ec005865d03663d8c17d83eb17fe3c7217dc5e320f6072c15f8c1c8143178c2e481af20f6068412783e500f630bc17d80a106c610fc64981e1062d10fe0d0865f0cb613f41f5824107250c5e02d81af0342179c2b9907b1f1e31a46638ce88143196c2a4865919463164050831719490d8e32d85490016196478e8bdd17b62f1c18bc535151d0bee0d7907b0cb606842a4861f0c26048418d824100163c745598bdc849f093c12ac00b19a1093e30990650c36165430f824f191e339c81388c320ca339c0d78ce50cd20952127d0650602184c30d8595056e400403d861f17ea0c8c18b81a5087e0bec1278275216a097c131826503b60d8c3598c8d184a315c45f8c6d0742030c0b980370152006c36480828d670bf46188c2117c615ec054837e86c7281480e857714090bee309861b0b2a1b0417d8c8d190616b41b1443f8c26186c2ca8c951872338417e857914090c5e30f861317ea0c8c83283170d6610fc12f4bf58c26419432f861f0cb606840d78bf504820c6c1c98c7d07d5230e1918c3305fa2812360c6c1186d1bc600586f117991ace3598ca4887f10fc4618f72887f184c30d85950cb210fc64a8c8d192613f42ba8a34887f187430984cf0cb213e451a8a230aee10fc6704bf58c26186c2ca800b0cb22f2c5ef8bd71e3a2fd45ee4f7385760faa364c6c90d5d3d8e32e84609e4340440434ceb8efa1b440884cdd848230aa1c3c8c30b9a0fac5a283871985230e27e88c305fa324a668ccd117a5335e46a835d11c50bee17e8c311872312c17d46f180162f2c5e186f117bd335632c8ca5014228f63348a3c986f196430d8613193e165461b84f9146933461208cb8982b19742308bff88ba01047924bf98c3e184c191800b0cb22f2c5e18bd31e3a2fe255fc17317fd2a4e676865b18290c5e54985ad157e19a418b4a938c26186c2ca8ce119da13f45494c158a92305467547218b5a1c82667c4f90b99305632c8b45151e14d46354a938cb22d1460a8a92998f02dc1bf4caf99c602dc6324c9d80162f1c05b8bda8d67329c30d8613193e165461b86b2985f30bc14e829b191130be6178c9a98fb13f46604c7784a600540f08163191e13f46494c6fa0e2177a363c79d0d8d312e6258c3898cf32c464b85ad196d074685081d1192d318e37e8f86986b184c30d83e50b2a329461b8c34989716b46134c37994e15ec6414c35994e320c613866905fa294a617c2a119051c6605287190d6d306e7d6869e982f1d143a18378982b15e464a4c1386de297a608c26912c90fae17f83ea981f0dbc1f54c0386660c6a600cff1196d2fee33486010bda2e0a5fcc2fd13fd2fde12f8c9a97eb19a42bd8b7a97e7196c32e905a97e319645c18b7d0ba62de25f4c6090bbd2d1632c866915352bee052875d0d71173632c8cdf194a33b479e85cd19c92aee84b81c69567196454d8a8f0a322a02555cfd9014924ce0b9893294ab1d443aec7bd0eb9204e32c846b08ce204a4cac057014a1adc3dd869f00d6001c1bf48bf990642d45f54805a16a11823bcc0a51fb6042a3a7c5e9157e172c38147218e062afc2e58aba8e07403455a46f185fa1b062d68a068d47106c241468986b2197c32d8caf034a318c1ca8f3a8d0b123c304437180f60dc22ebc36f11f117560ed837e8a4f12d4817451f85fa4382221c443001a327a221c3e508de00346504441852e0a84642437181860bf481743638aea2aca18bcc9319da186c3098cdf0b2a0bee2bd8ab2856b1cbc6674257805a021a12acce70c36184c2ca9027157104de5fc828d020f09a4128409d84ce0ae2037c3170b21018632c8446801b186c3098fc720c5002e04e800d0162029c059800b18862f94627844d20f63df2005c00d0166029c058800b0cb201840d2806f2046041c09b825504ae33942e68cec84af0954083800d014e02cc037902300c2068c32c8a951536095c334837084af041c32c8a9b0016003405880b300de04dc0308ceb04ae2a0428c8543151d095e04e800b1f8e3f3c08380610342003405880b300de04dc1b186db0f5a1b3461c80c319d6338402b8659096a042c213806514e10956005800d016202cc0378137020e01840d281a31f8e196464d8c9f194a329c651866904aa109c58a8401074e107464e42558016003405880b300de04dc7e38ca700c2068c64d81a5194a19a40d08c270186328c64f81070132015c32c84b50a4e109c3bc8b150f5a0194366810a826f178c87c8caf0bf23372083c06f00c20694005800d0162029c05981070e6a068c12a9023026e33943348bf919c6336c2138a7f08ae)) (q (ReplayFast.packedGroup 6 0xbfe51a8a390b2e28ca12cc26712c9045e08380a10cbe187c309865b072a045c6478cb118ca0dbc17f8ce5035e0c8c26d8c32822f028408b81af0c3e184c191865b0cbe0e5412c425598ce42ea08bc65b0cbe02841ca8107001609545e78c8518b6300465b8cb500b6045a17fcce70cd229b212cc4f907d50956050810704aa196c32c865d18d631a427e8bfa84ab196c32f83950cb20dbc12a84f915c62ba42e28fdd15c9095667684fd181d094e02d821c82b7197c32e8fb104bd045e220807b0cb2187c30984fd0cd209541f58ae90646050444d81c1037a149405290810ef504360058bdf179a2f1c2d68f3a820f1974050810704c604340ed801f0882187c309865b0342179c2f183230ae6094c0d281a100162f2c78e8bdd1786016c17f821d01860bf41b2410d820e098c0ed80a1021a056c647410d8cb6028432e810704be098c0ed802704ca186c30985e70bc6045c0d7810d04b218242c884c31e2d09660058bcb178e2bfc02d836f132d04362b981db004e007c220800b0c36184c32d865d179e321461490c100b6030c11186090b221bfc2148f170efa01dc25a86d1024a043208bc65b0cbe0e54013801f088201ec30d86130cba06cc1b082590c1216442148f17022e01da12cc00b17ba11c412c4361804e002c30d86130cb619745e78cb509fa18242c883eb02423c5a12cc00b17962f1c57f805b06de3e12083c0a10c3e184c2f38573020e323c6508259034206941918c331026339212ccca103c2056e02d8cb118ca0dbc05a8996820f178c050865b0cba041c0d081a502b62fe402082539e5218220adc0a102b60d843648f6282b7197c32e828d0c3e184c191800b0cb22f3464b8c83194a309c27e82fd04aa256c11f902c820f178c2f485e70ae60284220807b0cbe187c30d86130cb619741ca815b035e0c8c1f58107074a173402086090b2210a403b81250d7a094c62b901f184a0dbc874805914ce1c6c21c8f8884a701ec02d81e11fe61bfc37d877d0f5a1afc383825904a610e413280a5201e02d40b790bf18411af62208c851852430402d8ff31f3e42922e6c00b17962f3c5e38bc306de136e17e89f8874b06bc1d241078cb6197c05083950c3e184c2f385e302b606bc19183eb0ae6110403d865d051a06641d284db0b9a315c0838bea8b9b016c7f981e100b61bfc37d877d0f5a1afc383825904a610e413490570149136e30f86130646321462d90c10b9a2fba1d2c441192e320c62c8c2700b60dbc05a82fd07490e1e32f865d051a002c5e686bd179d056e32d865f01420e5432e8387087e18240ad86c1192613f426d4137994232c432f865d026d1b660a384b286c30284220807b0cbe196432e828d0db20d8413480ab12ca1f844b684fd0872324c05281e10e111b6600586591e3a30445df46c98cb20694005865f0cba2f3c65a84fd04aa08fc1448c7112ca09ac7cc8bee8d7b002c5e38107177d1ae635e80a482b7016c32d865f01420e54220807b070e10fc0ad86c109b613f4634836f016a299c21c80a50d721ef436c870518ee099c63f823f1981136e020865b0cbe0e5432c861f0c36184c32e825507d6297c191836f028210bc11f856f18c2136c62a46c18082196430f861b0c26197465a84fd04aa0fac1918141085e08fc656856f18e2136e2b28a9082b7020432d865f072a11ec64b8c5902b6303a21fc65f0cba0a340cc843f09b61b0427e8c69020e2ff2360c65914be25941b7826917cd136e32c8c5b17de32d40b984fd11d110fe32c8c9717da3164652817306de13f447e4387801619645e78bc71e3a304a1b0c65f0cba0a3432c8bef17fa13f44b2902d047e095632f861f0c26196c18d839107d5093e26d84d900ed028600580a1188e31345e28c3f00fe016c150824f1eea314c13a90b504be098c2398c3d17ca099400f80371e4202b40548c4f1e5230ea127cc3f0542016c626807f20f6179c627857308ce095485a826317ca076c1274255989a41ec62784670bce15cc8328c3f00162f1430f861b0c3a095405680b717ca30ec020836103420e1a12ac2a100b63cca050c0a104a90e1e0e4818d00ee08f406a83fb03ea00a21b0c5e320f61b22127c0ad06fd0286050800b17b2090465e40a181420c04127861b0c260e1c0d2836104ea42d41318027087e1b0403d800b17962f7c5e38bc9177e016c23980370152404a21fc361216a3d8a1b0c3870c3e184c1b0832301420c04127861b0de210fc214858d0e67130c20347218b5a42ea2e6c17311a910fe378861b0c26196c32e85ff0b1a10fc390861b0c26163432d865d0bfe325461c82fd140a282422e859f084a27ea21fcca7190615dc21f43878c3e184c1b083230142093c1f2861b03660e1c85a8263004e3d8c2e686c18b1a3c622e6c00b0cb22f2c5e18bdf1e3a2f7417e8a3c870f17341c387328b9b329c6418c2705fa33521b0c0a1049e0f940d081af06c21724214813f0d82007c02082630b991b0630d861300ee045c65945cd8cb21b0439a85cd168a23a455f8c6a8e6b13f439a8c6917fa16b40b988f08e67196450389ff0b5a1cd2360cca717da31644998ca48b93002c5ef8f1d168a2f721b0c1af0342028412783e50cba201466784fd168a2a4a050c24f00f6187c309907b0bce178c2b985e90142323c02d82a10d820c8c61980c305fa) (q (ReplayFast.packedGroup 6 0x69c086865902da411c0d580250d9e3c643ce8c63029d094679381b38086197c32c9082829f30d464f414d801a041c83d8241047a31bc15e825f027f197c32d8393001a069c30f8613064630bc65e861b0c3e07d41f581a7021a056406f865d00fe10e421d8c99185604dc230845d20d6010464381e11f0e1bfc3be86bf0d1e04fc0928077078a00a405d801b029a301401d8c54829b41bc65f413f8d7e1b440528109017a301405b8c18826f0bf4643410d80b2016c612410782b2037c0d3800b17962f645e38bc300b60a8403f82fd012a2f7c23985ad179a097c13a90b504ca2f245df80a9014300dc790409580fe016c005907b17b6327423380a50d761eb437d8fa50446076c0f0826317990036005800d012a2f1411c8c44812b02540068fc70cbe19740508107021a08e41198289197a069432c8ca9198213f44b2826718e5043608380a1012a00347e3800b021a04dc1188bd0826f002c5e7865f0cb219745e4828904b104360058f22820f00347e3800b179a08e464c40a1801a08dc005823517a1025604a800d00162f4c11c8cb8812b196c32f80a1072a00347e3800b0cba02545ec8cb118ca04dc1b78a6d14ce041c67385c50c0229a2083c0411f8e197c32e8bf30bc60d8c1198288812b196c32f80a1072a00347e3861f0c261974083810d05fe02540a68429047208cc144814f201e04fc18e82550e4231ac1288c80829f3f1c32e83a508c61c841148f1a829b0034050865b0cbe0e5408382ff0866197c00680a11f8e074432d8395020e043404a81b3056e053432e82330512053c807425184ce09421c3c11301a905367e38fcf0c36184c11c82330b160e1c0a683a58cbe19741468cb718d640b412840958cb6197c1ca8fc703a23f3c32e8c97194e316423980b506de08cc30085ed1022025217fc00d0142196c32f8395020e3f1c119865f0cba0a240d98f630cba403c22e83d10cbe053e0cb814b00ed053617f85ad0e9d043600680a10cb6197c1ca81071f8e07447e7865d21f204342f185e70bd205340a781b3045208e411983eb05120e1c1d2836305ff0bfc21f8c5b01562f9a21fc0b501522fba1b1c48d06c601da1d2c46f08721a221c3c05d19750d8e32f900f0296065a17fc0a50d6e1eec35582ff18b631c45f78173006e09ac04142ffa05a3e0a0d9c65d0082011c231414f992e31642218c9f016a017451b414d8bc617a42f390f90cb6197c1ca8fc703a23f3c21f8081036608a41f584fd029a31a466f90fb06de02d402e8fd504ca403c246813e821b02845f941079f8e002c5e78bc7070e04341b790f917e6178c5eb848d08ae296c2078bd48143003400581070142003411b8fc7001619645ef85d117990286006800b029e003405085e70ae6178c2f490f920f63f1c7e7865905fe32846718caf19b60a7402e84690826029435b86bb0f761eb43b1875309121fb41fb42ff801a179c2b990f920f63f1c7e7823700162f3464e8bdb17ae0a74233805d0742104c80340a1801a002c050814f846e2f4a083c23717b1028600680a1046e1722050c00d20f608dc1b1400d820e0694083800d189a01fc0508c4718a20bfc6298669074a31146298c4300162f1430d865b0cba053c11f8365187a18042b58c490bda15945d643a5801630545e242ff988e0e946228c3f18863144645800b178a11040a7823f187a0bfc0558be5008201dc214906485ff077417f43a598a2322c6238c3f00b61104621800b178a196c32e8c4f0172311411f8c3d0c1207741bf85730bbd041e0068c3f00b6313403f80a1188e110462180df0cbe196c1ca8c3b06de02d40838f7518a611cc05286b70f761c4c7c290e904ca170c2ea8260820f311c61f80df020e087621c8c0e820f01fc08381178bd2178a083c0b500b628da006c0a1020e332408b81a5043a069400642ff80b63e941bf400d991201ec666847109fa32e40058bd30c3619740a7823f05fe0d94662856f074a00341318429085f007c03b43a598ea32ac32f86590cba326c14482670aca262a1b2c047085d0bfe655800b17a608fc63a81dd052a016c32d865d199602e41bf857317d105062f88f82822f041c0508cc9022e13e40a0421d999a13f40a0c2b51956186c309865b0cba18042c685ed17e1045e65c8cab18be02d4644829500b6002c5e9811717e610cc11f8c7503ba05042f485e70ae6087437b87bb0e260acc132826717ed050623d90af0925045e62f800b17a601ec6668471022e0bfc00682630852007c0d9814100ed0bfe0058bd3195602d402d8295014a1aec3d686fb19360bfc11f809485ff0a5402d85e90bba15cc7f9411798be01ec65580b500b60a546668471014a1adc3dd877509fa332c29a81750a1d041e08b81a5020e028417f8ce719ca19a46738cb1191e186c309865b0cba136a17fc2ff022e041c050852506ca0e9464943658c36184c32d865d06c9149630f861319da13f41f581a106450bfe08380a10c36184c32d865d05fe323c6588ce719ca19a426dc6010b1a17b42bb8bb485ff196c050865f0722045c083861b0c26197417f84db19260d96300858d06c9136e17f83a58c36184c32d865d0c0216342bb870286cb196427e866917e22dfc1b0c5c316f50bfe00586590c36184c32d865d17be3254676823f09fa0cb4300858d0ad60bfc17e81a11871) (ReplayFast.packedGroup 6 0xa067e5828107090c4e18583130f4b0ecc1d886268a8f3f2c0c6828104fe151c1c281d88d1b01f414e868c8f470d4c176438d9ef6094a0a6c2fd029a3e7c10d4385871a0e1433347a1884e101a3cfc27f0326403a3cec51303891e6626481228eeb1dd410f4795859a0bb23c9c42b00ed1e3e016841b0f1b1c8403445f78b6e17dc33345fd8576403a2fdc5fd0bf6199a3c2c0a7005a019a3c1c5b70ccd1df61ce83f08ef7071404290250dd11dd680183f68ee70b6c38f873d06e517560858f2d0ba90a1614282830ccd0e0e1c186668ee3130c20043c18d0e0f023b5c4b702211d6e3788fa68ea7008c10b474f838a1cd437546c781c21b1c2ea474d874e10223a4cf2b042d1d16822806a8e8715e4145c39d07e5074624581d0850f0a2c33282868e73123430446c180960a0c0c880908c231b043084737a08a3fb239ac6c501c10eb6372837487570eb41d586268e5b019c7ca85248e4f1ca438e47218d42409404243218256149218cc3190c320c8238dc2210e23400c1f9437f80b60dfa387c05b15551c2e0218f268d03017434046a381661a8a384c29721d10dc615083708e0f11c47fd425780f2095a382c29b20311c0e0058f1c80d7015c035406780ae019a036c05700d901a602b806882bb01ec0ae421b80b6086a043c079010d057e03d815e82c701ec0b143f380ba0fca041c07901050fc602e83f087ef01741fb416180f6058210fc05b043d088e02d82228443016c110411180b20442085c0590215043e02c810e887b01fc21e408580f2021236ac7b50da91bfe3da87708df71ed439646f78f6a1e3237ac7bf0e151b863df86e08ba31eb42e846f38f5a1bd2362c7ad0d891bc63dd8c7a8b931eec2e446ed8f761d6a372c7450e851b5e3a287268d9f1d1438846cd8e8a1b92364c7850f051b063c287728d7f1e8c3cc46bd8f461e3a33fc7c30cfd1aee39c87a08d6f1ce43ca46ad8e721daa349c7390e991a3e3be879e8d171df43c946898f3a1bb22e6c7bd0b991a1e3de87488d071ef437946118f56184233fc7a50c21143e3ba850e80371a4c00d45d58d16006a2e8c68700351736341801a8b9319fc00d45258186042602c81088a0f013c79f45038cb2140a282c6590a09140632c850689f319642804095886e0252279c00b2081136e1d784008913011c792444380162f7a220c00b17b910fe0058bda8877002c5ec443980162f5a214c00b17a90fe60058bce874b002c5e6439780162f2a1c7c00b17910d8e0058bc686c3002c5e1430f80162efa180c00b17890bfe0058bd2856f116433342b58b76199a12cc07b017e05c40ae42518cfa199a10ec7a30e1d074633b860883870d442df828883670a5c05a836f0561056e7cb8704829f16fc22e414d80b60bf485241378a3a146c1fc8366821b109c24941078efa1cda06fc3970cc60e3a04ac00d0352003404a836b0cb2186c309810701be2dfc16085e316fa1634086872e81bf041c06f800d012a04da083c00d012a3cd4622800d012a0dac32c861b0c26053416085e3020d0536006813783623cd463e4095801a187c309809520cd04362e58b76820f16343978bf10b8a0d8204ac24101290286246845c812b0bdc04a800d0362002c32c8f1d15290256050800d0362068c03f809504ea42d412f82650482002c5e28bc71e3a2f245df80c3006e05cc054808302be1aac052c7bb0dad025600681a30482002c5e58bcd053616b404a8bde81430034187800b04822f0a006c0a1197a00340cf80a11972003408380a1027e01fc0ac861f0c26069c18e80df0cb6197c1c883eb087202947e3823303a204340e88ca918ba016405a836f1f8a3e12086c07f034e3084614821d06de0942052c00d0c3e184c0d380a1063a196c083865f072204dc65480a518b90286006819f001a041c050800b17b208e46478cc9034e30cc17e861f0c260c8c658865f0cb60e5463280a586de27e2050c1b3047208fc0cf81a7021a01fc0508c8918be32ac63a8295016a07740d58ccd10320dfc2b985770bce0ad2050c65b0cbe0e540d3810d0c3e184c19181b300fe056406f844107d610e421d821d0142316c62b8c5505fa11fc87386ff0efa1afc34780a501561ab405e814c814311040d3810d014241ac0a780b506de02947c286b704ca1eec12f900f0dce05bc0e140a1887e056c050836f205a3e12050cbef18e2325c13580a084ab006c84386fe8387070c0938c0704ce302a0a7c10d190a303463890c103ba3e840a7421d834e30846148c23016a0dbc7c2826504ce097c61341b380fe056406f81a70016197c32d8bd3179e2f0c0cf829700b20e5457f8bc703660dbc12f8265043a3e12128cfc700ba203c61890f9189506ce03f81a700162f3c57f8bc3178e01641b781b3178202f409381ab17ba11c405286b70d761eec3d686e70d9a071c084810b05ee144c1f541b380162f345e7865f0cb219748358bbf051a09a44ba81ab09e62f720a7c0bd024e0422083c00b020e08d411b8bd0829b00ec00d4107801a067c0834137826e30aa09fc00b17a1041e0058cd1001a197c32c8107036604fc85a8263004605b40ce82551ec504fe00681a70c3e184c19181070482186c0a6858d047a0c0409f825904a2049465e81a702b2037c32f861d189604dc643814f033a115c2594259836609560a58f26829f)))) (q (q (ReplayFast.packedGroup 6 0x367601b9034980b16646024ce5815a021239cc5b70e711e3e056878e99930a748514709816a1c22383c05d0e0d31ee2338ce497b30d4c5ec4c4d806a3322620c67918f5303e0588c0e97ab0d2c5ea4b7d86ba3d523edc33916f9095e05382568fb301ec03f8c4d00fa40ec62047d38cb205b4012844703520032138c07900fa1f6c3e982710fb1365e02582169a1f09041574d0b8af61a022d9c4c3103109c62d981fb04e21e6a682c6350cd5340e31185908a3f04ac28f4cfd9f2a01a2408c26703651a06408868099f7168c2ce8aa8974718e43178635176d2cbe2d2859f0b522e8a13ec27d05852cae4418b310b862cda441c5cb0b8a2caa43fc8830b3a21fa593c5970b4a168c5974b25964e2c945904cf38866290a678c1dd0542086a675c49d0a0533a631383ab19cf15740144ce5873e10f2671c03f083215941df456f86a215ba670c355194b19dc6524cdf83c608b266ec297017217c478f4a6d877a29b42414c538af6314a379c6af0de607fa66dc503088d1a7634e866a997700d465d4cd582f60712669c4b7021533461568378995b10746564ccf847615aa665c1910ccd1db6317876d097115062a08666999305e40548084998f1554662c5b70ad532f632483228d8b1b1436d4cbb82f21dea648c0350152324265bc3dd0ad232d631084b2996713bc658c49b0965327664e8d530832357215bc541056d32be14a8cae993b104c64e4caf853634e2656c41f1ddd32ae2da8c448d231a442434ca983ba086a653c29b202932962dc8666813b02741d24ca3812a10ea650c7b10e3e3d3264fc5550ad532762078d568a3f0a8428f45938e3e0b7a2c7c5930c2a163a64dce1d025639aa64cc4111d99325e2fd824a992b107c6a04c939d5609a475a4c9182f22fd2647cc8f1c6e05dc6d04c8f82f205c46cb460b8c1e182c25c4c8d89362f0a645c62b0cd532262df808f08c9295652a843c990b0e8421e4c83990633f4677817319f5320e6418cf302ee343a641c17902e233c25facbf50109320663b8d408edf1e2c3b748118032001c4084c7f8b6a15a263ec03300d20efc34386a098f70d3415f839898ef105420d8eca8663190c1988c328ee70b1c3b947ed873a1fb263ad0c3056531ce1ac832298e3049c6824c6f98de04ac0968dc298df37440948dfa98db088c7cf811098d7342c0938d0297ef2fdc0af4c69825639c2633cd451c4604a46f64c6586ba3d54631c37318c31b943e54bdd86aa2f7262fc1f7054e091a62ec12b025a371a2b7c5bd042a15bc1764c5b8aaa1642308c6390c223d82004c6a50eaa10541f8800900d1316614a837e8d031a041294c5583ba314e15182528e8b120c3a287669487010403b4705817e05dc0af460781860442301c0591485176625285ad876e189a157c6030cc2181a0f0c07f0b5a07841bf82530e0a1c0415786bb0bb131464098460989f126c625c6490c4d312625184f9179e133a397c5af1f1a19aa2efc5df0e5d311e1a28c32988b15542b44c4385a203ac17943db86aa16fc047828c87930f241ed8028987f0d741ba4c3d9da2351c2088ed6987334d474c84111d351e4631f8c328daf1b5c3c84c3784120bd21c6c38d00d530d631f8656986719d432b41d783ae0e62618c5b50ccd30be1608608985708442b54c299ba237240b98d748d7b1af43914c23858e036c16e47a98c7a1ea260ecc1d184530963188c24983b30746e981771b39309e7a587c69847308c7194c25860a193c0f787b88dab1b543e34bdb869a2f6a611cdcb02f2364a60ec17102e635da34ac69507e107ce0f881f30c4d30660618778982b2f4c2234c1380fe11c43784c1185424022607c0ab016a33ca606c6330cd9113e227866698171cf439f871f0f663be2603c04500ed30162d385a316592c962ce85a10b322c92600c54d0acd262e4c58efc8fc31f841f84bff89fa10f25fec72100d52fee2c3822c97f30e9c22f4bf78dba1ac4042415d818605725f3c03717cd2fd639a86ae97e716ec2b44bf1817a030c6b4477980b21de25f7c05300512fae0a8807697d3156c323862682b70a4c158815b21452f9e136808717cb3f8c159410f9fc2043a5f1c2cd06a60bba5efcf450e7d2f76047819c97b70aec1cc4bd981de0bba5ebc20905d92f5607b833b05dd2f4e251850297a319c43c14bcf875e100a5e6c6710ccd2f2e2da86088daf1b5c16d456f8c4615ba5e4c49d09652f1e19d82f4978b12745e1c3dd09652f0632484ce977f192418e4b7f8cf20b043004b7d8696084417a4b778cee199a5a2c2c706ba0c12574c34b0ccd2b8e16682f0957f0d2c1774ab387ba15ba2d8c5c50b612aae0ea8392952b15640144a938cf20b041cc4a6d8d0e1d92534c7b10c9d299e33c866693f327e416e4a3d81f612ca51bc5590aae00a24fcc60b0c9d265e24e84f8931742341ba46cf81fa0bca137c2ad04dd09c636782708b6701fc03e85b292eb0ce417a496d85760e42499c7b30c9d16ce2a685b29187016c3ab90051f2240240088252917f199422e4819874e4252409d037088d20461f98c1b00d5203e7d486aa900b00cc058841d00d51fb6019841107e61f8660d80688f8716fc23147bf85fa0422189c4c9084e048c18984008f7b023c0cc47bb806201aa3dac0250192032c204857d8afa160c31347ad893a14023d5c55f0c4d) (ReplayFast.packedGroup 6 0x81e2ac82070ad52d267f78b4916d531c60d1819497472e8c8544377a11a0dda637cc6f1a3a31c467f42b987f20ae41875103879e127c25951018cc60672768cebf1d9e19a476850ff8cc6180287ec65921f9255e1ae8956a1fb435c625409d87f2003404e838ea1f7163c85084daa15705a48554c4b8946312a80fd0a1203d0ae612f82b904d20e92672c03919c943ce0cc819d21e6031c0d48051001a43de1d48028a1eb02f4085409d84be0272879c027035243c6030800ca1df0c7c0d6831a8d2f1a5c16d50ed82ca065c0d080d4968b18dc5a250eb896e3062874c44508b91c9e7c787271689439e0b38502a1cb191c86b8626a183430453550e3954a146454550e1805e01a286fc3a721b5437618f80cf0c4d32562098c9481cf039c01450db859e0b4401450d785a6435a86cc4cb0982189a86bc2d5005143562f382ae9e0b18ac78241e18546078234ec62b0d392d2628c8b48a1a305a428050cf98860bcc1678028a19b059407181c90329432e32484a705aa189a65ec1b10a5a06bc65e4f698c923da2864c08f08c1431e08c831881df03bc17a489186ba27f2443c88711221474444489b91364316289888ea1830d7450550bf82ce14025e0c121178142f637d87c6a177190c85b50b98192032c31350858c56421285bc2d5063542d60d28196a1630cdc18d50af858e2802856cf4f0cd542ae2558502a15318b45ae50a589261192851c44b0ccd4286322858ca13b2b1c507810510d1285e50b8871020a2b6a84dc62b0c5e2d82348c5ef0d2142661d38404a12f15342d750958496301c12250938b362eca639c63518e5422e19c8a929edf06d47b75089a0de0bb2843c6351f4e19aa842c6350c6e28b2841c33d07252de62cd8b78875b0d741d68f26a1031d743b2507d893e400a83cc6450c4e339e2ad8ce6814316dc1e880a0a06315748185077893e41c2639cf491e02125c28e84bb0cde040c6394fa586e612347d250538c6a04145be8fa7918212ea617c5b7091a30ba499c6791f4d1bde83f89330f8d1b5e36b8c008c1b1bdc7a282df05b6035c3069053096541d677d9071879612ca837c203041e00a2834c6470452156c1fd8590a0c71234830c5b708c9417e2528be8a0bb424c24150578dda1aaa534c63114d10cae1959056a0b728c41ae8b6c96f32de482cc3450f21415e07e82eea0a70eec2b350518a2a14645a3504f96fa3d3c7c748878a2a14644434ad58a2a2b525b8c50916e141367ae87a697bf3d4c5ef82dc8da71c7c369504b8b5a111a823c23d086941063d284089e0b3c14327503f819e048a5ecc33f17b140ee1a28a92a06f01340cd50358b8a3c9a60bcc170f9540ce2e286370cd540c61138590a05b15542b6502b8b6a15c2814c1c106f1409e0238246a047084c2b85021858e18c4181501f8802163a80ec0e909652b9e57384b2a037178c2c549d3a036277c28989d2a037146428a89c8a033068c0cb50178b52270280ac44708c5404e109856c944b18bc3188a24a0231714645500d8462195a805c647045215542c64f5d892a183c7ae4ad58a322b52631cc630cd9341628e8d04a00f1474645500388021642800c5bb1e453d767ae84b29fff16ec7fec3dd18892e9e807843496472e9c2d185a916452e9e5d385a716651dce15681fb0ee53fee2e086009fef14344a74f618a2a3d82469c50d11a53fd61ae907e9e43036c0db8f2095cf03c42774a3b94762b9c1ae8b849fe7191c2ae86269fe32dcc2848b8c9fdf147428a8b529fd73fac5b5850b12793fae284850d12613fa604583df08c93f9e4eb850913c13f961638f649fc728fc2848a329fc317042c78237055d23fe06b859291fb23f428488fe9fbb403c2324fdb8a3a2d327eccaf30a1a24227eac559040a15aa7e8cfcb08c93f3e32286268d7b1af46004fc58c8e08a419148d193ce14344684fc3915a135c5ab4fc186ba3bf479a87af0a663c047aa4fbf893a3ef60298fb7809e12ca617c679185d3ebe1ae87729f370a9c7cd4f8d9f123e342e986330cd529a616387a714d13eae25b8d80952b146433543e18ae215ac1f08a949f4f0b041c84fa58b823e5a35ec6bd05bd3e063238f809f4707ec401c8031df93e863388f709f3b123c2a44f9b836a0de27ccc48f0bfd3dc63218f709f2f0a9c1574f9383f63e3e16382da8b5b0ed42d64f8b83f60b7a7c4c54f0ba616ba7c3c2290b293e0611485909e430d747904f7f876e157a7bec2bd0c110eb61d687ca9ef708341444803858e200a7bcc2dd058e280a7bac1bb036e2272755c34d1d55164e2c9864e9ee703a40144f63857a0aba6e4cdc9120120de0dd88369ec314645a04b358b46169459a4f4b87be28f2499c62b12653cfe19683189e77031c0804f3586ba262a799c27904ee090a5d6cb3b176a166c5d64f29a15a193a793c63706ba19b2792c3b7088d3c8e1e98c449e431a5c7a64f1f8bb2111a719c1f71c652cb62e285d316593c760828e248b27164c3d84b4f8a3a2d3a77cc4a7023e2f0238cc0b90e313ad633b85489d570aec148488391062cca71bc05308c90f561ea84649943328477e4c0d8b963032719c2a70521374e2d08b86821f01640874dd1841a15c26e4c1b910d9371e213858e8e8b02cc3a24313828a0c4a65dc0a91975002605980089823016c6084da1853a0d9a0a6c2a10299)) (q (ReplayFast.packedGroup 6 0x33bc04b829f054a0a646b88d771ae607ac0d181ad035206c46b58d671ad22fc46c0812b045e35b401880670e5a1a7c35382f71f521a2c1168cd919a608d42b984b51af6055c2c088191af215b4696841d10fa16ac21385eb1afd46ee03d8c19214e12d401988191af13eae8dd85871f5546ee25a802708123eae7d58d7aa37300c48dd4ca984461d5611c8d74844735bc3aa82231af51d563aa81a11acd1d5e2f891508eab35bc2bc84891af2103c1ce81a51b0211d41f987571f221d547968ca905fa068c6bb4ca9843e00543b54c6d873e338a111c1a31aee0684150819f1ace35a417e82230da23e4465491b88447181c25a842b17d60084200401180b20bf40089009205e412400a82228023003c0088c6ca37b088c7cf86068bdf17bc38c41e188e607828ddcd75046235b28dcd1a71ad946de3ce8d7ca36b01f414e90089e2f0ebc78b4bef87562fba7d5c1b11f5546ce059806aa36335cc8d7c2411ae946b60a18364a357067c6b551a982aa35d23cec4491af10e362bb838d0f39469e11f8d74871b000c008838ca30b08c46ba4d9189364612144c5b9057a0a22614cd9118514306531835d14052586532835d1409255e4b0895712e1381666f824c9b13430456248418a1221026c2cd8504d6099c6c44d859b0a09a470251a5993634fa8d1c3b109651e76151899482bf3cb436e868902161e740af51a1835203528cfc01707e10aae1558374a33b0d74500519b86ba27ea856d0ad05bd3f3e24d8fce9bbb08a41254c6198c22df26e7c26b04d237726dac2bd0c01306e0168c1b1b9d366e30c86230b1534be734812b1c3533e60948de4995b105c656469b8b6a1a6a67bc3dd0ae1324e6498db4991f323c6cd4cf599ee34bc67a826719f134be134826b1a5d34e62aa863f0b22403464f4d038c32340a696cd6d0aca35e2574c67915d129560b981c48e0f0e8423784fd14aa1c1a4b6c34d12d933de67b8d2d04da34e21f0c5bb07c13df633186651ef94666013802505ad10be11482bd048a091c1998a43050e10bc1314bcd8b722f3265ac3dd196a2aca8cbc4a922fd464e8c99195951e143447451938a16142447548fd91fa14342858ade8f870f2c22287c285130d441048288a32309dc807518f9836450a8c6d0251899462e23484828fc302cc3f051898b3a22aa44dc35d0eb1221e443889b114d461e3238322a30b133c2698402a3070ce449944ff8986136a1dac3b509fe111a8c0d0b9005145fe280917d835613e28bdc5bb1ed945e6122824700ea0d228bbc45b1995027632f865d0512027274ac29f05360a4c74a50c3a1860be28bac5a3128145ce32c8666a2db14546454fa78c6a3e9c337474f817a1d3a718d0f1075200326c8d16d1c6236428b8c5bb0ae1032e06380cb0a051e561938794a2df123c22e516d82f236428b5cec10af23a5a8b4c2a1044138d622283b88e3715e4150871a9baf191481887770051342e23b8d0a9b9f029c03546ff865a08a412243058df61bfc1828d9f8c1e12f2630cc61187d36566ca817702e2367a6cacd9502f238d26cdcd9b1af537366e681731ba9366e6eb81731b9d36466cd81711b2138c60bb8e308de700dc13686f318a5459e0118100a2cb030c0855163a17204028b0c34f0331430e86182b0a2bf1f4c1804421884241b28aec02d00d1363e03e807b1b1d056e0ef826702b5456e013802505ae0eaa55dcabb02111ad634986b4926f24dc41a81c11205456648a85a51295243e48d89110a2a243a79bc1a1032d24fe0218f369187048c00e807690d70ebc204401391860fcc009801906fd20be28c886b038206ec417486b90d606e447d4877927e2bd443b81b9121524fe8ac893f036e229a8acc1c1037620f28abca43048504ee09d9155818a048a8a9c0f705e93da63bb90d71ed145462338484a29f014c10b456b8c32188c32b86610ad51dde2ad83ff0b211b5636a866e8a47148c0af8fb90eed0cae166832aa29b148435c514b839e45261b480dea28f0d2c8a3469b858219e4663869a864b0c947af5147864a1e527c2c0b908d63e12393c6370e4d309e27e8e3c8eb318dc6138f5480371d6400d4c1f80ae307a8a2c02f017e05c4057815f215201a28a1c46f07420fc28a0c0bf02bd44fe06b8bc8a27b127489a513b8c6a309c83f5137a26e0c8a89cc1f7048d31a67118c691a8915ee23b81dd0af544de1ac87c0a26b0f442595133889610d2898c3d718fd44be33c8782a25b191c895cb6b0c460c8a894c5b51e45449e0f9826284ab077412a8cf0801311a40045125824e43d2891c08f0f8503be1a980eea1170d2c8454fd78b6a408a4c0c67b130136762de8dd0956716ec5594c5381563672103c5bd040d1c4602c8fd68af715ec3888c528fc3106c0198068800b04ac00484151e5a336400b80050fc1306603d8c18a2430af4104824ca23f010c03b4bd786a22f5a88ec5691faa0f2288dc3511e1544661a88666a22f0d54785511581b63d92889c5e70bfd30ae2aa8c2aa0270b54169855520d20f2480990d6809b01340288194a2230f742da8677091e17fc65585e69ee7441c2da8fd507ba3f342b486211ee612ca887c11f063d443618e82310645442e089831ea213191c11490029f9b155c7e651078b6a44161f19022a1533ee4350508d8b0a189a7f7c34f03aa06725b5c6470b21) (q (ReplayFast.packedGroup 6 0x546b381a11ad602dc23481a71ad201ec0d98d6f00b606b46bb82a10de21d8c0d78d810a6a004c27a8cee802706cc6b7805b000e35fc00a8d67034235ac05b8469034e35a403d81ad1aee0a848049049200a02640a1801300ee0bdc02388c31af212d4086c40d0ef902660038d7f08d200546b381a71ad201ec0d98d6f00b606846b580b7035a35dc1509009200a043200ac0071afe11a40d98d6f00b600546b580b7013212dc6c081b1035635dc6b48bf105420bf403d90090e2240148248125025633bc009810d881610c43a18d78802706cc6b78c07002502660038d7f002a35ac05b8469036635bc02d810d1aee06a46b4807b029a0264804900508260fda04cc1b31ade0a546b980071afe00546b58469016e001404c414d836615e46b7410d800e35fc00a8d6b08d202dc0d98d6f054215e40084015800e35fc23481b31ade088c0cf81a5034633bc6b48d811aee02cc25b8370800f00546b98007013346bc6774015800e33bc21980150131028e17e8cf0813306cc6b78295000e33bc1b28077180e34b400f8021005635b40ee809904a61be434181ff04ca099c12e8d70813315cc2bc8f191af500560d9800719de469c15381550489004e6788d6c800f06cc6b78013015e35ac0d0819f0346359c6b48d7705fa0054292814d0da23cb40038f910d4a1aec2b99168802b06cc6b78099002602bc6b581a11ace06946c081a31aee00546bd80b11ae604346c184270a8600662fc8492802b0bf42bc8417096e1c6c00c8774802702640d98d6f002a35ec2bc841700260a846bb84730eaa3e547f64015836635bc04c8be1014635f403f842705f211cc6bb8c11209200546b384c9080200941898d74802b0a8417e870f043615cc00a8527080d11ce0d181ad1ad604ac6b342f9814635f403f81b31ade0c446c0809908e640f417c80671af235b40038f1b0ae60dfc62c829b0a3735cc13a8d7088e701fc0d98d6f0d3e41140528c111aee06b40d48d671ad22fc427e81628147109c051438d85460e32051c3af036635bc5f08bcf09b63cc42b984491af200cc20e806b0d3e3eec6538d711e7a128c893409981320c446c084711afa028c20e879c814702641888d8108ea35ec051869f08e235f403580330f390c460d98d6f035e06c40d28d6708e635da051cfbb014606cc6b783110ae6329c1298ff91ae10c8621384da86233ea404c81b31ade0c846bb83111b0206bc0d28d6708e7147c6b54321834606b40d481b11ad6359c5f88d8119b211c425a886b1af90c46238851b1af906ce0d983111ad632a40cf81a5034633bc6b48d811aee043403d8d831aea08d41188d731ada02c414b8031064235fc2398c1f08ea11c46bd8d7d0b0e146e2138bce88e7107420b8d791af6161c78d4321883e176a188c68f036604ac08680af1ace360c6ba81ad034e06bc11882351aee35a46c08d6d1ae60a5c03d803106220c846bf84731af6105c23a8c1e88e7161c21384c9080d0c8602b841f08d63372188c1b30256359c6ba8311046235b40d38d6900f608d46b981ad1aee0a5c0d78d81021a360c057852f0a6a35fc19088110e1235c42f48ef71e0e124c2b98d7b081611d42e3432180ae1c5c3899045182620148db41b3a37606cc05a80b1056335ac6548cee836735d411c823119de35b438086a71fa61dac6bb82b11ace06846b58811036635c41328f0c856335d411c876b1aee0a5c67787010d4e3f4c2398d81208a015c19082311ada1cb40528fa90c06430c6c18d6b033e146c5f882b119a6099c6bd8f071ae11dae3968fa9064206b40d487551ace2fc46bd86030216360c7d58bfa8a3706840cf81a30a4a359c6b48bf11aee0d6c085807b02c6146c8044755835a06a40d88d6717e2334c6c0472d8d3e1a3c380d1bb064202c44028fed05f235e420b8d6d1af6337c2c388191b0613243018d668643461419046bb80ce01b4059841d082e35fc6bc8f1b1af50c866b68321237514960d0819f1ace14946b443218eaa33bc01882f70162019c34f8fa9064235d41888d670e5a430c8d58d688643068c0d681a91ad60c846b3468b883e02cc2edc46b183d11ce0d881a5218635aa086c47302190a7e40c91a30801043614f8d6f054615dc3458d67025635ac0cf81a5034635a45f88d811aee01ec33482fd04421c3c37e870101663cb435d8d7f0ed6176c2a18d7b0bd20432345c2a3034235ac057868b07190a7e02b805f0c060a7c8758d671aee069c0d08d691ad601ec05786f11aea1c4c4c9447388ee11e423684731af636046bf8d7d084e13fa345c40b082e10746bd82fb1af1180e30181a31ad61a2c095868f8eaa33ba301c75519de180c03d8d69033e35ac09590c28c0733bc6bb82a5131a04ac6ba8d6b046a08c40d28d731ada360405885ed006211e43348603183e1a3c20b841d083e176c6bd8d791afe15cc78d498d99de35dc15290c31ad6067c0d28d691b0211e44c680311ada08bc8dc80b11ae526360d28d8108f20a9402c898d016246ee8dd8d728d171d540d88d8108f206a46b4807b19de02bc14f868aa18746ec8614321864235a2861cd7319de35dc1b78297015e46146b690c304ca099c7868d70a37708d46ba4993846a35cc1b78992a37301ec8dc90a6a1d7068c0d681a9036235ac6b38d691b0202bc095807b0d1743ac8dd8d7a853f) (ReplayFast.packedGroup 6 0x2e16068816c945f18c43158a2e94b3421431e8a5881eb2d245c240e581ca03d40144c15876e305254ac635152935962229196990b11bc6424aab8b7e359249fc67915550436234810c88e716fc23947438c8a1d0a0d9c14b03650ae67da82b8827304e449f4e038b6e45ba6fbc0a722b91dde32287769b1f05c48a0432f865e452a5d1c64d1745361e219898c9b0b01e46c74d8385aa43725bcc5a516f12f9e0558be69b03197c8794c4b8cb2312a5d1c62b17452c561698ff296230e9c8d14b0996122c5428c8b109aff38141254d7d809e3d5a52ac0a914a935ee0e780de98f711c429a8c7b21021a8a6bcc66108b935de1aa825a97cb02ac5f2808299033204769487181f603a46734837906e06e40e08904906f20dc4384d758b723c4a6b9c3dd1b3935c624d84ce9adf0d3c33c91729adb0d545e64d6b8b6e45ca2f0c2290bc135a626d814e9acf15545594d6587a63742697c63f0aaa327c80690029a5b07546784cfd893e1c248384cf18cee3e725ddc3dd19552ece2de834d05763dea28dc34d0cf2146a5d8cbb11766174c5dc4bb18b8a172c5d84bb7976e2ef42e18bba99df34bc69e4ca99ce638940958d4698ff14ac8734c718aba098a62cc263050d31461a6893303462a4a593cb271b0a361a60fd1990f49306610c82a70489304672e8e0d025634d2195c353065530167a8830297ff11a424246b580720ef435a808497f318ac2c94bf780b2015c0994bf1886e265a5f0c2b10b192f1e2d285a316792eae0278248800b11a40024b83825a45121e4c62305aa0b4c1e48c7e96db1c242af8f43003e04025b3c6711b692d0e33a834b21052ce61e99170965f45f40b64b2781023614701826d1c1d2c963d2840086df29cc0e08a5a82b702d41b7815a957711c45ff4aab869a16e48b9421586a2085486746d381b604bc3698f4c94cf1e942024a11912228424cacb49173d026e04d8b2f132a169c2d08ba0932b2cbc5d58561165e424a4c9c039015205cc5fb498d8296447a3d6c1ab0f5a14b2077c33f01dd21e651b856c902316dc5bb47bf8936127c884479da23a3f5451b83c920451e4e7c78f4f1e4d1dd62b685710c461994179477187be12ca194c34b178d03ce166832901e60bc21fec3fd0ed708a42c747558d321eda3a1c55b07fe162a38dc62b0e362db2396c2bd0b721a1238dc62b0c5e13445a5471186a208243ca470f8cca3142384c02500420402380c95101b627d2378c6610cca0e42368ce211bd604a46a146cf8bd617b475e46bb8a262d82353cb430a322d9a347cb6920a22e0a341c3d109dd180e43c850910f5176e1a7819c8b8f0f4423245878c2e189418e45279c5a35940948df48a4b19ec1a78aaa8a3f069c27786430639146e15f839089eb01e414982691f0511f6163911488e7196488c43f786a61b3a1c6c21321ee15a21bfcf5906ba1ee478286e50b823e5c1b9437186b23c12192c44507f60ee218bd07500510c4e33083118122118a17cc5bf21910ac6311861506350a6e2de820d193d0a2e1a78a66844737dc0b98d8a84372134433835d10a507fe1a783948367010c3c94175835231c20aac5f9058505361a58324821f130426581ec81372c946028b27167102662b983f680db00cc20d91b2802b11a4206828a80273cb4352806c802316042c48626801f15fc84640078d521ab43514003836635bc0038d7f0132000c00a8cef195235ac0088d81035e06c40d58d671aee35a45f882a105fa01ec009871108fa003a009c0111b02005467780030816004c6bd812500ee00843b84011802a33bc001840b000e35fc008812500ee011c20c8d788023001c6bf801519de32a46b5853508d602640d98d6f00b600446b381ad034e35dc6b482a100f61ae4344809b038d00460038d7f08d600546778003081602640098d7b036635bc0a681a91aee0a8417e80110ae6101c5e784b51afa01fc087414d802a33bc0d98d6f029a0a548d8414d9ad2001c6bf846b002a33bc001840b0132004c6bd8c19096a10046ba802102aa01da00ac003000e107c6bf4003800e35fc04c800308d6360400a831119dd00560038d7f0006119c6be846b1b02004c6bd842b09fd003e04d8aba8007000c67791a9000633bc0098d7b0856001c6bf821b1ad605d46bb81b11b0214d404c8015001e06cc6b78c0700ee35b4010804703ba10046bc837f03fe05320bac0071afe026400a800319de003c10d8d6b002635ec0d98d6f00b60a8435c86890022359c0d78d810a6a026c0e3812508561324200802100ed026e1b791b0802306cc6b780071afe026400782a1062d003e0038d7f0132004c6bd81b31ade01fc03d809b1afa35a41d781a70352359c6bb8011096a10ac2004003843635ac0038d7f013206cc6b7817500f6000c0078d69034e06a46b38d77025633f43df4175843635ac0038d7f013200540d98d6f062226546c082a11aee06b40d484731ace35a45f88fed0d4a05d40af421b800e35fc04c8015036635bc111819f034633bc6b48d7700f60a844ca4099816602dc15840158ae6004c6bd801519de10ac04c41ff802635ec1d781b31ade0a846bb81a9036230520a6c0071afe06cc6b7805b1afa0e7c24187670ec61d2c3788ce305360a5428d8d6c8133004c6bd800708062f3c5fc40158ae606cc6b7838d0bce360a009c0071afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x334488b896880eb16a403a90e901c60d648df91c306ee4712071c2290c8e0c6c85b906921ae01cc6ee8249071a0b0a03ac2290c8e038c60185a91ef619348a082291f2e41a403a90d71bba0924076820b0096014c0aa81c91669038e2d48f7b0c9a4504114906900ea377412481a303520b0c13e80e3071947160e083750e7e1ecc77f84d316b10dde1bb81c123850dde7828f590bda0dda8e1c8af0dee3c1444585c107f946fe57c91bf15f21bdc56c51c18a1a25128dfc3fd0b823c128ddc50d15390536166814d234646e6062831ea36f045418c40f3841e03ca8d8c5190d39468e8379146894b129483c4b198a1a2c620ebc34303ad1d3e093874ea3073e74259515d8f1629f2538c5b716fd1e2e3c5914114e246c284fc2c10d0b16dc3424a7194ea465c84f8659127e468c8ae49758696460a3c5d1b1228246dc53f8a7514e61e2c8ae893f0a1229c23c5c34f14f23d643d8878b01fa1424538849d09660eec4ba8c00a36f46c48a08a7f236e07548d787c0a36f0d6416091a6a3672c2428a851d161546c68a0826113f629fc52d91b114e61bdc53784d710aa0dbc4c551b194b63cd43e081b5235d1ef61aa87bca35f144467851ab869e03f47ce8339157e12cc17a82d1059e014c18b51a9820a44ea3acc1050a3a1d628abc2bb22ae3aaa8d3c67b03aa07fa5e3c339186d25d60fb897483af19ec0eb4b8596522f1c59d4261970a296a0f9c1f304c1468e1a5881091f3143447c519b8a1a21ea194c0f706512c5e24d9078943306dc66849139226143458b48d791ae143450c519791ca1434539518581aa46063b88028a13f23942858a709233246458e504b8c4e412c256845c8337427c0cd4f8f879600a25eecf8f1e9a07dc06b8bdca2fb33448b7c60d0e7d45a67a58316a2bb27ec4b18fa313493e6e86b831e97bb2f747cd9080a1bb0d5486e514b80ee09228a2cff904913cde0d38f36a28343a453e4be381fa2f8a88ed19916491efe31087bea03306a480c49198a1a2462879c34f17a143ae7d089faa1d329d42d18a7aa1bb16fc047828ea123023c0cd4b678b722d9a664c64509dd020e01b826b03be020c8488cc881cf03e40734b079dfe2c1a867c08f17ba43260cf819aa1870e741de457b873a15ea860c0f709dd0bce84682f2a12703f48494ae98b6e2ba2854c46907e1424e1fb908d8c4a12ca841c1c10a713a9e75385791dd542061aa808f0b7e0a4281bc0fd06a6408e259862505dd2f56028903686532f5419482d1204641ba83ac2c10135408e5ea862520e106f60de8f29016204d265bc5bb196d2ee621b8f8c97530f4c5f94b35833a19942324b23829e403a4eacac10b4a29f24e9cb2317522cd45dc49cb93a6272c4ea4dafa04636dc05c8daea04702ac0568eb6a01b050c46146b389ae01da212d00d084a0e9c359500d884a3fe602380769b3301e403f8d98945f18bc5174ff38b7207426d0cefb09650f061e087508e6336843988fb902c112ae25584a9005136d63108db49fb7363c854806699f333e469e4c3786a230da3abc0b908321d5a66bc453199531d60588c75100923de66b88f6939727a428e89ca9fa73f6c5c74fbb8a2a144c5874f039dfa3c0c7934fb5808646025e9c16b0a562f4a071c0e3032917be23685ee9b9f373c0014bb7878a43a2033c02f015e04b40334bb197622eda7d5c48f18112f8e1938be29f3b189424f84a120de0fda7cbc6190c461632604c461181211727cac35511e9184624b85130c213e4611282489e9f0b541c347ad8f5a13e2703c3d101353016602837481a7034c7034f078a1a278a5c2d19b14fd034e0b680d3004a19245c281a703562f040d48f070805032e065835509a2464a62cc20d057a40ac1038bcb08ae3162703c6230c42291e08f80d493f32b242d38ae0871b08041058028802307b4008822905ad0a6e1ba873d0e7e1c7c3d989f8819713441a6835509aa0d4406586450c920e3414d850d11de168426988e493cf0d744cd429b85360d341aa80cb0c92291c4f38a60948f0d444d449e791d6280479084d710b50a6e1a6835106aa13540658649071a191414d8b9309a6168458f429b86aa0a6a1c6c38d1c0e279c49e8af3148e3c847a74db581aa339a065c4a3019614ac2814c499546167454f40cb8356032a48dc91b0b4e252249ccb1f0b4e2e3a065c4d30195015604680548a97035c3b8438d92aa14345cf40cb81960d54553829b8a1a23da065c355034e312414d84a3071a197c58a84f9099e0ebc26a8db503ee082c872802921ae152c0658939066632cc1dd8f571eb21ec43c585671ef72a7428688ec9eaf2a94703c50d11e936d60d38c49071a10bc251838d0cbe069c6248b1509f2133c1d7816b0cca00a404683df21491c0638088ba9273197c49c48d59c0e159470e438d89a60d540d38c49069a128c0b584f9099e0ebc26a8665071a36d455788d5153936d66da8f51954a169c5394f4f89ae22926dac50d11ea235628688d511ee14347e088e287c3198c3328db4871b0f842aa820707193c6e4f1850d11993c664f088cb037626da783c65f00220c8a49cc011063d22866f28e69024e386a14ec2a1053a3a4241bc83715de24e40db88a090e7228c43981bb10713bde41688f90382244275ec20d205538b626281a717a5383e8608ab09c0b186430f8625224d) (ReplayFast.packedGroup 6 0x8a408c858f214218847cb864709920c8c1ac829b01ae036c259891b034606a40268db4843f0abc1b282468233038c11485c102323c141ac821f0242461a10fc0e30c5608a43bb8625058a435c2a58f648233038c114821f023208a42618d02843f15cc11480e30eee06f449c80710266070410f83330971087e25a82f721e204840d181a91842315c61d847f0c0e3e7c10f44b9893612e2294c49b0cb212e62be8bc08667038c03a849b04521ddc323861f0c460b5416990d7066610bc2598d7d1f6a091a217c053204d0cce16c82bd0bee3d2c1ab42dba1ae08a416986230c3e191c7df842f1e961dc41ab8fb50bee091a0dec4d301c50466294852b197901c6114864702320ccc7b490c700e209240d1804f02ad038e07182db022b2f84081c9a50b4e26aa071c075022a0b6c0718b850452040c25c8f590f5e3d24780876b0c56191c782900706b227e460584f90a06136c0d3912a8207144425c869c81db06a428140e385b608a40718103037a03b425cc5c1097103b678283591eb21edc34c862b0b5603b447685a711c916ae42e85a710a906f6099891b037a036c0db829b06b218bc77f875501d9040e03a811502060b6c25c85c1039a16ac8d7869c8b570b6c55885a714fd12e611486471ed63e5c592858e81c701d408a8103066612e41ac80e302a2125e0d88cf086e306dc79482a70d090cbe15e8ff285b701d408a84e10205045619682c118a21bfc6ee8115180e0536160832e822b011419682290c8e41a40a68a3d042d040e32682db09de0b6c0818229066604541b8849712d226f42d389e0892f26ec2d389cc86e3271c2d389ee85b7040c16d8be113510b6e08182db092e0dc45f0850d11910dc68df88b90b820dc224bc5ab05b7040c16d8be113d10b6e08182db17c2234a16dd0690c8e2f84460850913be196424e913d10e2189a081c2290206125c5c286b705b61dae56c85a7158d1ade57585a71595125e08184970d6e2b6456b8adb1eb214343d888fb0f2e46fc2e0869d212e14445f88ad48d6f125c0818a610b5708a416d44978206193403a8b0315ba2bd457c8b070f6214343cb883d1215040e24b864d020613ba16dcf590f5e3d24780862b0dee2a5428c835905b506f65ac85a7161d04ce45785a71109040e24b807502663d643dc86e502060d647d28f0482073d643db86990c5608a43df8103037a247c44480ed81b644540db812f058a03b20dec50d11cd040e7ac87b70d321ebc7a48f010c56102c03a85730bd21ecc0de885b020617042d541038c563c047a487b30452191c3b58f9707ca461c6398103034e12fc25e85110c1e33ac88a89288b573d643d78f010f621e5c34e90070a222a845478bf1212d06f62d5889d126a1adc0db80db0d52164c09a81bd0f751efe3df8a83117308a47ac87af1e0241a48df88c10b82461c34e916d034e14446758a808f7f08a43238f590f5e3d24780862b20d21ecc8df88c10b82461c639869d034e14446758a8e8f6708a454a851905b717043b58f9707ca461c08184be8267125c099835905b621dc14d83750e7e1ecc77f888f01b6249a16dc35900ea0b6c45c8b5517323bfc8df87b10b821e5c3df9096917322e444781c10536035c284913d169522e677f87b10f721e5c3728f53117220f68df854d0b8216bc3dfc43701410b6e5c791c5115d04ce834849704520b6c02f807321ae461c08187bf10ee2b0c77f87b70d3204cc453850d10791efe114906905b601cc86b9187034e43c43df81af16aa33ac2848b4a85b7125c47c887705b62b0e5aa850d124d0b6e114862f1dfe3ca43d887af054e1c7c7a4824703ee0b6c30782c5230e040c0d384bb0a2233ac8c948f9a0d201d411488c1237e43c43df8b550a122d2c1e8848d093a15f421a47bf8c8e18bc77f87af1e92302c31388712269125e32382290666300c56184e9170a33ec2d38acb158e125c3df8ac90cb22c5464588f899f70ccc114864718062b6424b87bf15c2196458a8b1b191703c48b44b8595a6169c57c4377893a0dda58dcaeb0a1a2402486c50d12192b0e25c83590666191c11480e30296050c038831f1a062c4486b4a3d85a623ce1b4831a89730ccc11491b6822b0ccc11486470229038e1148ddd04920a9c0fb80e280eb12e403a85a721d112e626988f2822b0b3408a831e892f125c3238cfb0a3a188c25c48f391e601d42d38fa691e723cc03a85990b462ad2479c64d11e613bc03a85a30b4e23cc58d864d04522c345c2833312d123ce03a85a31546143447948c18c4a435c1ec8a3c897318ac3238b6b0b1a0f942e084b91182322a479cac300ea168c47980750b4646fc2e09140a37f08a4323876b0b1a188443884230965450634e8aa30a322a22561c0750b462b0a885c0eb005142de2f1858e9f4f1934270914099f7147424b831b063e0d640818fa69817191c24a86210c4a2dac19183e5020612f2601c2d5221501d655685a914ea138403a8a9c845708ac5b54be18c8e0b3419383fd845243ba03acaad19f616a432680752282178c1fe407580ea2f8454249698c8e25a25f0c2290c8e0cb455889698a321a743e085c106b22f821bbc6591f7e1d2203ac07519f509f66be84b2839303a46d040ed8206461a071cc0b06e501d67bd864d0cfa01d41998ab114c63d643dc86e50a12217454881c10cb2)) (q (ReplayFast.packedGroup 6 0x37a077c0ef10251ece52182468c5732b464e4371992a350c20b8ed2858b0dac707864d03b20d245018e6910063c62081cb750a262d62077cfff107a169c077804d0206298c40a8ab08207284c3d98a4c81df04cc41e85a7009a383c0778a0314c60b1454e40ef8206169c32684d706e22ac45318f030b823e740778bd90f82083c86f8d9a86e301345014103809a0dac2d38e0f140618c4558864f0f5e3c0454e907f0206298c162c98b03822172099c83d058a13942d383710266240440a89488267298c31886770d0a03b415385c11e5206dc09943718b4e19dc0268a1311b62934427862b06e10b1641e804d0b4e21ec1628901126a3f044a442c5809a169c43d8e0f1636262c0dd8a9c82670b14781813290f7236c2868a3e907b20f484581a312e920f641e88698cf2427a41ec83d069e19e42d388691ad63f9a434c83d10d218c47f280d705820d3c33c85b71e221e0c30484b308ae05d47184869907a19e416086850b4e16dc0268d6f1fc520f633c82c10d0a169c7bd481788ae360439645ff8c0208bc2ff84210b1d205678187ff8b8203b2081c5a7024a15cc0268f590f621ebc38f872910261ffc7078f051406040c4019021058e3de462a8c250dfa3cb487a47ff86861ffa409c5a90b4e2ab23ffc2c11af51efe673858c8f7708cc11f831e8aaf083467b42058aae08121e6c87f110108161e68bf280a7155462d83a7200501360268053040a1eec1eb838307a61efc2ce84e113c6143410988cc8f7f01343dd83d70706014c10287bf0426233a3dfc4e10a1a27923ddc20500a601343dd83d30ee91eee193821115c612c41c147758eea167480b4775938616844f8438384220e0a102c053009a1eec10283d317461a72102c2050b5216743ba8a768f7708142d4859d00a601341e984d316620f740268cb122e2035c0fb8bf8840b013410280530f7e426c34ecb39196e07dc47f4205840a0f7402642058f7e014c10285a116662c3459d85d31eb21a743d885110a3a1e5c5898997086e3e22102c0530f7e426c1028775009a1eec4a587fb8b7632dc8b880e904f91efe26987bf0b42014c53d47bf80a61dd455a47bb81b61ee62c981f722e108163ba80530f76081427488bd116e22c444685d32362138445142138b7632dc074879c840b1dd43dd80530f7201341ee8053213601343df81f7042608142c980d71b411f062728ae68f7f15b431085570ab2039425947bb89a6014c26b87b991621684440477580a60f4c026472d8cf63c3a26cc43510d61172248c2110f290f4e2f1900a8793084c1028028870715b43ba837b8aae156408c42a98c2a0c8a0e8c37b0705014e02685b50552014c0e884910f3a00941e4872d09b210241e9904720551cb62da879d0c8e331c114823b0e591dae1a98b7684fb3f342b486210c36185413e4053809a0aa433b8c59009a0aa47b980530dfd1cb608d831e80a7191c655855504520f34029900286670ccc0064053998e16d433b848f0c12423c65580530aaa43f44098faa85530aa402683d30b6a12348838dd10e5a3dcc048472d8b6a11922c3c937036e06ec44f42a98b0e0aa4326804d1ee616d42778fcd07ba32dc8b885690806013c2838a371df2047c32481b12219161e02685b50afb3f341ee8cb70ad2156407242a9977601320a6cf432171013615484e1009901d633b872c809b01d4026814d0552161c2be87b30ed5161e154804d09c2161a3d9cf590f5e3c04315867701da1a1424785c1054e19ac7b78f288ed72bdc2d08acc8dff179c07646f78b4e374a2d5c86b174e1192154c2a9153a0aa455886ff0b561684154876b0f662a1428c8eff0dee46c43db87b90ffa1fec42e835f0d921b940e090830bde0de23d9c5ab0b420aa42698a748ed70aa40a68a628eab143449046ff8b56168415484e914e916ae154804d15510aa62cc804d153e1d542d58599009a2ae43b5862b009a166440085a700ea3d643ff885f091a134c1e887b703821bfc5438c890d923ca428c91b112d614e415485ee8ed716640a6804d14c91d5627485aa8dff2a7c28688ee8b5701342c3c5a70b3229da0a6c0750cf2427c1b4814d0b5601d4326832d0582037c0d281a11e7e161c87c8bc1185e13ba0a6c14d00e91ade2db86088b5729c403a457d965216845d2454b9fa62d92295c1a1063114a65b69162899b128c63f44b983960e4a23fc49d22fd11e632c849d0c4d0cce65182b885b70f446d0421f8cca43fa0dec0cb051d046607f910a822b06ac28040e39c4204ac6a1404d8c8e01d411480e30eee013419682c1048a377402290d711e501360de804d022903b633b85b71f31013616c804d023206f45c280e30c8e08a435b821f21423e5c2c786210666132419183590f82145407689f8858b21b42d38868843f06f435b807501c63d643d78f0104521ddc2e0869d22da14444fc84a305b614a2026c04d0233134407140718cee1a12026c07501c601c40de82d90c8e08a42f4811921423e5c2c786210aba01347ac87b90dca132419183590f823c141ba837308f20a9c05a8299058a3d4c0db847f0b4e244440b8815043d11fe153855d0c4217a44118821126a087e7c1887104ca12cc8a7821e858b11fc162887a88ff3d643dc86e506ea14cc3e043338a22133489b42c58b4e2272026c1bd1272038c03881330382) (q (ReplayFast.packedGroup 6 0x3bc07c85a30b3a084c197832511720f44318864f0f6e1a643d78f491e02102c1298509078a041400d80d7194204bc4d68533202227ba00dc1050a1218c42598bc9092a3f9c5b7881d103612ec53484bd1006328428b85530aa20fcc01d80d900350f164e6878b1681094e318864f0f5e2784410882317122d341638803194200ec06c8252864b03bc26980ef0d3a0cbc07c85a304260c9477e87af1e0246ec49a894312920e0e2e28a94864b1d545a642538e5204143d4830703ba0a8412986f90b9a154424c867e85e7156c1fd83c5095238d2109c0ef065e0e0c10982f2837f13a407740f981de13a407c804d141203bc26980ef07a218c407c832f0c9e1edc34c87af1e921ca43d887970e3e0c941eb81bf1942200c7ae80d714d22f242b18b71171506fe07c863101de102c4d6884b13ca27b44e785090b32153408289db1792035c0978131037e14cc25f84bb0c1e1ea418382a11a161a0423785ae864b03bc192869d81fa3e7489a43d78ff60c96192869d070703bc1eb8382864b03e4077832510fe241c27080f9009a237c41c893b03823cd44a9487f81de138443f48b989a603ba43fc0f9009a22e4318832501f203bc26988c70c9e1edc34c850d15e22d440db8105025e142c1e880d717922da2192c0ef09c203e402688c911be20e443f89450d3a0ce4077893b0a12134c1e8892f12462f2424e810501fe4554075832511a9232607784e101f2143455148c781f214344514325a0de339c19248b9948a143446f487f919616748ba469d85e60cbe27080ee85e703bc19782f307ae134c80085bb1e82119443584351556403a197c8c7117203e4077804d10fe16742d1832f0d3a400478d469d89a6013480081330d3921fe1e8887f119227944c781f703f62ce45c548cb929616644a248c9919221fc40189e4919321fc52241d7869a0aec0eb48b99172231e24580ee917303bc55582f381de013417985a3065f0f44269832f13c228fc49a8a2508fa13a444e432f8a12143449588cb0f16236a179c0f901de0f44269804d05e60cba45bc50d12450cbe07c804d0c9e1ec438f832f10fe29145ca89e5058e1534826487f8a12143449788df119e1e2e5e480d719410cbe8e08b8a85e718bc3188a2a858b22bc427835d10d903e607780f910fe03e42dc80ef1e46013415e832f091a134c1e880a1185e3df415784e9145e322421b85c103b20b1410482f301ae0dac342805f0c9e1ec43db87970d321e2c7828877026a39d472a8565115d1e2e70788f70436425c0988135036e285a162c0ef091a03e415e80a10b720f44232808d055e170421b8c89009a134c51784e91efa30bc1978f230c9a193c3d887970f1607dc10082c51b42425c06b8593135921fe24682bd21a920567b0854a8f73392c7618d3d1d8e39a46f287a389fa3f6a3c5cfc922f11a167e482468c5b258455c41338c5a1a1207cc0ef026603e42da913107ae4414310901d146d1a9e3538515169d03e607c87b9009a03e4077878b0f460dac78285c10816123426983d101420abc4358435048208f411b8e971d7e3b042bd8e8a8f1703e407786790f1519be19c866e8f732ac42cc8ab88f470134707859912c116ae2db848d09a60f442d580a08f1716dc24691128edb0b046bf40f981de138407c466f81fa0d4c81b82ef079b0f641e390da81f304cc07783d101f20dfe07e918281f303bc026912901f20dfc55889711f4626c21bfc04d01de03e4894848d09a628bc61784e90c9a193c3d78f0106920dac1e8837f14c60f347628ebf0cde1594298880313690f364ab8fa3134503e6506848d09a628bc61784e90c9a193c3d78f0106920dac07c8ec50cde14c450040f9a25230bc50184d3145e193c3d887970e3e028421b83d112ae28443c583cd212e0f94334876d1eba266a073c0f9041e080c073478b935a07ec4018a0687ab022c1ea47758362133a07cc3530f460bd407c90da81cf0d4c07390db05dd0f3624685b708ba10d421b8fe1212d04ce077848d0b6e0f440508465201e10d479e8f77179103be1e680ef0c9a026c09986f7842215f61ee9170879b01342be878b02660f342be80ef0dfe22e22bec87f0af91a163178631145115f62d085a7026603bc1e689410dee03bc37f43cd8b6e0f7465b902b01d609f2099c133009a19348ae87fb026603bc34288b70eea2204318804d0c9a45742dd857d08fa0f32342c0ef0f7204cc4e08599137e3dcc3dc813301de27042cc89bf118e143434289bc8f731ee47b9813310291ee63dc85570f7204cc07780751173244c2cc8b1912291ee646488b90c5a1ee2464c8b90b3204cc07786ff122522e602680ef026622e44648a1a917325e450d8fa3164104ce07785a70b4204cc3ba89eb1ee6168446685a713d61a1478341338b4216a42d380ef02662e8445c87fb87ba1fea45cc13301de16a42d0894b009a293c31885a7174216ec2be847d116104ce099887f9ee621fa2abc5b90aad1bde28686f6826704cc45c86858cee16d424783dd0d0a1194847902a917304cc07788b9119318c43dcc3dd196e035c3dc48b98b42013446e850d14811e2e3268f730f1522de48a859d122d22060268a1b0b3a287243fc5a10b4e03bc554483d962e13ba077cfff01de2056026864d0f1503be7ff80ee8fb70e0c3ed8f67079e0b3c08c47c197d6) (ReplayFast.packedGroup 6 0xa463538b7b0a262d72109c2130b2e152a109c6a7172502560e780e709a6139c01d82e5047a423c04a8339042502561fd886b0766192c04a8626842708bc11e90b70c96084c23f88dc84270edc09f862681eb2d244ca80f50a262d8a0e7c0e70cde0ce479c86191866073c1a582f50c3e188c16788df1f69073e19c81cf058209320e7c339228e236c79c82cf05a2039c1a580f907f6178c6cd41c389a6039e2488339039e070c19480e7004201dc19241cfa1160c941a581471022073c17a41c383860c941a5820905762f1c0a383990cc20a440a58a4283870c944768233047a011480781c3069623bc17786250c32436c3bb88f10f821dd478a82128eeb050c3ba48f1980e0c92477c3250296447c19248ed864a0d2c4c682f491cf176422f48e599f2386a192c491064921fe4ea8aae892313440e14213979e084c22f4325867204fc192443b8cba38c42324095801a10ec15c822f01290c960e184d5069644bc192887f0696124404d432590fe451c19281c290ff23940e1849b06520ce41a5837f098e32cc075887f11ce35f417287a491cf0ce446d487f87fe21fa472cae906720d2c1bf88e704222392473c34b06720dfc1bd88e5a2ba124c31548df9aca237600d8fea91b73ce446ac249119b0b3c116487f90fe3f3c16882cf01f1084e10990de918f469c1fc85e320a9094e46382530822106c77348c79dc6352420a8ee09023301c46644998fb632a2077c0fd01dd112e30990f2838746ac0e1443f8bf609320e1c33903850cee4088e03091e136c21f42539a9610346a641c386520d2c35d834b06763ce417a82cf01fe21ec1e5833b0492094c19d8f3909c60d2c17a80ff0c46451c0e184990ada112c8ae449984a60cec79c84e30c3e0b3c8a38329093219ec1a585430a760e641c985fb035208b48168ceb0036231a19dc33b12ea0b0410781c30696094c04882b91021233e4678d348b8704a470f433b8b86094c271821101360d2c129902301fe0cec0e188d5216e136c44b48d58cf60d2c11781d307310cee19d834b04a6408c25784e30cf6150c29d8399045e084404d834b0652126400d887f0bc643ec8bf88c7a2ba212e411884b18d1208e45d85a511590cee129821109c60cea326c4db08bd0cee19d822901350cee463809a84a70ca427782530f220cea225c823112d0cf6203844a83870ca40e14253865213bc326836d067a094a411c4db0c551f6e3ed882290f7436c43d48d391a615dc2bc8ed691a73a6c2ba8ea2919f3a6c20a8e9e919b051c17a433b86621db20e7c33b0cf20d2c11e81cf0731232e7638e2305fa3a82464d19b1059231e166864711e522e68d98b091f762c7a45bc02f005a000a3edcb2b0fb5228e05781c687230e640d18390912f024422f48938462400a21fc43f0852103421c45a38b46107c20c8d3e9097212c2d28b5716e614745d7484b96be2e0428e8bbc8d77301c03b80ff05e9112e22583b88b870d2c1bf456f990215bc64c8d4286ff12c4077c3cb01dd0cf6271837f09c641642ee8329066229ec595833d121a2c2a19ec33d0932389435d8b43034a170a35dc1b10b873b7c20384b71dad0dfe1bf90590bba0ca419e8331093241641a584071866186417682ef180e12c42e1468f8d761a3a1bfc37f116e2d421bfc32920b20cf44258b43034a101c0cf81a119d60dfc8a382cd0c864432425d059067a0cc40d48329093206c4675840706ff212c1bf48838c460ee243fc6230ab6157443dc11905dd212e50481051c3e0fb455a45c3987a212c2e185c516ba22d40828a52909738742078e1e908f167c45447db965a2cea347cb51173a147434746bba0a21aec347456f98ee103469f425384a6139c4a784e1108d094e129856f0fb6274a423c50d172d20e67fb8b968b47350c20e8ecc8adf138c2d14215842a15ba411c883166d094e58084e304a5208631f83410cad012e65a83dd0b76440c80a804b1b42081c04846ed8a1e1bb421e481d9aca435a40dcbe919ce43923d9c5b90f651f7689390dc8d071a0c5e447b3857a08a43d982908f1702dc24140ef81de0bba3aac1f716711be61b58cb88d3b209c28687dc8d0306dc1e74631996a2acc317c0fb01d228da17ccc8921ee0be22f7c2971f09168e478850d1541167633e911a8ac7048c06690ec86f72acc1bd8cb4879f241c0e0893a842b0f3c1f184b1042912a62548f751b922baa077c62501dd154e1aa90ce8aa318bc52c4005815e0012299c48f20c113d603d8d9884ab016c12a40ab815613d20afc0c302bd145e14c85ee860b18f4182447d8c6211f225ec2a31a1512ee09184a1096512a64808833038224d224cd15502460b4455f41c3867230dc07f82bb03850a3e131828e838708240e18fc7041201dc12143f78d0a0f5e5218290878b1894250849f20de0bc21bfc8970a12228a197d093079a0fda192c2cd0c8e0c9c114831f023e417c8374253920a14345774213841e014417a41bf85e2189483880ee81f3046483782f481df0b3c08c877121b503660828d9f0f5100ee19c834b0c4a128424f90888037084c02680ef01f2168c00d803b133e13842698a271dfe1ec47f1871f093a0f4425980d71ef100ee07784e101de03e400d83d106fe168c026887a803706fc197821301f2168c077832507a2006c44e88470a12328489f88928037)))) (q (q (ReplayFast.packedGroup 6 0xb867ad8617096506fe1bd810f8962043a0aad11f0411043e07782eb00a2197c07f810f09c2138c268864b229601dc10484af03d9043e077825300a20d441a985ab0076006c077825305d60d4c0ec80ff01d645c4028836b0cbe452c03b824d0412009c08784d502461014295862b065217e4677832502aa20dc43b85d305e5055673a841d1a3d043e1b5915d1b1213bc08784b519de22cc2cd8fc280a301441e8837b01de0d44129805106a603fc048906280a303bc12982e3061e01447fc84d106a2198c410865f0cca06fc10882e10bfe4574268803b095a2064007815506e10c3e17180ef04a60dec1a8835301fe024429942e381de0b8c1a9866310421244277865f061e080c1708bef00362f4c7f5430f85c606fc028c0ef05d601440759145044e3e3a171c37b01de198c410865f05c603ac07f883c84a70c3c1e882528697006c562430f861e0d2c101820f1b410d2e2a5830f807603bc1a882530cca0bac1a983eb201e0bd62198464859f16b40144253859e138c129803b06d60d2a129c2cf01de19941e6825318564572129c253059e1394603803b01de0b3c1e6825305d6080c108820f05c213941e283a9003636241b5859d0a76150c18782f5034e1ee22cec0ef06a60d4412982eb0406083c17083c50752199460443a99b420ea487b87f1076605ac8c243b3834e06bc675425384a612c40df425381de199464f82cf079a00ec129854b01fe03dc03b83b28a97423417843b389a2006c6c4836b01ee455445f82f5061d094e16784d101de199464f803b079a006c6c4836b09b61394129911f06f70f14259425389a2094c18782f5034e048c0d780cf004a336a17ac54319dd0b3e01d80ef06a6198c1bd8211099620841b5833d09d607641d982f5059d0ece2ee83b2899703bc1a984a580363d5a1bdc1bf0a961294077803b06d60d4c07b837b01fe07648aa8077067a33bc46484b106d6124c265454b894a0dec26a809a894b03bc33188212182129407744cb880e094a252c2e30cbe3f3c07f80eb19cd10fe255850286770dac19d43cd8ce62082192ceeb082e354217ac59b0b4a2ad2177c5770aea3a9207cc625110503be07c80ef206e03e2168ca8d112229720aac58f02aa092a104c22d049103e610480f722a60bbc10182d120ee03e2176c1b9036e2bca172c5971175085610d836b03b20b3a104c21509c20822167c4a91cd10a2640a8b750a122e3a104c215059e0bbc07584e70512083c101820911b90b3e10a83cd05120b9481141bb914a06ec43a428985da085427084e7059e0c9415e82891f8e0912167c2ed0c3e08541678433087e1292167c2f50962132c8079061042a132c21582ed0a960b3c3118619203608b22a5c03b0a8b0b0c12244cb85ea12c407f809120c2129601d83eb858609321d9c7db1d910c3e1878822842b1aec10a43918ce6446a1a5c5dd00360cee6c48bb11d910c3e2d485a7115508561878bd70c3e085419d854522350cee01d84e3186e13448aa8bd7059e04641b5801b1b1233bc41d850b1aca2262187c30f06fe408a187c21509c6134401d836b09620c3c2a18fcb0a8a10ec00d8d89067630c4108902d05860bb44668242867745743268252861f12c410a84e309a200ec1b5830f0cee006c6c4833b05fe30c219dc21506764572187c6f7042a13448aa84b101d6138c8ae830f20de168c29d8d650036212a187c21509c6457426884b101fe0bb486d8d65003645541d9853b109508561878c3717ae0b3c08c86bb224200ec1b582d109620d2c26a81230a560fac2b783af08fe14b410a888704363bb4772841b1a9d085661b821509620d2c26a8bd70076076416881230a5615bc1d7847f0a5a0e421f5c6bb2242124a1a5cbd7064b187c01d859c861f0d2c101820f10f641dc1a5820f01220d2c1728203041e21ec1088325007607641f5911f061e17ec265852b094a2f4427744a5804a0dac00d84d5094a0ca467788648997009409184a51afd0c3e1b582ff22be0d8c187817311ed0fae19284b120c10d2e19286bb05da0bd4258861f087e3ddc83043258d760c9219ec32904c10c961a58203041e21ec83b803b06960844101820f064a14ac43d8efb09620fac30986150922026c26a86510cce0cf4203856e892318fc66443eb89620d2c172803b0406083c192852b10f60dac1f582ff0f4a124c2b743eb91ee142c28683eb0b5a11fc82d88fc864b21ec012836b02460c9426584931eee12c4172843b11cd0d2e35d82ed059e310c07c862315660bd401d801b06961244295c36b03b2098467788c889230bd407f849309620ece2b783af112d0e461b58c6919de1a3c2d28e0e869712c41b591551c5a1354264849322ba094c47b850b14750ce60ec890f1dee39e2194c62d0b36383a192d07710f50bce2c3886e8413359401441cf97623b7a081c1030d1d00ee01d84e101cd00ee19c803b01ce0d2c1778625079a12ca01dc0fd0075025629580de807703ac01d80e709ce02540e1c04d1fd502566b291a28077039c61791ab03860bcc07384e70c9603ac1a581cf04060ce407c83c7007602541728209041e0d2c1c8865b0c4e0edc18942f381d60d2c0e78203067203e4073879100360bcc7f542918a122e6a109cb8d0a1a251a04ad1ab039e080c10783390696025443d410384260a442cb8f610205) (ReplayFast.packedGroup 6 0x1dd20e7c04d0bba14b407a81ce8eeb0cb407b833101be08440e142b186d20ac200ec023003a085a158c76b065a149419887750f2a08a41588cfd22111e9674d84751d411e56196907501bd1dd60e9876b866213ba3a9c52d0bba1f6c45c8ede8e9308bc1464711871a0a1a347c6490d1d19be3238f868bbf16f41068bb31f8e455a253c2d5094d156632186730cad11fe3398f7082fb19ec1a785251ee211fa025c4e507a619ec7b885bb07ba012c47a8a8b1762177467e84030ab205f455b83ed14f905f6740817d1eee36fa2acc5431fa111fe5d885df05690ff61fe85090a1a15641d9871108fe19bc49247118cde253223fc66f0a1a255441c847f0a322ee22acc7fb12610ff6323901307f90396072855922f5039610280e5196d09ae1358ea88dff144485589ca8def211c43e43c98c86195c3308c45193e196c2aa822918b6360c1d383c88d77190c2a2862f042e453c7db40ff8c86151410b8d9701fd1a9e32390ee8007000c6e7826d1bc11a463848b108d1f0b5488743998cc219941cc4211834a0842341c0fb17aa12ca337c3d10bfe0894326c369063108061ed820104c518e61a7836909710f3607d83cc8c5f190c315c62521dd17fe5e4849d1e9603a4028802887b308a4323807307b243bc12486251f6d17664fa859713e5167626d906d08c50f1e5e484ef07b20f1c2188f910051161e0278216894f129c523455198e23f1c5b54089811203fa2a5c1d322911516169822521dd14ae1fa8fec899b022c71b4479896206720e4c201041607241c643ab88aa205a1d4c6130ccd0dfe0d891a686f7013c3a9810086a708a42af4341896a154219cc1a5033e1c0a193c4792095004601d801081b318f406c42eba0ee4612171c03b0e910b3e1b685868423067c675420385321a420b5d1990b5904661a791728227188431784b281ff03ec0cd40f783964522079c2d104c20fb431640eb8cee45ca06ac3ab1e561eaa069c6231b69024e0498a2d0c722942049c63b0c7a2d6a025cbc5009500ee0b58be10076024c195816a812705ac049803b0c860b34388834101d603fc87782251ee2196c25882ce812700ec0b5864306823d7c331865681232314286899080a312ac22290be807700ec5f1816a807700ec06a805102d6034c3ca80ff01e608bc10186490b6e0b34193871102320dfc04884630242179c2ec8093177d03ce0b58649059a0c9c07940d381fe03ac0b586490e220b34193865f0672044a028c0d502d6192416683271ebe2b8c0288cb10cbe080c06982e281ab05ac19380d502d600ec38885ab0dfe13ba01dc21102d60c9c07f803b04060bac07b8d6510f503de1d4835301ed0cfe676866681ef1bdc04d403b842205ac1938711007603dc6b2833e81ef08441d480f706a713847f540f782d603dc193871100760d4a108c16b064e2b8c1088e0706f50c4e08d91a122190b3e16783128997007c04844a384660c62028c051059a312c2518ae3040608447bf917e8227044c028425384a62542248cd951b9a000a239cc5d18d50fee00f822c879b0f645e443879eee405218fcdcf1bb5044e32482cd00520894079c121063d035607b8ae3040641dc07982cd1df641bc0898387033e055c11980d503520c621e2c1a90362140a1d4c04d02d5034e06990ca86a7447c1f5433f823208942a243398cca0f2c2d6831081a7134c069416b807605ac0288341065f006c6c4416b82d601441a0834a82d7014419c803b06d605ac19785b70cee1dac17f848f04821822197c0510682006c505833f065e01441a0801b02d60ce447a81b70ffe0eb219fc051067e0d041a8c01b10c90cf61538ffa867301441a0801b158a01441a0801b154a0cbc028834100360cfc4328a0b0382318428685090a3223d454c84cd15150cbe01d805106820ca600d8a6a861f2a9c8ce8a6085eb416c56f42ed85da0bd40e0893c85eb21d41768908837716dc24685c682d71bdc0b58051068206ea174c20f05cf165c16dc01b156d083e00d8aae8377006c5608aaf0b2e2ada0b5c16b09c200ec0288341003636241b5820f037619f41a884731e1614b407a8ccc841f134c0b541bb80a206ec107820305d20b6c0b541bb82d60cbc01d80510682006c6c4836b02d60cfc0dd822704720bfc27084d30cfa0b9c3418fea85cf0b9c08c84b1095e199c1fd855b22660ee2178c43105e906ee0b581bb085642da0ddc03b0375094e2868b9a842b178c7cb41e9a1da0c5a0b5c051068205ac43f41bf964e04a467a41bb8586091a0b5c0510682204c8ae410f837620ea028c05109d6139426540ef82d60352028c1bf07a2094c08783a9037e014401d80ef06d60d4c83b81e91eb6138c7fc840303b235fc194908f045e080c19e821505e214ac41681a718390bc61b584e303b2186432084ad20ee0bc48c281ab06d60c3c2248997110e232c426430f8cc6199488942f1834e307441a859b106508560ec88a1034e06bc1d98c1d06720dc422487b883d306fc129810f07520f7c83b805101de197c10a84d10c960f1486d862705e207a42af4215807603bc129810f075245740df83df20ee01441b5835303b23fe486d833d09de0c3c10a859b0b4e22ca187c65f11420c3c0d384c5182a43621d4c211198a188c178432991aa0bc2192c997110d0c3e45081a7035e1ee2171cbef05e1)) (q (ReplayFast.packedGroup 6 0x2a418f8e9d1d0a06bc74c85650782048c3158cda878300f425a84c91d361e941ce840f07821df2041c431008e452c11e909480d706bc7508ceb018a049402f8d35008601dc269812309ce138402680f480bf06d4092805f025a30446ef80c50ea63a84041806b09921e640d386a71c7a1d3443584071d323a7421384fd18f63a7a035c12d00d6377a18ac7c11b4901ae02f84b11d3230e403541618d6a3692035ce9b006602bc09b86a100d504de34390c28107017c0da87531d4204b46ef8c11015e0494312861902c23694016869505ee0c5416982cd1d2e12c474c876b01063a6c3d281370a0f069c71e4137815e05cc74b8ea100ae141c1318e91053a04da041c0c5190e069c71e8173063e3a741d78d7d1d0a098c0418e908ed712c474c802d00be102c61c84c909b610040d38e9d0e1238f40b7831e8d2b05846d2805f036a1d4c0968ddf1822031409291550f3212d474d87a50ed6141e3d5843f873a306c1f841618c46017c0da8753025a377c60880c5015e015c09281ad034e38f40b091550f3210fc2838ab30962134c26a8c3922b910fe3d28e9b096a01ec74b804902de1a540f88029073610fc1f8900520120a5c749873184ee097234ace9b1d221a348da8017200a0fc421fc8cf08ae30e20b0c1a71c7a01ec0d68e9700923a8406282f705a60b3486b812102020e6c0b7843f0962200c748829d026e2a0427e8e9d075e3a6c3d28c390d2904de03d813700f6058439886dd2299200e799825a8fff417467245d79d26397474b80df0bad1fc65c18e3c8d3734d4094869a8fb7119c74e47c182e61ad23dcc50d090517ae23685ea8f5712c474c479584f21b0a3bac1431c191dae2588c388ea706bc60846bba08a2012351d0b91af91a6e2588dde87b30f6440144ab8956434401445bd8c8642c2100c20121010f1e1568fae85e70f1c43942cf859e0bca103c08f06aa16f4103820d051d1a460a981d88d0319e46ba464d865a2f6a18fc39f1576415c04241bf937221240e089e2800706fc001831e8c73007c8b3462f80362ec22bac3e50aea08dc46945758aea351a2f5c5eb0909180e278852c8a4713f429145ff89ca134402545dfa26213ba2bdc44d0e05152e0fb8c188a3f134453743038c6e0c0c85e8f54897b0b1c1ae8bde880b155431f889287fb0d1462843eba07605443b643d983ee359a1ebc18f06ad0f4e45b8068879f017403f846f20110b3e0928937059e06e457643c7879e06e43408af086e321c42594369803603d209cc139081e107469141e583ca00ec10b42b183f60ac2189c36b00190bfe33d82b485f3447420042b180762682124c4e11485090e23386a2845f10345ff42159f523eb425b8475233e334a0e7c53f033e140a0e1ce651c2e04ac69d41399cf6105c69040f386d6003421b82ff01e613ca081c41f0826352a07fcdd91a4e04a46ff40738d22101202ac05509de3e8403982150d4d03de16a831280e701cc07b911f148613bc321817d0cad03de03984ef0c86015407b813900861c247cd40f789de18bc04acff9096501ce025805509de101c32185451f4201cc04a84b10bfe124c1b88752812b02541aa8f3720320c6204acfa10d760252039c04b00aa13bc32180730e1203dc124838d0a0e46e207bc6430a8a3e842c380958586090a039c05509de18bc321854519fa1dc401490d720ce42ea02ac0551f4213ba02ac0f709de190c11285bf0cae198c0398055046e08cc1eb407380e603ec074849305f101ce047817c80ab08a402a84b1095e124c27786430b7e11940248095020101561148cfd080a012c0ec8225038614b407f84a902060dc402a820b00e6368202ac22903b208940e1852d01fe073c77d84ad00a9073e2028371095207643b884b300e7435c22b80731852166c49b410383b2040a0e1c4ef0c86127404a9180820714b407f88b91a8a37b4096860281ef13bc321865701ee290c081911f02fb198c8649100820703dc52184ef0c86195c33090a5045213bc67e80f70c86089402384ad012a00a207fc1031ce103de277804b01ee190c32b866301fe0faa07bc6430cae198467e804b044a0fac1bb8d97229e4052077cc9b0256104470f409585aa3d1a039c1a90a3d012e03980ef009a01cc04a804b180e1a6a025c32d00e61dac2ef804a812b0cb403980950ed6177c12582c100970f4c0be804a812b01cc04a80ef89c20134198832d07fa2a9204ac04d045201cc196876b012a3dcc0be4095865a01cc3b585df012a0b0402540958ed60cb42a5407380e613841584073856203bc039832d012a41a411490d70d4d025615880ef065a025416082370c9a08f420583b3035e17941e8842b02063a847478edf1daa15ec767409581ee0cb41b4809481ef0ac40778369065a03dc19680df00e6089477d81a5033e140c19881c281df0ac419680ef0c8e08a46ee8545057609241ec821681df03bc3ba82b1039e0da419682c108160c640d083b3018a06bc2f2822f0c7219841e884d9084e040c6a28e711d423b7c76a80af097908be1968bab0201073e196822f06d20cc419683190766070a077c0ef0eea08941e380fb01d200a41608331065a01440e743c7866201347ab40ef85620cb4077822f869e072c0cb8f09226903be3ba822f06620cb40e183b3078e127416a80ee8c57185c315477586d2) (q (ReplayFast.packedGroup 6 0x14bc74d80331d3e233c23480b30906015c3b3413d8a7a0a12019c7ab002a150c72e853b1d42063c69a80af0f4a04dc74d805d0a5e010c208803300d21a7c3529045042a1a2470688a3027a06b43e78e9720120d7c442413789c20052003c0150a5e010c00387e08153010c2588e9904923a7c0548da5031a397400a852f02de02dc0e286eb208a1f8469a86ef0d5a06cc09b918b1d3509260548da50326005464382b683cb11443ed8482815302a43d5415d8992233a054c01502ba02b405380a91d3e34d472e848b028d057601c801502de14bc021818f1a6a1e3c74f854302b9063e270898c82bb1dec72e414b9bee029c3904149808602bc81e869f014a06ac0ae8e3c82173eb47d483f1002e042a0a0c0b7008600b43c64099816e010c295406d901e459202bcd3500861cda00ac0571d3e010c64384b1095e3a640a084e909a6139c0a48d3503663a6c0c78191002a234c0a5906100da09143cf85f680db015c74f84af09623a640a084d3029234d40d98e9b09d2064400a804309ce063c0a58573021a02640364191873a1d4480286870ece338c742823d1d2602e42f8822e8297052c8c488ac831f16ec3fd8d9d1fb9052e2cc82e4829304dc0218c87016600cc3f086a10d521a1c35690c3077a0f0c74d839b073e3a7443585eb0aca3a8c74287b50b0635f20a0c0571d3e12c474c81370086050426b814b1a6a00cc3f086a10d0e430c1de8e9b073e136c74e414180ae3a7c2588e99026e010c88f8d3500661f8434f86a11f521a1c86183bd1d36005c1cf8e9d09b612d4264810b1c1904de206841b1d3606cc69a4099809e12bc0218c870766383425b8ea1034a06c474b83190c960b8c620821a80db010c29688871d41015e02b8043190e361c2588d351d3200cc04c806d026e3a6c61c90c30d261aa46fb80691b4a02c42a38e92826f12c421384930b6e1e0c0c781d9034a067c0d180e70a3633ac67e8fcb202901b674c8d871a6a01b472e405780ae02660a4809880af015c04cce5d1b0e12c469a8e9900db1074057806d0066010c034869f0d423ea434390c3077a3a6c1cd8017080212d42648cd91c1901b601980430816109c0348e9b026e1a8202bc04300ae102c1e88e990342383421984271a6a3a6c01990c30e8e017e10a816080af447c3318c87192e124a021c0571b4a01b469a80431d3e017c72e81a503423a8470680990816109c2168e9b0f4a3a6425b843e813301b469a805f1cba04940218e9f0a8602640d181d900ae369464384930b6e146c1c28e930282095c62982691d0a1b0c748414180be397409280431d3e150c04c81d9190e01b469a81a11c1a04a46ef84930b6e0e1474984b11d321aec357409982de017c72e80431d3e150c02b8da500da34d401680a7190e02640c78c970282102c5fe41418086124c74f409980be397403681e51a6901b60218e9f00be397409283650866361c2a18cb300d7150c170849280af01ac69a805700863a7c22b8e9900be39740928c87033e06940d181a11c7a3a8474b8e0d00f604a46ef85471d26113405882971d3a0e7c2388afb157501ae0218e9f024a33ca021c06b0086049412481411d36017c72e81a11c1a069475084b708f6233c270851e80d701ac0a08e9b00ba010c02f8e5d024a07640cf81a503460db471e8ea11d2e01ec036900f0bfa09942f78e9280db050474d805f1cba049403581a11c1a069475084b7033e38f403d81a31d2e0764234805d008611ec6438d35119e02cc0948ddf1f960a0428d8e930a2e0a5c75190090bca401404c406b8086017c72e818d1bbe01b409281411d36010c02f8e5d031a01ac70680831d32060c71e819102de42d475084b7021a1d447dc815c8283010c09281410856290a0a0c04300be397418a8ddf1f96099469a82891d3200cc0598057034a3a84235819f034638f474b807b0c323a4c14b81408c3309dc242c29d0d150c5602f8e5d00db01b469a428980be397425881e59bbe01b609483c08087010c74c806b1c1a1a6c0218e9900be122472e406b80be01160d08e5c808710646d280431a6a00e402f8e5d03ca01b43a286a1204a143467240439b4a01ac02280431d0a377c2b28039062a017c72e86af19ca05dc14443c183423832035c05f1cba01ac0f28da5047a3a142b28039062a02b435787670f72339218ac74b078501ae6d28e9300d60912144c19f1c7901ae2f880ad00be3974035848503cb11ac0b0c1a51d4101ae01c80ad0ece1d943a59025010e09941348e9103ca15841e1405f824a017c69a806b1c1a049c6ef81b30106010c6c38e9b1d323a7c1ce840d007602dc0b08e3d062a01ac7068125024e377c02f8d350086020c74c8d871d3e06cc74d839d081a00ec05b81611c7a11a402c828900d6383409281271bbe017c69a80831d32361c74f81b31d360e7420680b708d208f47428ce30e961d9c29b8482851301ec74982450be21c6414987951d210586063810102de061c0b0406b834e017c69a812500d6033e14480cf010612ca144c0831d3238f46ef80bf02e201ec0da81af1d420f04205843308563a7c74d87a5016e14d402e87ff1b4a010401d84d30246012c0d6862b1d2e33743468e931d2208f413b91911d0a21e416190e70aca3ad414443c1835e3a846ef80831d3200f471e8171180e290c03b8da50042) (ReplayFast.packedGroup 6 0x6bc70680bd021206c40d58e971c7a0d6c8214149800a3a740208e9b08de0e8404c8137019e1d9408683f300ba01fc74f80b722a242cc2f485730b9e179475141379d32001474e80411d3611bc0038ddf008614bc29d8e9f016e00b42418d350eca1da48128689189a369408ad0d31645043604c80051d3a010474d83a108de1d448028767019e14bc29d878b1d3d033e3ae80051d3a180c21e409980823a6c0028e9d000e033c6ef405f80be0262067c4b5098a450c0a58e0c80bf102c0038ddf085a10c474f80b700ae1b6c02f4099800e377c74c8099086634d40d581af1c7a38340b881488133010474c8e9b086a0264052c1ab1c7902660028e9d1d3e02dc0038ddf007a0e84237805d00fe010c05f8171006a3694052875701323a4c74281b118da3a5c3a3868d0b923a440ed8730814b05c405b87690d1214dc0e24099800a3a743ab823d1d2501060038ddf008616cc74c80171d3e01042158d350fc201ae34f80a500bf06ac12c8e3c808f04542964041898610041d880070b6612ca00bc4c3084e0a7a002c0470082369400b8e5d000e377c0bc8035000a3a6401e804302e6017c69a4047802e39740208da5000e377c0bc8035064200243659025026d01062268e9f002e39741178ea10a6a11ac06780b708a6001474c8043190e06440b781c706da011c035869f0ec61f8424184871a6a102c2f48041201e290c12780cb09be0942023c44d1d3e005c72e822f1d4214d4235810d1d3602dc02384db090610ac04c8d34845f043474d80171cba001c6ef84ff0356102c2158e3d1a6a2e0c2788f3c8323005c72e80b700863a8406785350389043600b8e5d089a3a7c0038ddf0086064471e807b02e208bc12b810d03623a5c14e82971d2609dc265825c84af001c6ef80171cba064471e817100f604342268e9f000a010c644822f03623a5c12f829c845f11a402e80b70a6e1d6a0c8c1ab021b113474f80051d32103423480171cba02dc0038ddf00863a840678535038a120c0b887671c7a4014054810c82973cbc89240cf800a3a6402186eb0dce411403587e11a6a033c74d842b09b5033e373806b008e010c0028e990dd641143f08d35200a3a8400b8e5d000e04340548031042a02b60678e0c808f001474c840b081a136c74d4017802e369422680051d32010c74f80471a6a1f8434f80a5015a052c74d83af033e38f40b1817789e2111a0a5c3c1015a010c0028e99008e34d43f0869f1f52334c0b040ad800e377c05e83c0808f005c6d280051d3201040a88077081610ac74d839d08d2064402383f3015a3ea402181a1034a38346698ea0815b0e740038ddf007a1d1c3b18ce3077e3a142cb823d045e02e4749406b896a001474c8fad1f5204340048e9a802f00140038cb1002d017e61c814a802f00140038ddf033e38f40bb8035002a005c20584db1871005e00380051bbe067c71e8177006a005469a8e99007a005a00ac54302a210cc03584ee800b001c6ef804308a2369400280151d36112474f8035015a05e472e84891a6a233c1e9869f0342017c7064141800e377c0d081a70fe23972085d18f00d102160a181b2808b09b414c85ed17c900d60038ddf008a00d2036c0bf0a0d00d674f80ad000e377c01a804317e9011e0038ddf008b02f405f85071c19005e021814a802b108c26d4009800e377c02184b5099243d47064005896a010c004840b084610c42168e9b1a6a3a7c6fb84690d3e3eb41f88017000a38340858044801312d40038ddf0086002403684c91c1a43d43658f2d204a1a946fb8d3509120212004c0150012011c69a400984ae042c0048e5c8217001c6ef81790281002625a8e9b04ae02b402180071bbe00d403484690d3e3eb41f880170782001602180091e5a001466981611cb9011e2288da504ae3a6c23484b5008e01dc0038ddf008612240a18e5d1c1a313408586aa84af11ec25a80071bbe233c22884890106369472e8143189a38343578fdf224901b620584db04ae01b402386b284af102c26d84b508a236940ae8249899238320aec0071bbe010c87a86cb033e4094042cc4d1cb901b669a840b09b612d40038ddf005e010c71e844908a23a7c0ae8da5015a38340bb806d010906ce0038ddf02f200d40218e0d017a1cd40d942438ce230d20d9c0071bbe1abc626418f800e377c892918d0d9505ce0038ddf0892113409b8e991b4a1abc3588fdf0d12063c71e8173034e3c5c70684b52249063e0038ddf008602fc52a8509132505ce0d58e9b000e377c0218ea1015243d40534067800e019c6ef4137800e377c2268c4d1b4902a625b80a7834e3832019c4fd0e0900c625b8774805b1f841fa8242802b112474f40078f5600540c78d350062369401680a70086001c74f85430a76397475080331d3a11c41cf81371c7a02a40b9875e8153031c74e80a9087a05b6278816c82e741143c2413782e60c7a019c015006604dc0d94007826e00cc00a818f1a6a001c23584671d4213fc74e41b389a2136a09ec3b1165d00c600a80a9031e34d40218c871eee16fc09e8e85006206cc74f85430a7611342a08e5d1d423a7413f827b015e11c403f8e931d220a4c85341b3802a02a47bb803308f6138426884b11ad104f600a80a91eee16fc0c78d35190e0a0c09e85411d423a7c23580070f5500ce00a818f1a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x28046978a9f07da00ec4d480b30e3a308c3fd88ea816700ec4d48a8314021ca47a480d906b202cc1a2830e81672a0c5008105024a02d40d78e1b016e0c3c05e88eb034a036c6fd839301660d340d58f77044502f605a8a01150604140d78e1b061e02dc1a784b8816f19d418740b5950628040828125154e02d4331867514c20c3c7908e1b006a23aa05aca831402041409282d909ce29cc05a88eb1846036c3698725016606d434c915509621c24098840101dd02d65538a83016a2a3c28e8ec71c460c3c1a78034816b0ecc6758e1b061e0d3c83940b390b6280454181051b8606bc0d38ded19d62a9c28e8a8e815b166c054c4e714e5029e05391591281029e2cd859f128902965458865020a282a020c04112bd027e274809989ce0d4204bc03b108902162868830810712742818bc91f7e3cea036c205080901ae13e857080d30f1419140679ee2337a02fc30b0245015e69181271a11002600d800880430dac53782d10041010e8b88bcb06ca0932020c2b1149500f626b8cfc806b455481f8562806730cc018c61522f500b622c81988043040c77384171a99005e02480c7030e040200ac35d18c5004e0d381af207e140a004cab71b1245aa003cd891cd10016004840b000e377c00a8d35005e00b40108e5d000a3a7403f8043084e108c74f8e9901661f841cf8c7d0d5215943568e850eae3a4c13a81a503463a842428e968013005469a80171d32107401880071bbe005469a802f005a010c0098008806300b420083b1002e001c2594017805a0e9c00b84b50801005e01680051d3a001c6ef80311d3e108401a8e0d08ae369400b8ea1001205743658e3d1f7200ca01ac06b005900c600a8d35005a107c53782490086005469a841f000e377c01780b300d21a7c7d490f4802b005401680211cba001421581510912290c22f401580423974003848919620052016c0211cba068474d80211cba383401880051d3a3a6c01a86cb0eba32140168ea109fa38f4010819f1cb900d670680071bbe010c87a4031896e0582016c021034a3972010c02d1d3200f402b8e0d00820bec01e8021006a369474d8031119e050c5214031800a3a741d09045200a008474f80b7000e377c02190a90062438469a40418042010474f8535016e001c6ef80430dd607140b8850680af00840208e9f0a6a02dc0038ddf0086015c7ef86eb19a9015e0038ddf017a00b474c803d0082010c8928cd3096a41b474d402d804200d46d280411d3e14d40028e9d08e2010c0168d3508320eec05b84830ed21a2408a403d8082008474f8535016e001474e8471000e377c20580571d3200f41cf8a6c80af102c01080351b4a010474f8535016e10c402b876703c900860028e9d000e377c021805f1d3200f40108067081610cc2138d351d3602bc0349045079d019e0038ddf00be3a6401e8041000a3a74021806d1c7a02fc0b884fd00ce0382036c0071bbe010c643806d0a5e32ec6d28085015e02d469a8e9308b2150413f8082810b029c036852f0042001c6ef805f1d3200f40028e9d008211c403f8043017a1d3c3bc816f096a12dc74d8401004a04f2036c493000e377c0218c87034e383405e8c911b4a01b405780b51a6a3a4c2fd82bd0107062c807406d800e377c05e8021000a3a74020847100fe010c3bc84b5096e0212033c6c51b1d00860368d3500ce10cc25a80311d3610040108077004e321c0a180831c7a06cc0d48da51d2e0a5c14e82a51d2646446bb8ea3056e0062041c06d1a6a01040338433096a00c474d8401004201dc0a18e0d012e001474e805f1d320e7c0038ddf008605c40af8761157500c60208007015212dc01880ac80db025c0038ddf00be3a6401e80410086020c20580690d3e109c74d821500da3832041c05f1d32107402f8067096a001c74c80410106021614f8e9a8107010c0038ddf007a025c034869f000a3a7423883e50fda08542b98e0d010a3a4c46985f90bc901b60028e9d034e309c0a04067812e001c6ef805f1d3200f40028e9d0086019c706806d1a6a020c04c8e9b1872042a04cc4c9083a29ba041c0071bbe017c74c803d000a3a7402084710086102c034869f1f5a1df42138e9a80db10cc0338e0d000e377c03680671c1a021474980991d460a940414099800a3a740208471000e377c00c81a70a5e38f40b88522810b0a5c041c1ad1d2d019e04f80051d3a017c74c839f000e377c01e807f008602f489285d500ce34d40c78da501063a4c1498e910f2a0912041c1db047a3a140ef87311d21019e79686a500cd017e06791ad00be141a035c4c90841017e69a80071bbe001474e87a300833a840208e9b00be01ac2098e9e80d7017c75080411d3601ac2078e9880d73a8402f80411d36115c6d2806b010a020a035c4171a69017e02180071bbe3a8402f8d35005e02bc035806880bf001c6ef805f02e2029202fc109006a369474f80b700be02640208e9b036a02940418143000e377c70680bd000a3a74237805d021a06c474b85d70d1a4644748410d82b2001c0cb834f03623a5c18c8260806b001c6ef81790069042604c80830286033e22b81b31b49026602f80051d3a010474d83a108de04341f981370292026405780b51d2600642ba4099800a3a740208e9b08de0e8404c8137019e1ba436580071bbe017403f80432166) (ReplayFast.packedGroup 6 0x2e269800b001a007c11d82008017007c00584d7001a35cc01e8649093600fc6278f2b01aa3dfc891401f8016135c0068d7309aa00f4324849b003e013c62780d500762db4259404f89a2076401f823f06c60134087403f980e04fa00fc00b01ce007c32d864d034602da00fc4d7001a35cc01e86490936313c06a8b6d1961002e006820b0452126c01e800b0c920034795803f023e1eec02780590962192401e811f064616fc34781d109ae13440ec800d093608ec0658f0b1e56135417b867d003e098c05d85bf0ae609941e285e9096a3c7c22e85f500de34ac68b8d251a32078468d406f80de396472f8e5b1d2a31d2037c06f04421bf48248f2d0e2e04446fc80b1056501be14a82a31ccd016601e800b189e192401f8229023e0c8c0d480d2809f00f4074814e807f002c01e8b16803f006c087400b801a126c7de800b003e009401f813f0462002c3bb801e807f08cc6eb401f8c36192487881b100de35c2005c00b0cb2003401e864905ee12d41f283ff1e7a43c40d881a909921f643dd836109e604fc2208301061a11c40618333072e328c13c81a3195e0fe457f902e801b135c269849b003e12cc006803f04520cb48a2400d8b7e126c00f84b301960fdc065804f1486114402c8667027e328c186800c80b3134426a814a809f126c01f84d1037a013c3249126809f06f430d86591f8e15448508f3d0032118201fc01f09361dc46b984d50196013a00fc5bf007e007c0658049051d00fe6b9803d0c92126c01f8c4f00b202340f68352811b016401e803f189e032c2588d73011a026c2af87b30052031c2688493093611742618cda8137023401e803f189e01642ae8402811b0484324803d064606c46b84059807e00f432485ad096200ec8918708807f0484065807709620bdc25a838f08520d8401f8059011a009c1cd828f20d61f64180860701861b2c2e681dd03be0e5c7e383a4811b196424d809b011a19246c8409b86c204fc32c864905ee12d42b9809b099e3cf4006830d03520e5c651830103ba0fe414a91bc81371964046c44703620032027c09b0b720af403b8684807b0b3416982d5011a00f402784d7196200a408083af224500f626b808d007a0b5416982cd0936013c658810102ba1ef2046c08d09620562046c2d3009d00f6169803d009f032c24d85bf011a1dc4027828e807b187c065803d1e15058616982d50e8600a201ec4d121ae0b3401e90770cc2187c0b083850c92032c24d818d224e0a320b0c4d702c2198406581d902e241dc0c68121034638143a4831882e3135c0ec861f0c92126c3ee416185aa0b4c014816107960e2c26b912303b10586185864909360ebc0d284ce82bf08fc251415d83562f020acc2d305aa0c5a0a7c49b019607a20a5c2bd0cf9043e176810e8293072c0ff4143a10a0d045b1405fa07e017c3134141930e174c4c2413d869a2f3204ac147012904a633186650cbe3c4c1a681d9025212740e74129869a198c332865f1e26076409486c10a861c3a094c6630cca197c789834d03b2067c094853f19d504a633186650cbe3c4c1a681d90a8604a209bc5970b3629ea099c2871f8e091a094c70f0cc6199432f8f13069a04cc094827f03b21384521824c82670d3433186650cbe3c4c098c4e303b104a61a68109069a198c332865f1e26076433186650cbe3c4c0cf911919fa150c29f8ceb0e1e111c046827b029e068486b81a3096212b41758225055207d208ac5ab091a3d8a086cdfd1a4204a46ea410b89c60d4204cc86706a2026442e84e710aa042c42f859f10c600ec4228fa1109a218416384d510ae4444054854f0c2221642da8fcd1faa441c28c8f8d086e1434255882a821702647ff885c81330d4404c88630b4a139c42a4099807621141a884d510ae026442a859b10be3e8431f84e320b22134054863d02161434415884d058e214c430854d10ce086c82785090daa07dc0fd8859092a20fc32c87dc82171464433410980760d22081c50d015103be19a803b09aa139c02a40e1a0b23dc41b540538aaa014a060c5c506ba40d416386370f8a1f2c38f87970f4e1b947a685af074603041ba817b0d8d02261aa808880bf033402f40d98aba08aa049c1330125014601380508023162400840bfa352183c8294035806a386a05eca75017a033c2758a7f066211fc05f8d7309aa29bc53d80a914b6258c53c885507060ab41b78c16819f006c53e40bfa2223e847b9801b123102f653a80bd14f61fec88888d6817b29d43fd80bd0bd2287c7ff8880817b138c46b40b7865a25b2036c63f0ce2195c0368cc680a718fc029856c816b0cd41e440ad8a86124a054c0a90036139c55240a9815a2a940548a73016a280405b85a1153d02de01d83d9135102d6056804d154902b60548fff015a02d455140ad815219c42da84d51f9a34bc05640a9953a3d442758a9d007626a405483351ee202ce32d84d500a902a605484eb20b202da054c0a9015b02cc54e80ad153d02ce26a80b3017902a654f8aa31892167c0548aa4817b13ac42d40b789aa42bc42d8a011506041405b8a6114022a9c1878f21168a23ac0f786fb0f961cfc05e8f2706e617b455140bd94c22804553830f06d61c9c61681fb1ada259a05bc3b3154e0c3c3ac8a8e816b139c539859f153d02ce54184e714e616d43388fa11f9a)) (q (ReplayFast.packedGroup 6 0x3e4c391871d0d7e3c0433f85af2066125427b84370a2213e456440338cba033c332803317a229ea019c5bf02961f944bd854d0b8a053c4ac82c70065053e3308148829719840fd83c713f605267b880ce806740d41ae879302921f143e581fd03f21c7c37282ab0065052681a90bd168905162dd8a748283050433280cf20b205142dd8a75026e29da0a2c0e7019e41641a280c107d621520a0c331019d04f6521911f033902de25b80b68243133410b411f96be165c5ab4113955e07ec4d7406d83524582018c03b00da16d401885e716fd00c601881b11ae619c410290f1056a1fec1ab40ff85de3a9a033cd5f1c5604ac73f40318b6a019c018823b19ed00c633880310cad019e33880670b6a18246c38cb680cf16d4338860900ce109c1028fff0805019e07f85b50ce234e403383470c1211242da8fd5007635cc8838efb00de12ca07fc5b507ba3f5c2b48d7302260c42033c6710496019c12640c1868a010a019c033018103f6019820281cb00cc85340e18066095206fc0330b91035601986b8819700cc2e840b7806640ba058cc6f02ae0d42055cfff07ba444475e80e50ff616ac277408d986a198464f40838a1a247203fc4c1207d01f6134826d1d0d01ee1d783b70b29017e0a2805e80f3184c30d85e3003616345d8844280df0f742dd85710ff608140418386807b199422d84788067006c019803d00de01fc046850d0fcd00f640584eb011a01fc03e803d0a1a1f4201ec08d007602ac03c803d015101e603f81b7011a202c03d807901b605fc3718f45184614344138fa10fdd01f6046807f00f201f4137821d0e82143450c87d080df02ac03787df00de202c28684e3105101be037807f100e143403a80a880df01bc286807e80df01bc05b407f81561f5a037c0ab006601bc3eb403380661fca037c07f00fa16c43cd86cd101602ac037807b00f202a41c884ed0fd2042c0db80b0816f202c27188248163036c0bf40ab901600cc27187f3016e190c05880ab00fe01f405480cb06b20cd47568f0d01aa0c6a065c07b00fe037c7288e4d03460cdc0658e3881bf06a403f80791b723b0c0c183371cee032e0e08098816f02c4055807b00fe01e4189836b0fe61f8c40687eb06ba39446dc818b17a2201c15682c31d7102c63f980b70a222034058836b035601ec05487eb06ba318472581c1068e1f32058c0ab0fe61f8c05480ab01623c34065873d1f42201c156837320520d643e685bd01ab07c412d40cb80f201f437a826f1f42201a058c80d0fe602dc0d5807b00fa02c41b587eb06ba390205bc0a9101a01f406580d5016e01e46d581831cc61fcc0e087cd01be0dac3f5835d1d65037e19b8eae81ab13543fb880d0a3202a2065c0ab04bd031e25b82d0816f02ac12f807b00fa391405b807d00f6391c0638829104a19a42e285d31c82209c400867101c1031e03d807d1b0a11342988e42816f01ec03e8e45016e19c42f140b79b0a1f6403d807d089a390c054853519ae38ba058c07d00f60cd471f40ab80fe02ac03c808f09ea069c6c680b71b8216fc230912309aa1fdc21084b71b7902ae04780c701560d5403c807d17da2f442f140ab811e36140d4808f016e02ac05888290a12207a063c0ab207102de0478355035606940cc40b180f201f46d68dab0cd2369a055c6591ada081c27388070ffa16943fa409b83320694675403380660236271880a80df1f4c3ec4033815200cc28487f88067202c01984e70fea167c82c8800806701bc046803b006602a2036c4e709aa01b2019c6590066143409e82710fa900ce1a28032811b1a74037c8070cb243ca02cc6790291013e16086790d6d010e1608679009e182402c812506ca010c16084331b0e290c00d806f01be176c0d48c2911e901be0e98cb280b301646288043058209341258ddd044e013c5bf85850afe2fec03780df034a06840e981251ae208442ef858706d2319a037c13f024a06b40d18a9318de0d3c38484af0d450166160806f00b224ca037c1a305822a4c02cc5e7043d010e16086790bd204947d087911eb60ff4320876d04be01642038a43118601bc02181051c2a387c7088d8b00ba02341f780aa811b09a402e897907d202aa021ca8714de0494203825f011a050402185e71dad010e092859b0af2260c0028233008502365218c930af200141fd807680df101c50289fd1486097c03789590b362574603804280df324c1f689fa80b31e447d0876d058219e42198609009f0e640d186f0807f16dc302403d8a1a1f52006c0cb001a4244005803f007a0daa01fc04f007b134c268803d0d0212c401f404f8962134406584d309ae003424d868300ee00f407e80d709aa002c084801b1b123afc69e804f08223b0426384c3183e336c891404f90aa2b4459e8b1d143e12f44e2403d89aa003426b800b007a042400d8d890df100f60e587bc801b135400680fd01d203ec26b84d30016126c027803d0c8a339c03b813f1f9e0b5c0f387dc807b003407d84d709a601dc046804f007a00340c084d7034e134c02c806e811b134401e84d30925016602c804f0b4501be2ee849910a90166258800c809f135c005810905760f6c26b800b021200340c382bb0302032c0d483950cc23ec201fc493191100f615e800d0b72061c0658fb2803f11cc07f400d8196433a003c36b000d) (q (ReplayFast.packedGroup 6 0x179c08a867d22e6040c7ca40698076014427084d307a202fc32c804b03b2139c087849d17920ecc67e80751b3a01a404585c7084e032c1e280a0819708a47e385e11762053438882351ce5028689685dd17623a040678e60811700ec32c83b3002e0124675881d0a5206c47e2406987a2367401d8659076612745e4848d03760af402482af103a14a4007806880eb00ec02884e109a60f4402584e7021e2f2403a8f77037501d6273803b01a9014605f84d307a201d4028848d07aa06ec0458659179212741d98bb701d2061c460802919d6206c11281b10bce136468783188117139c26984e100ea014405080f5002a10dc2239069156e14245cb8f8d173d014627384e106a20f4405f803b0cfa022c32c8bc9093a0f3488b80e900a21e740148aaf162a032c2ec408b89c2139c33e835107a202fc26980150a5a03d4083808b0232230409784b31b42125430b861d0c42089466581370bba0c9c21380d8826f16345d88df51d0614240938b53210e2e7a097c4e109ce19f4269852d01ea02fc00a81070232022c07481930052199c1d4854508821c2c14882410bc61b3c6764119817e139c83490770bba2ec40c9833e820f139c00a80bf07a2118c80a8f2520d22ea47f882e705210356468809189ce13841e88bc901ae1274048825309ce0354083873d19a23f62083c4e70e3e0b7c3aa8212817f00ec27385bb0b7e16dc270801b017e13a42698aaf135e00ec02580cb06a103560fd917d1fb1032e24e8ac1015229ac4b782ad03f645bc81440bf802a13840444097802a022628480a8810b06840ca406d8cf61cb41a7852503aa046403681b10352005480c8549131a15ea032cfbd05c500f639681d50079014e3218656802b00540298a5e80c715bc0194053810a018c3fd8053152205240198b790109014e2258c46802b00ec0328085002a138c054401580a604bc00a899d108a14bc0444015802a014c0428097007600c44eb40978076005402989d713b6021405a89d90292042a00ac03b00a600544ce80851f42041c4ed4015802a0214029803b0282276a044ca9b06ba014c4e489cb017d005604b812501122a6c31b80ed00e2170415380148113021405484d50111025e0298065012d02262978a9b00a600ec42289cb026d014e029806589d60212029c1450112019404c80d503822a6c04282c70c6e0d740658c05235207dc10c84d51682139c0294145811201947ff814a8113026406a81c101122a6c04281fb0196053c0a28141147105162b082d9010a035429780b39ee20cd427380b280cb022404c806501aa070454d81fb028a032c54b814f810a3e844ff414580ca041e0a0808480cb026406a81c11536021403282c706ba30fc8d4873b09aa3c045438c0d02890196083808500ca28d4273810a81ab0354054414b820e28ca044c96500c6003408380888293139c04240cb858e0d7434b408980c602244b28355153602640658a23097a035c86740cb811202640e08a9b0a3231844ff408992ca035404c836d00c62cfc0448a3105ea0b1c3d4872b0df61c7c39f8bdc8113032c06a806312ca021419a84e701de04fc0448076825f135404240cb81aa02640838a9b010a032c4ad8989058e0d748d484d512fd042e2cf8032820f035408380851ee2196c27580ef0109041e3fd806281ab138c04240cb840e018a042c01b1531020e15f820080e716940194063a32a1394031810b2329018e8ca80630109019651980311471018e0a48a990296020c06d91950a5e1c6c2d38073036e164c14d8f290c9e11f488a82970f621ebc3db82c905961b847a4869917ee04d409786f300c601940bf81630db61b7c36e8fdf0196041c06a811107ce0d9c290860a80e746540398ae1222216a4572408380760524041414b8292006c498414989c646520a0c5a509ce00ca039c149028201340394149866201ca0a0cfeb007617fc039408589c200ca039c01b00e62a62041c01b13b901ce27184eb09aa020c0398a9a8107020c59f40738076269c054852d010a01cc06d88e880e7139c28c8033007641641a2889507da01cc76a4085810a146431a84e70066143446c81051e9a1c747a484bf07da05020a2cb4100622d1a0a0d059125903962cf85a9156d033e2bc82da815f02bc07240bd958a2b042e28abc8067033c271803280eb00ec025403380660bdc06780bd0ac213ac7b8865b01dd00ce067803320b2296c53f80a913f6051442a81c118c2146403a8a6e826f0704630403394ee00cc53f407589aa033a019c03312c60504067807509c6465a03ac137019e13ac1fe8b6710aa296c2e083ad00ea0dba0a0c0cf029243ac53d4137840e04dc53a4033828229ec01981498b2e02f20a0c03321d6033a019c033028229d409b803b05ee18cc06784eb10aa03044d98f93058e1c74780872909aa29bc84e84e3060e2b2c2bb8a948067050453a803b00663c9c0a487c4806700ec067814114ea165c53d867106ba00cc2e08601054e0dcc39e81498e3e3e4c4d241418c66033c0188a7b0b96050415680148283050452d414589d6033a0a0c0cf0066311c30a8f6c806700cc01d89a4806705142df803312fa0504569814f1442052453d82610ee50526332865d17a2033a019c1410cc200cc0a58149141d052e0a080330b6e29ec56785c50a9a16fc4b982c70c6e) (ReplayFast.packedGroup 6 0x3ac0348c0f00020a5415987170e2a41248128ca7010e369a034c1c31b6239946488de280b7006400b84d509c6180c2758365089210841218691007612c4256845707be15cc381806917a2022c2f4835704ca0dac47b82bd0266056c1188c0f01d6016c000829505662f943898db9182636ea075cd3702e63a92045c08b162a206c08d82ea80d3320c0b98c8e80330f740048019028a083a00cc07107be10b400b8019044e03ac32283cb00d103ae00b8019044e08a401d80eb09ae115c1a88365011200a408e80e902ca05d40ca81cb02120cbc47240eb802e00641138229085a00ec0348089a2b638c40d184571b0101a6014848f08ae43342774019885a005c00c86170c42126c83e40199ee610b400b8069074e1084798800d09ae1124247845706ca0ccc03282470032407c7cb87bf0aba21c408e816505d501a67b980170b1e17042fc85f50be641947878d7508ae12c4034836502a213940ca808901d501a610780bf077601a489c86290c8e300419787891e0219b41a540318012063a00bc0170012064200bc1b7091a06dc33884d50062005c17b819908f600ec2758365038e03cc0d981bb111622bc162884510da227416385190606413c632821918bd06ee0dd89b713de02a44e6835d1fea052408283050f8d06ee31d82c7037629745a68b5906ba07046028577075906ee55880a9020a0b1c17b8e0f227506ce5438ba5170e27ac4548af70a320b1c082889a81e7029c54382f701e62ae4054851903760b3c29c87810efe1c7c7808b7d10de06cc61189028377146417b8d750c5a41fc3e287c90e3e1b2429c81bf058e46a47c98842802f06ec0e281cf07ba292400b81bc839f066427584d50076139c7b883350cb60f7402a41c59f4207120e3c3450ed907160188a03037a123405341bd837606640de8a41149e294c33884d5150e146423d84eb10a2030450a90830efe1e1c78086e5152a40a422a833c837b06ec0cc84eb06620d942738fa1172222c457e80ad03820d8c1ee80ee837717a40dbc1990012124a0d9c03b137106660048198833b213c05388508333138c0c8c3dd031f0b6c053820e831b025c037403f8b820a9c01f403387ce00ca0c5c40d0065061e209803283071044019417f882a00ca0bdc41b006505e620f803282e7105c0194171883200ca0b4c40f0065059e20e803282c71204019414987da00ca00ac505002903f6280801481d7059c00a40bd888a005205cc659002902de23a80b6815702e405e4095806202aa022c009012900de01b804481cb07541d540c18076030205ec46d01f9020e00480bd006501c60a480e5010600ec2858015094a01242db80eb10d201c415e83568093012408340839ffe083a03ec08300fa36a41338db280fb01f413540e5801200cc16d80e50b36083a072c4a52222041c00480331ffe03920aec509061d056e75c8e4909fa3aea09cc139006505664c684b2802f166c00b414f858e03d2041ce871b4609a474440438106053c073834d02b232940eb83510086056c1c0849682b733f48784159810624fc46e414f8cf20afc39c414d811e155c1aa8083001a083c2dc814d0136053a0abc1690029053e197834b015204dc0a7812e813702a40048033011e0d5428480150cb212743e1809b1e96435c0b4881b0b360b6a0a7d07f0a121f1c3e580150dca12741b98e330c1905360418328817b16943fd820e8037006c05e405180360142089c01b0225052e00d90e28287006c0a1404180360102052c01b0149052600d88f4828b006c4ea414180361c0209bc01b151504be00d89ae823f006c4c84119803625da08ac01b1331043e00d896e820f006c56040f58036282a06ac01b1011033e00d89f68197006c4aa40bf80362af2053c59b006502862818014813f42ac00a4097893a005201fc677007d024e29281b109162602048cbc9002901d61b8862680df13e400a406d99d60052016c525036206a4036802d130101a62178247095a0b8a026cd1109fa3552025c0a7006501260048072802f00cc004c4e709c2025c00484e10949001e00d8109021e0764003400982ce0022009ce271cf204ac6a7400980260024800804b09a6006c24e8501086e33ac2888143157a2b1455780bd0a9a1cba009c04b09a613a400985b71ade006c0848d8906d6029470d400987a22f24270809f0096134c2748013093a196401d864b00d201243fd83cd01d201bc0488017011e06340c98ceb0a020ddc0d8844508a6179c0f9802922e607b40268c2f086a343c004404d809a006c55b8bb100ea047c05083891e3901d655b8bb1023e02840828e011c52384c705815b1c3101be024804b09d206ec026834f00e901362ee801b02120cea024c4d30096192c01d83d1179213a432c8cfd0c7201240268d9d0b7e0534178838d1d560424104404d89a60f44274804b0c9600ec5e48639093a1964026814d16da0b5c313404d89a60f44274804b0c9601240dd803b1792024c06b8b3900de07dc288801b0099012601d8bc90cb201242948d9d1eed028652b85971495024624e83d1179213a422685010076005a045c3091a0501d60b3809a80d3127443587ac809b2ec44d790ad1589012e026804a80a3274406d8924809713a402884e109ce3fac01d805109c2139c05f84d30096043c0348647135e01d42d5809080eb)))) (q (q (ReplayFast.packedGroup 6 0xb64089802d0102073467884ad0a22183438687c704e600fc335402d891e19dc2db820f006613941a582d9021e044c0048007026e00b406a801b0b3a00d43338049030a06d429784ad0a7e1834036873f0f8e14741bc8d0501563bd2024ccf1096206ac0ca40358872301c63c40338012006c10780070b7e023c2ce80350066012201ac009011e083c29981448067338421c84891b0100b601683288037006c0198007026e0b6c0048148803701c4016801b06aa0cbc1b5803501e2154a01ac02d000e042405280348067191c038801b06aa0f9410785bf011e026c06c828f0452082c01981c91df600a425880f68067023c24f83cb0ab60ee403d85330bc5006e03483e5041e001c08781fb069604dc004814905b602142728075003618847c0401b80e201a4107810f03f60d2c04284e500ea001c09b800902920b6c1f28f4b0c1a006c3e3803300b901d60168329000e03d4052872680bb02e432390e50c4e0f2c05e80f8806700b41948007026e07ec28e8d05209e170433780f48037083c038810f00d207ec30687c71e960d2c0048007026e021427283510a5e052416d803302de017430d86230c2a339c03a80bf01760eec36b86bd0592037406f850f1a0a1704076801a810b083c0388069005a043c0fd832906960024003813702920b6c054814b209e03d428480b9012e2b9c7a58b1507960214014887109de055c7a74069807604ba016c02d00e201a4041c083020d021604b90e480df180c76d40698b6e02a4038850901720a2a02cc50901210046259807501d2366c0088f96808712bc0c0801700dd01060bf85c31bd1006626d849308b900360b981871a85002e0c5817b1a81001e04e84d509ae13440058019001a010c003401980821354004801901ce04ba00cc4d509ae022c004818f0c8a083c005849b02120dac1978cb900ca3a2c2b28ebf003202140bc81871a7a10947604041813a135426b835109a2022c004818f0c8a083c005849b00d200347a5805902120dac1978cb900ca3a2c0fd914b022a047c08c8219038201041638637180901662db828b017201dc02782c100b206a415c81b10af5027626a808b01270124107402d89ca00b2042c00b09aa0424042408b8ff601a2042c36b065e3b1203ecd6109fa358a005c4d500fa002c07d8070801701f400583e3196101f60058c8d00fa03a4038407d89ae002c01d87fb020101e67668d4303063b4a005c03b09aa1344107807901ae02fc005800900fa135c1a8812f021e07ec7c586bd0e4a059c34c813501520704194407d865a01c4269834f00f2263409f912f00e2134c03c818f093603ec074813f20f2178c0b0407989aa01c426880a909aa126c25984d31e9641dc32490d70a1202e40c78ce902ae129a034c4d500e1018672b8d310256382200bc0171db100c603f80a0805b01a4016803113020d3c0ea84e30cf60184083848b027a231c15a808480c300c4696403da23e04fa018c02d06fe01a2016c4d109c601c401882c10076138c01e852f02de0d3c05f85e3005a0cb411a82410286163c03c82ff041e0d2c2a6800908020e6c00d812f029e0b74391871d0d7e3c0433f85af0cd611c427d86ec805b0d3c0e98093005900c601884e30582179431785bb09c60184396807080c3186c6678cc28063138c018405180a2379c84c8de902e63fe467f405182d2101c6f4403d90d2035c271803d09c201c42718fef03aa0d3c2728a43032e069c058403d80fa138c06b867b068600f42a4832d00a201fc00c84b280a300f427180d706860d44270803b09a2018425986170c3a18843128097164a02740a08051011608fc11c856d0b220ba204ec4b30cf6152430e8fef08b23c3a030c03d0cf6138c2a480e500e10146028851d00c1022e033808b1a1a049c694408b81ae060c096810c807b06bc01e4089811239f40b98d268113061c0bc8d22807b035c1a184e306a214ec27084d1007a12cc30b861d0c4a2c94044801f011604340bd818b1a45022e09681271a0e062c684408989c2035c01e84b30c420d0c271803b047e290c7f781410ada0216039820e807b035c1a184e309c200f45218fef00e100f61a184e306a201a401e8363024e0d8202bc179030e015a03ec1d500d3138c0384061819e036c065405f9b6e3adc1368e8c804f38840938e6e802f3b6c27e8e4e80030f7400c84e3000213ac00b832b0165005e00b80690031005e00083df002e009c438845719ce059404280d2804f006400083df011613ac00b863f00b6138c2b9858b0b22009c01d905900c23d6c04485e909ce13542fc82310052112413180470962154c189806f08ae017c0b2809d108233d40b9807c813b0dac001895702b6027406880eb01e7353c0b98ee881d705bc37f80dd09fa3ac46dc829317c9034671d8e411b260a4c5f3409d9b8a37cc6f78df10e0e372a030c4e70925009e01381ed03d6078c030907b0139022e00b80190c7e126c77d8421206100060048000810f1124023406989aa1082000c019002e18fc623800080b713ac1b240018032138c0008492801f12a403982f2800312b4224800101fa06ac0374001803219c41ef805b1ee2005c00c863f09aa1084121803b09d640c40d387d309c60d9434884b1095a17a422b857303520f2c5e8802901760344893835704ca0f8415e800f02ba) (ReplayFast.packedGroup 6 0x23943348d4680a3001c00484070106033c30b84b307763fe400680da808b020c03d81a3034a00ec00484930b6e028c067819f0752185c050812901ae01144728c670a2a034a01ac0830012001c03b8035080e038c6c3836501be038400380770106002401a840701c6361c06f836500a205a470e4051800e020c01a80e31b0e01dc004812700a1037e70f80df1cd9038e00380770012101c00780e502e2038a072c009030d038e70f8ecb1cda12c406fc1271bd100d60048c6f0962469401a8171001d00d60048c6f0962469400380770f4200d2065c00901be01dc07280e30196029c52640e38012039c03b80e301bd039e00480df019e02ac0538b5881cb002406f8083014e22ba071c10b1759032e25a8149020a032a06fc0771571032e2038e1e80ef002403b408f858e0d748278c650a960c0a03bc0a500de198c03d80cb00ee023c06f8c890962066a06fc07b01bd01de06c849301060294037866101b23fa403b8095014a01bc330803b04960934113812081970374052806f0cc2036403d80cb017f124c00740bd817e02f2070c1691cd5032e0b180070106024c065818702f239b468e8a430b39037e06c849281bb01ec05440db9d963fe46a0402b805626c203ec5130151016e03e8d5702e63bba00dc05b0035014e029801a811b023400d403d807a0c4a06cc2430035008601e802081af00f41eb40d5986a006a05ac0b50035034e01e830e81a300f416840cf9eb6006a065c03d05e5032601e88f6818f00f470740c5807a18b2061c03d0435030601e8956817f00f441740bd807a21da05dcbd1003502de339801a8167194c00d40b18ca2006a055c6410035029631f801a814719c400d409d807a297204dc03d06d5025601e82c2812700f40ec408b807a21b203cc03d10dd01be32b801a80bf00f458240438caa006a01cc03d11c500de01e8a6480632d6428a8b4c805700f44f389a2804f006c19a8347034e06bc018400f8036139c00d84eb001d005e5218b34801f006c013800709c6005c007802b1da63fe4006400f803600f427180270c7e090c01b865707ba01ac769800d148612240be800f1cdd00de00d84e3000e009c00bc091002e00cc03740278036009c00384b10056136c31f8d790cad00ae00d800709b6138c00b8733064a3b6a013ced302d212c47664017804e002401586d1000e005c26d84b100f1005e00d84e3007a005c737802b004e1b4409281d9034a010a015c017034239ba00bc009004e350c09680e31bd612c403181af0992136c0d3801700d9009e00d84e7024a00ac01b8027223e37aa01bc01b09aa006c01e8125034e00dc0158e6f197e138c2738a43118603bc0ca8fa1016a0bcc08582ce806f006c273911e8057006c0158643024a32fc01b81a103460c740af856b01dd00de00d85590057006c271801b007a04940d081a50346388476d8ec50056290c26e842b018e3b4a015c1251b6e00dc015803900ee10c47664037807a36dc09281a31d8a07640b7808b000a08cc11b8e8d1d6e017c01b829717ca045c76e408b8342388409281a31d8a0bf4150819f1c9e030c0d28edb09123b340458e8d047a301c6d7842b016e3b4a045c2fd01c2028c1cd839d0dfa3b4c796842b080212d4088406b800e41b200cc0a90382142404b850d0bd204945e183dd0b76006401e85bb07ba01ac3fd857d22f6032406281d911c218543dd8138810b006c01e8130810713ac00d407b89c6006a039c3350035013e2488169191d012e025818700f5012e6af8d5b09fa344a01ec0830002020c1ee804f003603042739059007a138c081804a809f013c00d808307ba13ac273905900e622ac05388b080e701cc37b401d804600741044083803600f427380e709d60cc41a29059188e185c30a8083010a022c1cc856909660dec31c81548117006c623861709ce13ac045911f0965022e00d8c470c2e12cc00d808b06fa311c19880830c260d1482c803d09ce039c27586750c72082415a837a8117006c0428083188e185430b9059068a0cc401e84e701ce13ac33a83930cca12cc2b4863906f60822042c01b188e185c1a2905909ce138c0038407010a0b0424986d900c5021600d8c470c2e41641a2833109ce1b646bf408380360d1433a8bdb034625b2040c007027612ea030c06102ce05a4699403d80360d1401e407d82ce05a46ae407182f205c40c38d52809b0174026807102ce01ee03e8d1480e33bc427e8e52809b05e40b8804c80bb01740bc81711ab101766b181671de500f600d805d0cea195c30b84b309ce263401e8791000e01c201ec01b069e00f45e8801b09ce138c2494075892601c62038062807b006c02e84e709d6187401e84b280bb006c1a7867500ba0ea4623405d80360d1402e4069a0ee001c18b8ce703da400a02ec01b09ce1e442758ff908aa001c84c805d007f003401f405d9a8200040064049913e22d428c8a86806700cc86288a680671474019403f82f23b4a01ac16902ce3502019c515111100b60038094803701c43fd807100d20d2c01682d9001202fc00d814d0105006e107854d05b2006c0038137021e044c054814b0a12025c57383bb0dae159c3b7860a805b1394004801b012616dc33b848f005a3fa422e853300ee10dc27986671996064c67883b5096500b61078033021e001c09b834b0c6a)) (q (ReplayFast.packedGroup 5 0x640b881691dcd006677181871dc1005600a817102ce353200acee302f23522001c07b000e000a008c18702e6358a005c04b002a05cc77a4003800a00240a98043014a000c2db81a50022067c03680191486002c665844d06710066002807300761194231843702ee41dc0b5870b09e605a42144011800a000c0d28073034616dc021803b014a38c48ad84ad22ee02ec0c28cdb00021182001c009015a02940d185e3034a000c005843b0032025c008400b800a054c0cf8a430016003200cc00500e600ec21d845f02d605da001c00502a606942f1807303460024056804303423ffc05284b1091238c440c84ad07be445c8bb802100ca07cc0348095013e01f404c85090a4e000c367898e801f01cc002400d80e2016a002c07b001200340418007000a00ec00c80b500a900360038083001200640068561001e001200cc0050cb6014a007c03b00a90036006802d015200240078163017d003e00480a9001e0034016801d0032017c5da81c10292101c1ee8e6d006a024c603863080330024007800d005a00640a48ab48033003c0548519001200340168018803b0024054800f001a00b445888bd0292146400cc40707ba3b543018091131a01d2007c00d005a2a1c0078b510012042a007c09d001e223c0168b61000a0bdc0048018801f2a1c04e802d001200740e08a8902c6172c00780ad0bca39ca00ec009150e00b4085888c801b0024002803b003a003402a8cc100fa00c2006c0050076003200ec0050076180c006c0b900a900160048083000a0364016800d0076033c055900d0246007415e8d7e800b001c0418004802b05e4025400b89b620640268014800b00340918025035e01fc0d3802f0cc200142f18cdb0016163c20088191b8e1172005c00d0246009401780cd035a43c403f80b10c4e001405b803f0b020024249800a800b00340918025004600bc05881ad21e203340d09155007e08b42f29041000900be0068123004a008c0d081ad22aa00fc03780a5045a17942048005800a234c0628ec91a7a37947608e6908ee0a8c017812d015d00fe003800d0012403201ac49300c500360048035001a03543308ffc801b020c01a8045041a00b4024804080170034007800b007e036a024cc07008b00d4046804500923f542b88083045a4512024c5bb0069011659c8034808302546bf40358076020c01a8845000e032c03d80411116213c045889d0a32023a020c03b010600d44228009000e032c03b807b033a029c03c8049011d00d60048007019601dc01a81a3080e011402084b1028e018a020c00f000e002420381a5008201442f280a1091205c476840a198ce) (q (ReplayFast.packedGroup 4 0x344006800b00460374008851308820054006800701a2037400580110a26020c00280c300ce05cc0b48d588023008405c806d031a02440c490a2801b002c0418023000e00ec06e852f004206bc30184930172025c01682f9008e021c0b584b302b204e4006802b0186031c0dc80c901d2445c6be80c103f60182006c00701ba14bc0058603012e021c011803b01720be40ac81390966011c0b58083013207040dc8039013603a407d802903da40c42f380ff006d002e04180dd0a5e001c0058603012e00f400380230016037429786030172005404181af0136003404484b10022030c29b8030802b00ec17c4011812e12cc0358ff90039002e00380830046037404d800b0c3a188431284ad095e128404b849f00220344289805d1486009400a900302da0324533804e802b020c00584ad095e005a008c015004a400c53380188017001c04180dd006a004406880c3007e022400681b90962032400e8027034e144c0ca845100150076017801d003d00fe041803d9ff20562008c08301ba026c0088ff9003100460088088806b008c003803b09b600f417c4011806214d40088ee880633b9c0b98d4c805f022402b8472800b02040024027804e0012012c2390009008e05980048043010c0024003800a054c0018084803b061c0bc8d008033) (ReplayFast.packedGroup 3 0x1e001c04d80dd0002000c00281a50012101c005800d0a2a067c036400b8002037429780830126001c0d280050006026c01084070016003428980b900da06340c08185089e0242006c0f31dd212240b48ee48017001c546400581ba14bc0008005018e020c3fd8092800b00040018009014e0312000c00901ba002c000801b131a0162000c00b0002003400580830046026c0038019000a030c0088ccd002a03ca008c0dd0a5e001c019801101790016003800b0032003404180dd013607040dc809d002e00e400880050a26004a00bc01701910066011803b02720d8c17c4017800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36402 : (runProg 6 (evenMask 217) (s36402,get4 s36402 0) p36402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s36402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4403 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R (R Z5424 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6104,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2926 u116 116),Z7201,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z247,Z4846,Z247,Z247⟩,⟨Z1118,(R (R Z5551 u29 29) u93 93),Z1118,Z1118⟩,⟨Z2047,Z6400,Z2047,Z2047⟩,⟨Z3318,Z7473,Z3318,Z3318⟩⟩,⟨⟨Z487,Z4985,Z487,Z487⟩,⟨Z1361,(R Z5648 u117 117),Z1361,Z1361⟩,⟨(R Z2342 u110 110),Z6741,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3506⟩,⟨⟨Z679,Z5278,Z679,Z679⟩,⟨Z1638,Z5835,Z1638,Z1638⟩,⟨Z2655,Z6898,Z2655,Z2655⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z5453 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,Z6176,Z1845,Z1845⟩,⟨(R u121 Z2961 121),(R Z7252 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4885 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6472,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z538 79),Z5023,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1392,Z5693,Z1392,Z1392⟩,⟨Z2418,Z6785,Z2418,Z2418⟩,Z3566⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5325,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u1 Z1672 1),Z5854,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2674 52),Z6939,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4777,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5489,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1895 u38 38),Z6248,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3047 121),Z7334,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4928,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1226 84),(R (R Z5584 u29 29) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2219 108),(R Z6560 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z580,Z5042,Z580,Z580⟩,⟨(R u84 Z1435 84),Z5790,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2497 108),(R Z6841 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3617⟩,⟨⟨Z777,Z5358,Z777,Z777⟩,⟨(R Z1736 u42 42),Z5960,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2825,Z7024,Z2825,Z2825⟩,Z3880⟩⟩,⟨⟨⟨Z152,(R (R (R Z4822 u29 29) u93 93) u117 117),Z152,Z152⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5514 u29 29) u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6320,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z3201 126),Z7422,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4965 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1319,Z5626,Z1319,Z1319⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6652,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3452,Z7769,Z3452,Z3452⟩⟩,⟨⟨(R (R Z623 u15 15) u29 29),(R (R Z5222 u29 29) u93 93),(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨(R (R Z1574 u15 15) u29 29),(R Z5815 u127 127),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨Z2560,Z6869,Z2560,Z2560⟩,Z3666⟩,⟨⟨(R u1 Z823 1),Z5397,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1757 102),Z6032,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z7107,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4413 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5428 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6120,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2930 u116 116),Z7207,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z290,Z4869,Z290,Z290⟩,⟨Z1124,(R (R Z5556 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2055,Z6416,Z2055,Z2055⟩,⟨Z3322,Z7515,Z3322,Z3322⟩⟩,⟨⟨(R Z514 u15 15),Z4989,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1369,Z5672,Z1369,Z1369⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6757,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3524⟩,⟨⟨Z684,Z5285,Z684,Z684⟩,⟨Z1650,(R Z5839 u117 117),Z1650,Z1650⟩,⟨Z2659,Z6906,Z2659,Z2659⟩,Z3775⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4671 u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z952 84),Z5476,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1851,Z6192,Z1851,Z1851⟩,⟨Z3018,Z7264,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),Z4889,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1184,(R (R Z5572 u29 29) u93 93),Z1184,Z1184⟩,⟨(R u121 Z2126 121),(R Z6496 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7636,Z3359,Z3359⟩⟩,⟨⟨Z548,Z5029,Z548,Z548⟩,⟨Z1423,(R Z5697 u127 127),Z1423,Z1423⟩,⟨(R u79 Z2434 79),Z6790,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3572⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5333 u29 29) u93 93),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1692 65),(R Z5858 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2683 52),Z6975,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5496,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1951 102),Z6264,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z3060 121),Z7344,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4943,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z5590,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2224 108),Z6580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3422,(R Z7740 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u108 Z585 108),(R Z5046 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1443,Z5794,Z1443,Z1443⟩,⟨(R Z2504 u110 110),Z6848,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3633⟩,⟨⟨(R u79 Z785 79),Z5382,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1741,Z5976,Z1741,Z1741⟩,⟨Z2829,(R Z7058 u28 28),Z2829,Z2829⟩,Z3885⟩⟩,⟨⟨⟨Z163,Z4826,Z163,Z163⟩,⟨Z1079,(R (R Z5518 u29 29) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6340,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,(R Z7444 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4971 u29 29) u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1328,(R Z5631 u127 127),Z1328,Z1328⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6680,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3470,Z7779,Z3470,Z3470⟩⟩,⟨⟨Z632,(R (R Z5229 u29 29) u93 93),Z632,Z632⟩,⟨(R u79 Z1585 79),Z5820,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6885,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3692⟩,⟨⟨(R u65 Z847 65),(R Z5402 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,Z6048,Z1770,Z1770⟩,⟨Z2878,(R Z7130 u28 28),Z2878,Z2878⟩,(R (R Z4259 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4457,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z5434,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7228 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4876,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1128,(R (R Z5560 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2073,Z6432,Z2073,Z2073⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z519 u15 15),Z4995,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1375,Z5680,Z1375,Z1375⟩,⟨Z2401,Z6771,Z2401,Z2401⟩,Z3534⟩,⟨⟨Z692,Z5296,Z692,Z692⟩,⟨Z1654,Z5844,Z1654,Z1654⟩,⟨(R Z2663 u116 116),(R Z6922 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4743,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z998 84),Z5481,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1859 108),Z6208,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4895,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5576 u29 29) u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6512,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3376,Z7654,Z3376,Z3376⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5034,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1427,(R Z5701 u127 127),Z1427,Z1427⟩,⟨(R u46 Z2456 46),Z6798,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3608⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R (R Z5339 u29 29) u93 93) u127 127),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u65 Z1700 65),(R Z5864 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6983,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4808,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,Z5501,Z1027,Z1027⟩,⟨(R u102 Z1957 102),Z6284,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u108 Z3103 108),Z7364,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u65 Z430 65),Z4950,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5596,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6604,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3428,(R Z7747 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u108 Z590 108),Z5054,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1544 126),Z5799,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2524 57),Z6855,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3644⟩,⟨⟨(R u79 Z791 79),Z5388,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5992 u28 28),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2833,(R Z7072 u28 28),Z2833,Z2833⟩,Z4023⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4834 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5524 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6360,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3301 126),(R Z7450 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u106 Z479 106),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R Z1338 u122 122),Z5635,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨Z3488,Z7803,Z3488,Z3488⟩⟩,⟨⟨Z653,(R (R (R Z5234 u29 29) u93 93) u127 127),Z653,Z653⟩,⟨(R (R Z1627 u28 28) u30 30),Z5825,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6889,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3719⟩,⟨⟨(R u65 Z854 65),Z5409,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,(R Z6064 u28 28),Z1787,Z1787⟩,⟨(R u52 Z2897 52),Z7139,(R u52 Z2897 52),(R u52 Z2897 52)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5447,Z917,Z917⟩,⟨(R u52 Z1830 52),Z6152,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u121 Z2957 121),Z7247,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5564 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R Z6456 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z529,Z5000,Z529,Z529⟩,⟨Z1388,Z5688,Z1388,Z1388⟩,⟨Z2407,Z6781,Z2407,Z2407⟩,Z3548⟩,⟨⟨(R Z702 u110 110),(R Z5312 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1658,(R (R Z5849 u117 117) u127 127),Z1658,Z1658⟩,⟨(R u52 Z2668 52),Z6926,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4748,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z5485,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1885,Z6232,Z1885,Z1885⟩,⟨(R u57 Z3032 57),Z7301,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4900 u117 117) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1208 u20 20),(R (R (R Z5580 u29 29) u93 93) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2210 u44 44),(R Z6536 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,Z7699,Z3384,Z3384⟩⟩,⟨⟨Z574,(R Z5038 u117 117),Z574,Z574⟩,⟨(R u84 Z1431 84),Z5705,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6818,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3613⟩,⟨⟨Z771,Z5347,Z771,Z771⟩,⟨Z1706,(R Z5869 u117 117),Z1706,Z1706⟩,⟨(R u126 Z2813 126),Z7003,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4818 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5508 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1966 102),Z6304,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7411,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z443,Z4958,Z443,Z443⟩,⟨Z1288,Z5619,Z1288,Z1288⟩,⟨(R u108 Z2273 108),Z6628,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3443,(R Z7754 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z599,Z5210,Z599,Z599⟩,⟨Z1553,(R Z5806 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6860,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R Z810 u72 72),Z5392,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u106 Z1753 106),Z6008,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2848,Z7077,Z2848,Z2848⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4841,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6376,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3305 126),Z7458,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z483,Z4979,Z483,Z483⟩,⟨Z1353,(R Z5642 u127 127),Z1353,Z1353⟩,⟨(R u46 Z2304 46),Z6720,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3500⟩,⟨⟨Z663,Z5253,Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5829,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2623 52),Z6893,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3753⟩,⟨⟨Z873,(R (R Z5418 u29 29) u93 93),Z873,Z873⟩,⟨Z1791,Z6080,Z1791,Z1791⟩,⟨Z2914,Z7191,Z2914,Z2914⟩,(R (R Z4391 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4405 u29 29) u93 93) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R (R Z5425 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6108,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2927 u116 116),Z7203,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z268,Z4847,Z268,Z268⟩,⟨Z1119,(R (R Z5552 u29 29) u93 93),Z1119,Z1119⟩,⟨(R Z2052 u38 38),Z6404,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3319,Z7487,Z3319,Z3319⟩⟩,⟨⟨Z493,Z4986,Z493,Z493⟩,⟨(R Z1363 u28 28),(R (R Z5649 u117 117) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u110 110),Z6743,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3517⟩,⟨⟨Z680,Z5279,Z680,Z680⟩,⟨Z1639,(R Z5836 u127 127),Z1639,Z1639⟩,⟨Z2656,Z6900,Z2656,Z2656⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5473,Z943,Z943⟩,⟨(R u108 Z1846 108),Z6180,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2962 121),(R Z7254 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4886,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5569 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),Z6476,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z543 u67 67),Z5026,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1393,(R Z5694 u117 117),Z1393,Z1393⟩,⟨(R Z2423 u15 15),Z6786,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3568⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5327 u29 29) u93 93),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u1 Z1677 1),Z5855,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 Z2677 52),Z6952,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4779,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z5490 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨(R u121 Z3048 121),Z7338,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4934,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1232 u72 72) u87 87),(R (R (R Z5585 u29 29) u93 93) u127 127),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u108 Z2220 108),(R Z6568 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3413,(R Z7735 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u108 Z581 108),(R Z5043 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1437 84),Z5791,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2498 108),(R Z6843 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3619⟩,⟨⟨(R Z779 u15 15),Z5360,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5964,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2826,(R Z7043 u28 28),Z2826,Z2826⟩,Z3881⟩⟩,⟨⟨⟨Z156,(R (R Z4823 u29 29) u93 93),Z156,Z156⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5515 u29 29) u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6324,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z3203 126),Z7431,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z467,(R (R Z4966 u29 29) u93 93),Z467,Z467⟩,⟨Z1320,(R Z5628 u117 117),Z1320,Z1320⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6656,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3454,Z7771,Z3454,Z3454⟩⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z5223 u29 29) u93 93),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R (R Z1577 u15 15) u29 29),(R Z5816 u127 127),(R (R Z1577 u15 15) u29 29),(R (R Z1577 u15 15) u29 29)⟩,⟨(R u52 Z2564 52),Z6875,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3689⟩,⟨⟨(R u65 Z840 65),Z5398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1758 106),Z6036,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z7119,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4415 u29 29) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R (R Z5429 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨(R u57 Z2941 57),Z7214,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4870,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1125,(R (R Z5557 u29 29) u93 93),Z1125,Z1125⟩,⟨(R u102 Z2067 102),Z6420,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3323,(R Z7522 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z515 u15 15),(R Z4990 u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1370,Z5673,Z1370,Z1370⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6759,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3528⟩,⟨⟨Z686,Z5286,Z686,Z686⟩,⟨Z1651,Z5840,Z1651,Z1651⟩,⟨(R Z2660 u116 116),(R Z6907 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R (R Z4737 u29 29) u93 93),Z35,Z35⟩,⟨Z958,Z5478,Z958,Z958⟩,⟨(R u108 Z1853 108),(R Z6196 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z3019 57),Z7275,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4891,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z6500,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,(R Z7645 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z551,Z5030,Z551,Z551⟩,⟨Z1424,(R Z5698 u117 117),Z1424,Z1424⟩,⟨(R u79 Z2440 79),Z6792,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3574⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5334 u29 29) u93 93),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6979,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4796,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5497,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1953 102),Z6268,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z3069 u127 127),(R Z7353 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4946,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z5591,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2225 108),Z6584,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u108 Z587 108),Z5048,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 Z1539 126),(R Z5795 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,Z6849,Z2507,Z2507⟩,Z3635⟩,⟨⟨(R u79 Z787 79),Z5383,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5980,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2830,Z7059,Z2830,Z2830⟩,Z3886⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1082,(R (R Z5519 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6348,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7445 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4972 u29 29) u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,Z5632,Z1331,Z1331⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6688,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3471,Z7781,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5230 u29 29) u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5821,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6886,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3696⟩,⟨⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z6052,Z1771,Z1771⟩,⟨(R u52 Z2884 52),(R Z7132 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4467 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z5437,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 Z1824 52),Z6140,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2954 121),Z7237,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4877,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R Z5561 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6440,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3327,(R Z7578 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z522,Z4996,Z522,Z522⟩,⟨Z1377,Z5684,Z1377,Z1377⟩,⟨Z2402,Z6772,Z2402,Z2402⟩,Z3545⟩,⟨⟨Z695,(R Z5303 u117 117),Z695,Z695⟩,⟨Z1655,(R Z5846 u127 127),Z1655,Z1655⟩,⟨(R Z2664 u116 116),Z6923,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z999 84),Z5482,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1862 108),Z6212,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3029 57),Z7298,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4896,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6516,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3378,Z7657,Z3378,Z3378⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5035 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1428 84),(R Z5702 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u46 Z2458 46),Z6799,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3609⟩,⟨⟨(R u79 Z754 79),Z5340,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u65 Z1701 65),Z5866,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6985,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4813 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u29 29),(R Z5502 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1960 102),Z6292,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u108 Z3107 108),Z7372,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4951 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5597 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6608,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3433,(R Z7749 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u108 Z591 108),(R Z5055 u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u126 Z1545 126),Z5800,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2525 57),Z6856,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3645⟩,⟨⟨(R u79 Z794 79),(R Z5389 u127 127),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1750 102),Z5996,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2836,Z7073,Z2836,Z2836⟩,Z4055⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4835,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5525 u29 29) u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6364 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),(R Z7452 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z480,(R (R Z4976 u29 29) u93 93),Z480,Z480⟩,⟨(R Z1339 u122 122),Z5636,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2297 46),Z6716,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3489,Z7809,Z3489,Z3489⟩⟩,⟨⟨Z654,Z5235,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5826,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6890,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u65 Z856 65),Z5410,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨Z2907,Z7142,Z2907,Z2907⟩,(R (R Z4371 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4625,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5449,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z6160,Z1831,Z1831⟩,⟨(R u121 Z2958 121),(R Z7248 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4882 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6460,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z531 79),(R Z5001 u127 127),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1389,Z5690,Z1389,Z1389⟩,⟨Z2412,Z6782,Z2412,Z2412⟩,Z3550⟩,⟨⟨(R Z703 u110 110),(R (R Z5313 u29 29) u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1659,Z5850,Z1659,Z1659⟩,⟨(R u52 Z2669 52),(R Z6936 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4749,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),Z5486,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,Z6236,Z1888,Z1888⟩,⟨(R u57 Z3033 57),Z7311,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4901,Z387,Z387⟩,⟨(R u84 Z1219 84),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2212 u44 44),(R Z6544 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z7702,Z3385,Z3385⟩⟩,⟨⟨Z575,Z5039,Z575,Z575⟩,⟨Z1432,(R Z5706 u127 127),Z1432,Z1432⟩,⟨(R u108 Z2485 108),Z6830,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3614⟩,⟨⟨Z774,Z5354,Z774,Z774⟩,⟨Z1712,(R (R Z5871 u117 117) u127 127),Z1712,Z1712⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7006,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4819 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5509 u29 29) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u102 Z1969 102),Z6308,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z3195 126),Z7412,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z452,Z4960,Z452,Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5621 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2275 108),Z6632,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3445,(R Z7760 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z606,Z5214,Z606,Z606⟩,⟨Z1558,Z5809,Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6863,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨Z811,Z5394,Z811,Z811⟩,⟨Z1754,Z6012,Z1754,Z1754⟩,⟨Z2850,Z7083,Z2850,Z2850⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4842,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R (R Z5529 u29 29) u93 93),Z1110,Z1110⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R u126 Z3306 126),Z7461,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4982,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1355,(R Z5643 u117 117),Z1355,Z1355⟩,⟨Z2306,Z6732,Z2306,Z2306⟩,Z3501⟩,⟨⟨(R u46 Z665 46),(R Z5254 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1633,(R Z5831 u127 127),Z1633,Z1633⟩,⟨Z2632,Z6894,Z2632,Z2632⟩,Z3754⟩,⟨⟨Z882,(R (R Z5419 u29 29) u93 93),Z882,Z882⟩,⟨Z1794,Z6084,Z1794,Z1794⟩,⟨Z2920,(R Z7192 u28 28),Z2920,Z2920⟩,(R (R Z4397 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R (R Z5426 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1815 u67 67),Z6112,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2928,Z7204,Z2928,Z2928⟩⟩,⟨⟨(R Z269 u38 38),(R Z4848 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1121,(R (R Z5553 u29 29) u93 93),Z1121,Z1121⟩,⟨(R Z2053 u38 38),Z6408,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3320,(R Z7491 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z503,(R Z4987 u117 117),Z503,Z503⟩,⟨(R Z1364 u28 28),(R Z5651 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u110 110),(R Z6754 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3519⟩,⟨⟨Z681,(R Z5281 u117 117),Z681,Z681⟩,⟨Z1646,(R Z5837 u127 127),Z1646,Z1646⟩,⟨Z2657,Z6903,Z2657,Z2657⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4659 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z5474,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1848,Z6184,Z1848,Z1848⟩,⟨(R u121 Z2963 121),(R Z7256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4887,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1149 7),(R (R Z5570 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z6484,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,Z7598,Z3355,Z3355⟩⟩,⟨⟨Z546,Z5027,Z546,Z546⟩,⟨Z1421,Z5695,Z1421,Z1421⟩,⟨(R Z2425 u15 15),Z6787,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3569⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5328 u29 29) u93 93),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u1 Z1678 1),(R Z5856 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 Z2678 52),(R Z6961 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4785 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5491,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1902 102),(R Z6256 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z3058 121),Z7340,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1235,Z1235⟩,⟨(R u108 Z2222 108),Z6572,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3415,(R Z7736 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u108 Z582 108),Z5044,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1438 84),(R Z5792 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2499 108),(R Z6845 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3620⟩,⟨⟨(R Z780 u15 15),Z5361,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u102 Z1739 102),Z5968,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2827,Z7044,Z2827,Z2827⟩,Z3882⟩⟩,⟨⟨⟨Z159,(R (R Z4824 u29 29) u93 93),Z159,Z159⟩,⟨Z1076,(R (R Z5516 u29 29) u93 93),Z1076,Z1076⟩,⟨(R (R u102 Z1976 102) u110 110),Z6328,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z3208 126),Z7435,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4967 u29 29) u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1322,Z5629,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6664,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3458,Z7773,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z626 79),(R (R Z5227 u29 29) u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1578 u15 15),Z5817,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u52 Z2576 52),Z6882,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3690⟩,⟨⟨(R u65 Z843 65),Z5400,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7128 u28 28),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,Z6128,Z1819,Z1819⟩,⟨(R u57 Z2946 57),(R Z7217 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4873,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1126,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1126,Z1126⟩,⟨(R u102 Z2068 102),Z6424,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3324,(R Z7526 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z516 u15 15),Z4993,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1372,Z5677,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6761,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3530⟩,⟨⟨Z689,(R Z5288 u117 117),Z689,Z689⟩,⟨Z1652,Z5841,Z1652,Z1652⟩,⟨(R Z2661 u116 116),Z6911,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5479,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z1855 108),Z6200,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3020 57),Z7291,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4892,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,(R (R Z5574 u29 29) u93 93),Z1197,Z1197⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6504,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3373,(R Z7646 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z557,Z5031,Z557,Z557⟩,⟨(R u84 Z1425 84),Z5699,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6794,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3575⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R (R Z5336 u29 29) u93 93) u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1695 65),(R Z5861 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6981,Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4799 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5498 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1954 102),Z6272,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3071,(R Z7356 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),Z4947,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5592,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z6592,Z2233,Z2233⟩,⟨Z3425,(R Z7743 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z588 108),Z5049,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u126 Z1541 126),Z5796,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6851,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨(R u79 Z788 79),Z5384,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1744 102),Z5984,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2831,Z7060,Z2831,Z2831⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4832,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1088,(R (R (R Z5520 u29 29) u93 93) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6352,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7446 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z477,(R (R Z4973 u29 29) u93 93),Z477,Z477⟩,⟨(R Z1336 u122 122),Z5633,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2287 108),Z6708,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3472,Z7788,Z3472,Z3472⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R (R Z5231 u29 29) u93 93) u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1606,(R Z5822 u127 127),Z1606,Z1606⟩,⟨(R (R Z2610 u116 116) u122 122),Z6887,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3716⟩,⟨⟨(R u65 Z851 65),Z5405,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z6056,Z1773,Z1773⟩,⟨(R u52 Z2885 52),(R Z7134 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4485,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z5438,Z908,Z908⟩,⟨Z1825,Z6144,Z1825,Z1825⟩,⟨(R u121 Z2955 121),(R Z7238 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4878,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨Z3328,Z7587,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z525 79),Z4997,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1379,(R Z5686 u127 127),Z1379,Z1379⟩,⟨Z2404,Z6774,Z2404,Z2404⟩,Z3546⟩,⟨⟨(R Z700 u110 110),(R Z5307 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1656,(R Z5847 u117 117),Z1656,Z1656⟩,⟨Z2665,Z6924,Z2665,Z2665⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z5483,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),Z6216,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3030 57),Z7299,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4897 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,(R (R Z5578 u29 29) u93 93),Z1206,Z1206⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3380,(R Z7690 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5036,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1429 84),(R Z5703 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2463,(R Z6808 u28 28),Z2463,Z2463⟩,Z3610⟩,⟨⟨Z758,Z5345,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5867 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z6994 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3861⟩⟩,⟨⟨⟨Z87,(R (R Z4814 u29 29) u93 93),Z87,Z87⟩,⟨Z1046,(R (R Z5505 u117 117) u127 127),Z1046,Z1046⟩,⟨(R u102 Z1962 102),Z6296,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u108 Z3116 108),Z7402,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z436,(R (R Z4952 u29 29) u93 93),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5617,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6612,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3437,(R Z7751 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u108 Z592 108),(R Z5056 u127 127),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u126 Z1546 126),(R Z5801 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),Z6857,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨Z800,Z5390,Z800,Z800⟩,⟨(R u102 Z1751 102),Z6000,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2837,Z7074,Z2837,Z2837⟩,Z4059⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4836,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1103,(R (R Z5526 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6368,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),Z7453,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4977 u29 29) u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1340 u122 122),(R Z5637 u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2299 46),Z6717,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3491,Z7824,Z3491,Z3491⟩⟩,⟨⟨(R u46 Z656 46),Z5239,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5827 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2619 52),(R Z6891 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3742⟩,⟨⟨Z859,Z5415,Z859,Z859⟩,⟨Z1789,Z6072,Z1789,Z1789⟩,⟨Z2912,Z7171,Z2912,Z2912⟩,(R (R Z4375 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4627,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z5451,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1834 52),Z6168,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2959 121),(R Z7249 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4883,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R (R Z5566 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6464,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z532 79),Z5021,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨Z2413,(R Z6783 u28 28),Z2413,Z2413⟩,Z3563⟩,⟨⟨(R Z704 u110 110),Z5319,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u1 Z1663 1),(R Z5851 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2671 52),Z6937,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4750 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),(R Z5487 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),Z6240,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3034 57),(R Z7322 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4902 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2213 u44 44),(R Z6548 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,Z7724,Z3386,Z3386⟩⟩,⟨⟨(R u108 Z576 108),Z5040,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1433,(R Z5707 u127 127),Z1433,Z1433⟩,⟨(R u108 Z2486 108),(R Z6839 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3615⟩,⟨⟨Z775,Z5356,Z775,Z775⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5872 u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 Z2816 126),Z7016,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4820 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5512 u29 29) u93 93),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6312 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 Z3197 126),(R Z7413 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z454,Z4961,Z454,Z454⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5624 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2276 108),Z6636,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3446,(R Z7762 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5216,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1560,(R Z5810 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z6864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6020,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7084,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4111⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4843,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5530 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2035,Z6384,Z2035,Z2035⟩,⟨(R Z3315 u127 127),Z7469,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u106 Z485 106),Z4983,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1358,Z5644,Z1358,Z1358⟩,⟨Z2310,Z6733,Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u46 Z667 46),(R Z5257 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1634,(R Z5832 u117 117),Z1634,Z1634⟩,⟨Z2651,Z6895,Z2651,Z2651⟩,Z3756⟩,⟨⟨Z884,(R (R Z5422 u29 29) u93 93),Z884,Z884⟩,⟨Z1799,Z6092,Z1799,Z1799⟩,⟨Z2924,Z7194,Z2924,Z2924⟩,(R (R Z4399 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4411 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R (R (R Z5427 u29 29) u93 93) u117 117),Z897,Z897⟩,⟨(R (R Z1816 u67 67) u103 103),Z6116,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2929 u116 116),(R Z7205 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z4868,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1123,(R (R Z5554 u29 29) u93 93),Z1123,Z1123⟩,⟨(R Z2054 u38 38),(R Z6412 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3321,Z7505,Z3321,Z3321⟩⟩,⟨⟨Z509,Z4988,Z509,Z509⟩,⟨(R Z1365 u28 28),(R Z5652 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u110 110),Z6756,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3521⟩,⟨⟨Z683,(R Z5284 u127 127),Z683,Z683⟩,⟨Z1649,Z5838,Z1649,Z1649⟩,⟨Z2658,Z6905,Z2658,Z2658⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z5475,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1849 108),Z6188,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7262,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4888 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6492,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z7604,Z3357,Z3357⟩⟩,⟨⟨Z547,(R Z5028 u127 127),Z547,Z547⟩,⟨(R u84 Z1422 84),Z5696,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2427 u15 15),Z6788,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3570⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5332 u29 29) u93 93),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5857 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2680 52),Z6973,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5492,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6260,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3059 121),Z7342,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4940,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5589,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2223 108),Z6576,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3417,(R Z7738 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z583,Z5045,Z583,Z583⟩,⟨(R u84 Z1440 84),Z5793,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2500,(R Z6847 u28 28),Z2500,Z2500⟩,Z3632⟩,⟨⟨(R Z783 u15 15),(R Z5362 u127 127),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u106 Z1740 106),Z5972,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2828,Z7048,Z2828,Z2828⟩,Z3883⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4825 u29 29) u93 93) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1077,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6332,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7443,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z472,(R (R Z4970 u29 29) u93 93),Z472,Z472⟩,⟨Z1326,Z5630,Z1326,Z1326⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6672,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3469,Z7777,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z5228 u29 29) u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R Z1579 u15 15) u29 29),Z5818,(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6884,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,Z6044,Z1767,Z1767⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7129 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4453 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z5431,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 Z1821 52),(R Z6132 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z2947 57),Z7227,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4875 u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1127,(R (R Z5559 u29 29) u93 93),Z1127,Z1127⟩,⟨(R u102 Z2070 102),Z6428,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3325,(R Z7528 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z518 u15 15),Z4994,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1373,(R Z5679 u127 127),Z1373,Z1373⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6764,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3531⟩,⟨⟨Z690,Z5295,Z690,Z690⟩,⟨Z1653,(R Z5842 u127 127),Z1653,Z1653⟩,⟨(R Z2662 u116 116),Z6920,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4742,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R Z5480 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,Z6204,Z1857,Z1857⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4893 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,(R (R Z5575 u29 29) u93 93),Z1198,Z1198⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6508,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3375,(R Z7649 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5033,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1426,Z5700,Z1426,Z1426⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,Z3579⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5338 u29 29) u93 93),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1698 65),(R Z5862 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6982 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4807,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5500,Z1023,Z1023⟩,⟨(R u102 Z1956 102),Z6276,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7357 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4949,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5594 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,Z6600,Z2241,Z2241⟩,⟨Z3427,(R Z7745 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z589,(R Z5052 u117 117),Z589,Z589⟩,⟨(R u126 Z1542 126),Z5797,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z6853,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨(R u79 Z790 79),Z5387,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u106 Z1746 106),Z5988,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2832,Z7061,Z2832,Z2832⟩,Z4003⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4833,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5523 u29 29) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6356,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4974 u29 29) u93 93),Z478,Z478⟩,⟨(R Z1337 u122 122),(R Z5634 u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2293 108),Z6713,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3475,Z7798,Z3475,Z3475⟩⟩,⟨⟨Z652,(R (R Z5233 u29 29) u93 93),Z652,Z652⟩,⟨Z1614,(R Z5824 u117 117),Z1614,Z1614⟩,⟨(R Z2611 u122 122),Z6888,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3718⟩,⟨⟨(R u65 Z853 65),(R Z5407 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1782,Z6060,Z1782,Z1782⟩,⟨Z2888,Z7138,Z2888,Z2888⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4487,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5439 u117 117),Z915,Z915⟩,⟨(R u52 Z1828 52),Z6148,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2956 121),Z7239,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z5563 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),Z6452,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z526 79),Z4999,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1384,Z5687,Z1384,Z1384⟩,⟨Z2406,Z6780,Z2406,Z2406⟩,Z3547⟩,⟨⟨(R Z701 u110 110),(R (R Z5309 u117 117) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1657,(R Z5848 u117 117),Z1657,Z1657⟩,⟨(R u52 Z2667 52),Z6925,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4747 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z5484 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨(R u57 Z3031 57),Z7300,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4898 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R (R Z5579 u29 29) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,Z6532,Z2207,Z2207⟩,⟨Z3382,(R Z7692 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z573,Z5037,Z573,Z573⟩,⟨Z1430,(R (R Z5704 u117 117) u127 127),Z1430,Z1430⟩,⟨(R u46 Z2469 46),Z6809,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3611⟩,⟨⟨Z770,Z5346,Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5868 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6996 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4817 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),Z5506,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u102 Z1963 102),Z6300,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7403,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨(R Z1282 u93 93),Z5618,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6620,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3441,(R Z7753 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z593,(R (R Z5208 u29 29) u93 93),Z593,Z593⟩,⟨(R Z1547 u93 93),Z5805,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2541 121),Z6858,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨Z803,Z5391,Z803,Z803⟩,⟨(R u106 Z1752 106),Z6004,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2839,Z7075,Z2839,Z2839⟩,(R (R Z4067 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4837 u127 127),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1105,(R (R Z5527 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6372,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3304 126),Z7455,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4978 u29 29) u93 93) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u46 Z2300 46),Z6719,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3498⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5828 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2620 52),Z6892,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3752⟩,⟨⟨Z864,(R Z5417 u127 127),Z864,Z864⟩,⟨Z1790,Z6076,Z1790,Z1790⟩,⟨Z2913,(R Z7178 u28 28),Z2913,Z2913⟩,(R (R Z4387 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4647 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5452,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1837 52),Z6172,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2960 121),(R Z7250 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4884,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R Z5567 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6468,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z535,Z5022,Z535,Z535⟩,⟨Z1391,(R Z5692 u127 127),Z1391,Z1391⟩,⟨Z2415,Z6784,Z2415,Z2415⟩,Z3564⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5321,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u1 Z1666 1),(R Z5852 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2672 52),Z6938,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4770 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),Z5488,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1894 u38 38),Z6244,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3046 121),(R Z7333 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4925,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1223,Z1223⟩,⟨(R Z2214 u44 44),(R Z6552 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3388,(R Z7733 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z577,(R Z5041 u127 127),Z577,Z577⟩,⟨(R u84 Z1434 84),Z5789,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2487 108),(R Z6840 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3616⟩,⟨⟨Z776,Z5357,Z776,Z776⟩,⟨(R Z1735 u38 38),Z5956,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7021,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4821 u29 29) u93 93),Z141,Z141⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5513 u29 29) u93 93),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6316,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 Z3199 126),Z7415,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z461,Z4963,Z461,Z461⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5625,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2278 108),Z6644,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3447,(R Z7767 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z621 u15 15),Z5220,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1562,Z5814,Z1562,Z1562⟩,⟨(R Z2556 u117 117),Z6866,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3665⟩,⟨⟨(R u1 Z817 1),(R Z5396 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6028,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7097 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4844,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1116,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1116,Z1116⟩,⟨Z2036,Z6392,Z2036,Z2036⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨(R u106 Z486 106),Z4984,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1360,(R Z5647 u117 117),Z1360,Z1360⟩,⟨Z2332,(R Z6738 u28 28),Z2332,Z2332⟩,Z3505⟩,⟨⟨(R Z673 u30 30),Z5277,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,(R (R Z5834 u117 117) u127 127),Z1637,Z1637⟩,⟨Z2652,Z6896,Z2652,Z2652⟩,Z3758⟩,⟨⟨(R Z887 u20 20),(R (R Z5423 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1805,Z6100,Z1805,Z1805⟩,⟨(R Z2925 u116 116),Z7197,(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R (R Z4401 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36402 ok36402)
