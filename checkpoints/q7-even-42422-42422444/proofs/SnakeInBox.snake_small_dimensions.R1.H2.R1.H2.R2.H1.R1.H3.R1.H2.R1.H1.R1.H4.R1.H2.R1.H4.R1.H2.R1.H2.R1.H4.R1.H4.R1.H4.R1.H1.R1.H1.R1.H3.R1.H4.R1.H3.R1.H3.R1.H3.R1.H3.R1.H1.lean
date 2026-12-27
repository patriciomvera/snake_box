import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s41095 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162479) (lf 7305703380186586021930) (lf 90117)) (node (lf 10625756950164884619280) (lf 8855337958876459368472) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1153025970560958624) (lf 1117019159478976570) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1108016365720846534) (lf 138001997496390) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9731907717) (lf 810742500255236140) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 8855401011470265925660) (lf 11879620745) (lf 11879620745)) (node (lf 13490512069) (lf 8412724223781565628506) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 855758701360300040) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 131948912001035) (lf 11879456905) (lf 11879456905)) (node (lf 1369121227842879504) (lf 8043600170231632674868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728709) (lf 1130507969201946632) (lf 1728709) (lf 1728709)) (node (lf 3318163) (lf 6272568606372032331796) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462613) (lf 123153758814219) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8043744286519220420662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1130494776672829472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 999900282413105174) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3187075) (lf 891809488611885104) (lf 1597573)) (node (lf 11476967587) (lf 8855446045267516456984) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 8265123239698251857992) (lf 1613893) (lf 1613893)) (node (lf 1621357445350457416) (lf 7305577260705321746440) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 24740152582149) (lf 900818886352863243) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 9150611967044938924060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906463941) (lf 1117012562409242714) (lf 15906463941) (lf 15906463941)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1117002667811340360) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1974449) (lf 900818888634728500) (lf 1974449) (lf 1974449)) (node (lf 14430036119) (lf 1130507969470382092) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 7305631310497920057364) (lf 3293453) (lf 3293453))) (node (node (lf 32437673631771) (lf 1117019159478976523) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 9150593966940080570422) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373646) (lf 1130514568150859812) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473723) (lf 6494019610548032061466) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 819738704393715736) (lf 122058139484240) (lf 4630585349)) (node (lf 125905692565667) (lf 9150359765465805717532) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 9150611991234194735176) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 6272613635771236352008) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385035) (lf 100064886734902) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 819749698637578284) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1080987064327864416) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 7010438364923710062604) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312389) (lf 1117010364661170262) (lf 10537312389) (lf 10537312389)) (node (lf 819754100241744018) (lf 1008905281033994292) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843401) (lf 1130514567077117972) (lf 1843401) (lf 1843401)) (node (lf 3408153) (lf 101165002522644) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236565) (lf 136347898544139) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1008916274136809530) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7305766425083811184672) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 810733698323546123) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 981870486714007580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 9150566962934502342742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957436039342) (lf 828755799051681800) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 927837190414745734) (lf 100064618856502) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449468971) (lf 9150566939844758159404) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 1080990362862747750) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884563509310) (lf 6272631652368769122316) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145171) (lf 1117012563684425818) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503578662) (lf 981884780365168694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1130525562327777302) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260711) (lf 8781370837496880168982) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 8855247886883911794712) (lf 2214846487) (lf 2214846487)) (node (lf 12819308705) (lf 1080983764853276730) (lf 12819308705) (lf 12819308705)) (node (lf 125909249589412) (lf 138002266783818) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211615) (lf 891813892295540772) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286727) (lf 3342703) (lf 909828291207708714) (lf 286727)) (node (lf 123705863938201) (lf 8265105198911463276568) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 8456585274) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 1130525565817438282) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13490135177) (lf 963864887586111532) (lf 13490135177) (lf 13490135177)) (node (lf 101166882275492) (lf 8486484144393913319452) (lf 101166882275492) (lf 101166882275492)) (node (lf 110514207752328) (lf 9150593986731289870426) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056439) (lf 7453376393276635529224) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 136348770959418) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660481040) (lf 8855256909476329340980) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1761367) (lf 137997836746760) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 8191029990041315360788) (lf 3514795) (lf 3514795))) (node (node (lf 10805780631) (lf 1080989263955099748) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 963870384271835190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001951) (lf 1130507970812559392) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 8191246163922941165590) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3383707) (lf 104465953325118) (lf 1597575)) (node (lf 12013854883) (lf 8855464059666025971736) (lf 12013854883) (lf 12013854883)) (node (lf 13490495683) (lf 8855419050058031251528) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098570) (lf 6272568599774962565128) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 9887652997286160605194) (lf 1008905281906409524) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 94569476931722) (lf 9150620974244193681436) (lf 94569476931722) (lf 94569476931722)) (node (lf 13557596300) (lf 1117012562812010586) (lf 13557596300) (lf 13557596300)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 981902375839809622) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 8412679166894570913844) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1130525561656688652) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 6272631656766815633428) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 131948912394247) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1035927976967716918) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 1130496976098770982) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 909828290133966874) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 981868290979348504) (lf 8191264200311683235902) (lf 4630683653)) (node (lf 15369347237) (lf 8486313007608072929308) (lf 15369347237) (lf 15369347237)) (node (lf 56630687883331) (lf 9150620998433449492552) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833871) (lf 7305631303900850290696) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 1008906381149601846) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 94565114003500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 9150621013826612281444) (lf 14966972619) (lf 14966972619)) (node (lf 140754200477880) (lf 6051225687487578062860) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 1008926172627337306) (lf 1237015) (lf 1237015)) (node (lf 169328347856916) (lf 9150611980239078457396) (lf 169328347856916) (lf 169328347856916)) (node (lf 1646745) (lf 1130488178931875862) (lf 1646745) (lf 1646745)) (node (lf 3244315) (lf 5903651740395191353366) (lf 3244315) (lf 3244315))) (node (node (lf 1946378253) (lf 8043483061248158040088) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705583) (lf 1080973869248479290) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789635) (lf 138000118448170) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 891800692518862880) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 85771235573788) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 7896107269240841109532) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211025) (lf 8191120055436793167880) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 119855827861562) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 136347898544234) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 828755799320117260) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870386017198214) (lf 1026943869403299936) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107957927) (lf 100062672142390) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 1130494776270176282) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 828753600967917590) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 9150404799263056248856) (lf 4228112411) (lf 4228112411)) (node (lf 17248542881) (lf 1035951066443415610) (lf 17248542881) (lf 17248542881)) (node (lf 7449927751) (lf 1130511271360757822) (lf 7449927751) (lf 7449927751)) (node (lf 3490145) (lf 855785095410728998) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 8191210146121038413866) (lf 286739)) (node (lf 15100813465) (lf 8265123213309972791320) (lf 15100813465) (lf 15100813465)) (node (lf 14161584323) (lf 8043744296414825070664) (lf 14161584323) (lf 14161584323)) (node (lf 6913040457) (lf 1130534363252768862) (lf 6913040457) (lf 6913040457))) (node (node (lf 221195) (lf 94567328989228) (lf 221195) (lf 221195)) (node (lf 101166882259080) (lf 8412724189696705167388) (lf 101166882259080) (lf 101166882259080)) (node (lf 12175256455500754599946) (lf 8855464095949909688410) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056419) (lf 909801896888844296) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1008916276754251848) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 1008905279020417076) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 1130485979237498892) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 6493947549655459119124) (lf 3211529) (lf 3211529))) (node (node (lf 10805780629) (lf 1117018061242564708) (lf 10805780629) (lf 10805780629)) (node (lf 1515703) (lf 981884781439172662) (lf 1515703) (lf 1515703)) (node (lf 105785658228184424664121374) (lf 1130525562998865952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 6493974574551758274586) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1071964475802632260) (lf 1335443)) (node (lf 8338730055520019054755) (lf 9150620972045170425880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 8486511190180933402696) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 7453160220494521352200) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 95118293049477) (lf 98965107064884) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 1080949680932519964) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 9150612004428334268512) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 8191020978444014092300) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 1026938371845161046) (lf 10537312403) (lf 10537312403)) (node (lf 3691405331) (lf 981883681927544884) (lf 3691405331) (lf 3691405331)) (node (lf 2040023) (lf 1130491477332590612) (lf 2040023) (lf 2040023)) (node (lf 3178773) (lf 8191102047635353419796) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 9060728938) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1080963973644107830) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 1130511269750145062) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178821) (lf 765699902952259616) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 83572212711448) (lf 8781650087062056714310) (lf 11074084997)) (node (lf 125905692565637) (lf 7379517370382741323804) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 109959619362888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 6272640657369000624136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 1035927979182309430) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 8265042159511796252716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 125352782151780) (lf 16040845519) (lf 16040845519)) (node (lf 2056381) (lf 7305604284502109274124) (lf 2056381) (lf 2056381))) (node (node (lf 47832447000599) (lf 1035947770123173978) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973625493) (lf 9150620987438333214772) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950489) (lf 1130496975025029142) (lf 16711950489) (lf 16711950489)) (node (lf 3244321) (lf 7453178242589612261398) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 774702702684110872) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 1008923970718318650) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 6272640672762163413028) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 1026906486007955484) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8486403079600620503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1026938371241181270) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 882806691161735176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957257) (lf 123154631229498) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1035922480751755308) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 1130485978969063432) (lf 1794259) (lf 1794259)) (node (lf 2105569) (lf 8781415867995595816972) (lf 2105569) (lf 2105569))) (node (node (lf 13745439023113) (lf 123152416636939) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 7896107283534492270646) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331803290) (lf 1130507970409906202) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391789) (lf 7453250300183650320406) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 1035911484024504344) (lf 6375858207) (lf 6375858207)) (node (lf 12416589985) (lf 123153758814266) (lf 12416589985) (lf 12416589985)) (node (lf 61029808136231) (lf 1130525565012131902) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 999900283486847014) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 8781559999676346351658) (lf 1106053)) (node (lf 2617548835) (lf 9150566928849641881624) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 963880278534307912) (lf 15235342531) (lf 15235342531)) (node (lf 8121098341) (lf 7305541231908302716936) (lf 8121098341) (lf 8121098341))) (node (node (lf 1269899) (lf 819754097288069172) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 9150593952646429409308) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198019) (lf 8855473103149164445786) (lf 13893198019) (lf 13893198019)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1035937872303685643) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8043681235024925491252) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248573974) (lf 1130494775330652172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326217) (lf 6272613642368306118676) (lf 3326217) (lf 3326217))) (node (node (lf 10805780617) (lf 1080990363466727526) (lf 10805780617) (lf 10805780617)) (node (lf 16711622839) (lf 8412724203990356328502) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162959) (lf 1130500274499485732) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522871) (lf 7453205266386399789082) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 702645113813434392) (lf 1071965575314260038) (lf 1089541)) (node (lf 10773348923200854310916) (lf 83571340296216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495621) (lf 1008916276150272072) (lf 13490495621) (lf 13490495621)) (node (lf 1941733) (lf 6272586614173472079880) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 1116991671687872523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 8043600165833586163756) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1080987063388291168) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 6051207673089068548108) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537345173) (lf 1080981567373705302) (lf 10537345173) (lf 10537345173)) (node (lf 12148170915) (lf 8486511179185817124916) (lf 12148170915) (lf 12148170915)) (node (lf 15101255833) (lf 1130500273425743892) (lf 15101255833) (lf 15101255833)) (node (lf 3227927) (lf 855785094202769428) (lf 3227927) (lf 3227927))) (node (node (lf 119857237680266) (lf 1117024657037197323) (lf 119857237680266) (lf 119857237680266)) (node (lf 1548445) (lf 1080963974583681078) (lf 1548445) (lf 1548445)) (node (lf 140752589668512) (lf 1130525563401519142) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227975) (lf 909828290536620064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 1116976279800709144) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 8486322014807327686684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 8265123247394833252438) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058031) (lf 747672310303211528) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 1080963973643681803) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 900814491930394668) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 1080990361923174502) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754267504828) (lf 7305631306099873546252) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 84023517546408279781031942) (lf 119856096428122) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 9150666023434607001652) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376087627) (lf 1130511268676403222) (lf 6376087627) (lf 6376087627)) (node (lf 3227941) (lf 7231844335302459260950) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228684) (lf 7896017195049270280216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819341497) (lf 1008926169741606970) (lf 12819341497) (lf 12819341497)) (node (lf 1603336999258325028) (lf 1130525564072607792) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 7305676355290286866468) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9739988966106397196292) (lf 1116978478555529244) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 8043744272225569259548) (lf 12416589991) (lf 12416589991)) (node (lf 5436416069) (lf 1117010363385987158) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011731837104) (lf 999900281473581064) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9731940489) (lf 7114014727) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1130494775062216712) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 999900281742016524) (lf 3219847) (lf 3219847))) (node (node (lf 1261021641035644936) (lf 1117015861950873696) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802505322663) (lf 8486403093894271664182) (lf 135802505322663) (lf 135802505322663)) (node (lf 745501) (lf 137999044706330) (lf 745501) (lf 745501)) (node (lf 3178801) (lf 882806692101259286) (lf 3178801) (lf 3178801))) (node (node (lf 53328528744465) (lf 8043681219631762702360) (lf 53328528744465) (lf 53328528744465)) (node (lf 855787295642878112) (lf 1117018059967332410) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 135805726941383) (lf 138001863278660) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391851) (lf 8191246172719034187814) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 7453277332776530870314) (lf 155653)) (node (lf 10625756950164750401552) (lf 9150485864056349065240) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1153024871049330848) (lf 126452293746746) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 1108016365720846502) (lf 1130525565549002822) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10268778629) (lf 819749699509993516) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 9150548916650155622428) (lf 12416491657) (lf 12416491657)) (node (lf 110514274869385) (lf 8486511200076538052698) (lf 110514274869385) (lf 110514274869385)) (node (lf 811059) (lf 8781505937789120135176) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 131950724382778) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126800) (lf 8264961099116549947444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728661) (lf 1130511267736879112) (lf 1728661) (lf 1728661)) (node (lf 3326211) (lf 828744804740546580) (lf 3326211) (lf 3326211))) (node (node (lf 10268893333) (lf 123154631475296) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 1130496975696117792) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326257) (lf 1071957876451164182) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1138823) (lf 3219847) (lf 999895880608383024) (lf 1138823)) (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 1459205866317692932) (lf 8412697192288196706376) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076801099) (lf 666607517010395144) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 963869285364187188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 1026906485403975708) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13624713357) (lf 119855224012890) (lf 13624713357) (lf 13624713357)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1117002668079775816) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 8855337974269622157364) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 1130512367516958732) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 7453205263087864905748) (lf 3326221) (lf 3326221))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515673) (lf 1026920777712959542) (lf 1515673) (lf 1515673)) (node (lf 123160269340878) (lf 137999715794980) (lf 123160269340878) (lf 123160269340878)) (node (lf 3506491) (lf 828755800259641370) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 83572212318232) (lf 130854232637520) (lf 1409392645)) (node (lf 125906229436579) (lf 7379508363183486566428) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543813) (lf 1026930674659786824) (lf 15369543813) (lf 15369543813)) (node (lf 69826572574827) (lf 828750301493461000) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647179) (lf 900819990092513334) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 900814488306401324) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1117015861346893920) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7305586270103599759372) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 117656804900950) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8486529193584326639668) (lf 1482805) (lf 1482805)) (node (lf 2040033) (lf 137998642053140) (lf 2040033) (lf 2040033)) (node (lf 3490073) (lf 999900282278887444) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 136348771008632) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576148527) (lf 1026930672914726970) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459523) (lf 1130511270018580522) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 7453340377673756033056) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 810733704162213916) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 1008892084880883740) (lf 12282290339) (lf 12282290339)) (node (lf 8486430125394151096454) (lf 981902374967394390) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080995317645164718) (lf 7010528434717234380808) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 109960223064122) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150593961442522431532) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 1117019159881777254) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1720444884026638398) (lf 828752500785184780) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 819738705199775878) (lf 119855828156506) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512784544503578646) (lf 1008906378532044854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1130534358420930582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 6272631657866327261206) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 9150395792063801491480) (lf 4228128799) (lf 4228128799)) (node (lf 17248542905) (lf 1117012562409111610) (lf 17248542905) (lf 17248542905)) (node (lf 1062975421309026468) (lf 16845832272) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277151) (lf 101166076264484) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 999900283755282474) (lf 155659)) (node (lf 10805813393) (lf 8855401009271242670104) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 1117024657037197370) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 1130534361910591562) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7379382255801213173892) (lf 981879286095626284) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 981870487788011548) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663051) (lf 1008926171754922074) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 891787498379329544) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 9060728890) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 9150404814656219037748) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 1130525561388253192) (lf 52232641470535) (lf 52232641470535)) (node (lf 3547567) (lf 5903651739295679725588) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 1080989264223535204) (lf 10268893321) (lf 10268893321)) (node (lf 12416639157) (lf 8265123229802647207990) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701855) (lf 1130512368859136032) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 8781650060673777647638) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204363) (lf 3408255) (lf 999903583229689918) (lf 1204363)) (node (lf 15235080355) (lf 9150611964845915668504) (lf 15235080355) (lf 15235080355)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 828744803935240200) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9887652997285959254020) (lf 1026919677798285323) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 95668988559498) (lf 1116978477548781596) (lf 95668988559498) (lf 95668988559498)) (node (lf 15839346828) (lf 8486529217773582450784) (lf 15839346828) (lf 15839346828)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182728842672787832836) (lf 1008923973335646294) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959857203) (lf 8855401024664405458996) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1130534357749841932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 136348502524010) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8855473083357955145782) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338081) (lf 1130500274633703462) (lf 6510338081) (lf 6510338081)) (node (lf 3309887) (lf 999900282681540634) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 1008889888475185176) (lf 8781650082664010203198) (lf 4630814725)) (node (lf 12148056197) (lf 810733701947621404) (lf 12148056197) (lf 12148056197)) (node (lf 98530627489893313900199942) (lf 1035937873914544200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833839) (lf 720650712538939400) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 1008906381418037302) (lf 647215) (lf 647215)) (node (lf 8707655931444491223180) (lf 1116987273641410604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1035953267077333092) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 6272586616372495335436) (lf 2056411) (lf 2056411))) (node (node (lf 30238247673875) (lf 1026940568519524359) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387137825643986964) (lf 1026919679543509044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2039961) (lf 1130491477466808342) (lf 2039961) (lf 2039961)) (node (lf 3277083) (lf 6272586621870053474326) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 702645111867277336) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 1117002666804314170) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 8781541979780278698016) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 900805696441352220) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 8043681221830785957916) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 7584210993) (lf 8781415865796572561416) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 119852807700491) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1035922479409578028) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1117024657439916144) (lf 6107619411) (lf 6107619411)) (node (lf 2105593) (lf 7010528436916257636364) (lf 2105593) (lf 2105593))) (node (node (lf 963870385950048390) (lf 1026943867054456843) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 1080963973643714614) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1130496975293464602) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 8191102048734865047574) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 900803493190123544) (lf 6375596059) (lf 6375596059)) (node (lf 12685090993) (lf 123152416636986) (lf 12685090993) (lf 12685090993)) (node (lf 7449927719) (lf 1130512370872401982) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 891813892429758502) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 8781532978078582079530) (lf 548883)) (node (lf 15100813457) (lf 8412697165899917639704) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 8265105225299742343240) (lf 15235326147) (lf 15235326147)) (node (lf 8121098343) (lf 5460866824533992112136) (lf 8121098343) (lf 8121098343))) (node (node (lf 352267) (lf 1116987274648551468) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 9150612001129799385178) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056403) (lf 8191264170624869285896) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1026930675263766600) (lf 12013707411) (lf 12013707411)) (node (lf 1450157) (lf 98963160514612) (lf 1450157) (lf 1450157)) (node (lf 12618104422856248672326) (lf 1130488178260787212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 828747003763834900) (lf 3227913) (lf 3227913))) (node (node (lf 10268876937) (lf 125352782102539) (lf 10268876937) (lf 10268876937)) (node (lf 12416639129) (lf 8855419040162426601526) (lf 12416639129) (lf 12416639129)) (node (lf 105785658223678075989245982) (lf 1130534359092019232) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 828750302701420570) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3539327) (lf 909835988728627270) (lf 1597587)) (node (lf 1351717) (lf 1035911485635477528) (lf 1351717) (lf 1351717)) (node (lf 1646789) (lf 1008916274808094792) (lf 1646789) (lf 1646789)) (node (lf 16175177957) (lf 675614716265152520) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 98965375500340) (lf 10537246853) (lf 10537246853)) (node (lf 24741897609229) (lf 1116978477951549468) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1026943868799320160) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 8781316788803793485836) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1035945571099918422) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 8855419039062914973748) (lf 3959840803) (lf 3959840803)) (node (lf 1761433) (lf 1130493676355878932) (lf 1761433) (lf 1761433)) (node (lf 3195157) (lf 6494019607249497178132) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 8456585227) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834533905444192282) (lf 1116992771199942710) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17248821471) (lf 1130512369261789222) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 8781415878990712094752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 1080947482513244184) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 8043600157037493141532) (lf 125906229436549) (lf 125906229436549)) (node (lf 113812943986883) (lf 9150666034429723279432) (lf 113812943986883) (lf 113812943986883)) (node (lf 110621361578709332567638062) (lf 828753600028393480) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433745) (lf 100062672109579) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8486403088396713525292) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 9150666049822886068324) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105581) (lf 6051252709085342334988) (lf 2105581) (lf 2105581))) (node (node (lf 84022336846697872777953286) (lf 1035947767908483083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 1080962874132480052) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711753881) (lf 1130500273559961622) (lf 16711753881) (lf 16711753881)) (node (lf 3277089) (lf 6272613643467817746454) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 7379472332187444281368) (lf 103914386186389) (lf 103914386186389)) (node (lf 96114251522628260181950494) (lf 1026938369496236090) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 6494019616045590200356) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 1035913683047514123) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 8855337961075482624028) (lf 11879637157) (lf 11879637157)) (node (lf 5436416071) (lf 8855473100950141190230) (lf 5436416071) (lf 5436416071)) (node (lf 140753663541484) (lf 891813890416492552) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3288604689) (lf 125353654517818) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1080958476085968940) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 1130488177992351752) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 828759097855049740) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 1080987064931844192) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 8043681236124437119030) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020317460381850) (lf 1130511268944838682) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440941) (lf 8191120063133374562326) (lf 3440941) (lf 3440941))) (node (node (lf 1318945) (lf 83569997725720) (lf 1318945) (lf 1318945)) (node (lf 17248493745) (lf 1035953265466703930) (lf 17248493745) (lf 17248493745)) (node (lf 131407143526599) (lf 1130534361105285182) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309929) (lf 1071957877524906022) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 891813893100847152) (lf 1138821)) (node (lf 2885984291) (lf 981868290106933272) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8855401035659521736776) (lf 14161633475) (lf 14161633475)) (node (lf 7584129097) (lf 5534689829625983565832) (lf 7584129097) (lf 7584129097))) (node (node (lf 1400971) (lf 819754097556504628) (lf 1400971) (lf 1400971)) (node (lf 58827831894059) (lf 8486529180390187106332) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698537163) (lf 9150621008329054142554) (lf 14698537163) (lf 14698537163)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1035937874786959432) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8265042163909842763828) (lf 16174686381) (lf 16174686381)) (node (lf 14967038151) (lf 1130496974353940492) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 6493974571253223391252) (lf 3178765) (lf 3178765))) (node (node (lf 12416458905) (lf 1080990361923141643) (lf 12416458905) (lf 12416458905)) (node (lf 1515701) (lf 8486511180285328752694) (lf 1515701) (lf 1515701)) (node (lf 122610245099727) (lf 138001058660388) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 6272631660065350516762) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 702645114081869848) (lf 111063023091786) (lf 872488965)) (node (lf 11611185315) (lf 9150666008041444212760) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 8486529204579442917448) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 7305604282303086018568) (lf 15906676909) (lf 15906676909))) (node (node (lf 139271) (lf 1116991672963498036) (lf 139271) (lf 139271)) (node (lf 1351104630041640972) (lf 819749697295401004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1117015860944126048) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 6272568601973985820684) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 1080981565829988363) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 1008905279691817012) (lf 12148170899) (lf 12148170899)) (node (lf 16711868617) (lf 138001058529300) (lf 16711868617) (lf 16711868617)) (node (lf 3277079) (lf 882806691967041556) (lf 3277079) (lf 3277079))) (node (node (lf 981870491076804746) (lf 1117024658312331376) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12685058221) (lf 1116992771602710582) (lf 12685058221) (lf 12685058221)) (node (lf 1859683) (lf 1130534359494672422) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 101165807829024) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 83571944439832) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 819740901202378780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486173379) (lf 8412697199984778100822) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957436235982) (lf 8191102041038283653128) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 9150548925446248644652) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 1117019159479009382) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438225983) (lf 7453205258689818394636) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615582834835) (lf 1080983766665396314) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 1080962875072053300) (lf 1499191) (lf 1499191)) (node (lf 6376087579) (lf 1130512368188047382) (lf 6376087579) (lf 6376087579)) (node (lf 3162407) (lf 7453205264187376533526) (lf 3162407) (lf 3162407))) (node (node (lf 846763051944411276) (lf 8264952076524132401176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819341489) (lf 1026940568519524410) (lf 12819341489) (lf 12819341489)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 7453250307880231714852) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 1116978477548142603) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637129) (lf 8265105201110486532124) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 9150666042126304673878) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753663541424) (lf 1071957875511640072) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10805715085) (lf 9060565050) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1080958477025542188) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1130496974085505032) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 5682272796012252938260) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489527685128) (lf 1117015860944044043) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322647) (lf 8855337975369133785142) (lf 135802505322647) (lf 135802505322647)) (node (lf 794653) (lf 1130525562596212762) (lf 794653) (lf 794653)) (node (lf 3211569) (lf 891813891356016662) (lf 3211569) (lf 3211569))) (node (node (lf 10625473221738958618640) (lf 8412616101106624823320) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1153025970829459632) (lf 125352782102586) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 135805726941351) (lf 1130525565414785092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3441003) (lf 8781559997477323096102) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8781442906086034505770) (lf 286725)) (node (lf 88521223381137) (lf 900803496814116888) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 131948912394298) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 1130534361642156102) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13490004101) (lf 94567328596012) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 8265123215508996046876) (lf 12416589961) (lf 12416589961)) (node (lf 13490512009) (lf 1008926170412744794) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 7305793433487435923464) (lf 679987) (lf 679987))) (node (node (lf 792721505079361672) (lf 136348502523962) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11216124826914795126800) (lf 8412535051706494795828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1613973) (lf 1130512367248523272) (lf 1613973) (lf 1613973)) (node (lf 3350935) (lf 7010438369321756573716) (lf 3350935) (lf 3350935))) (node (node (lf 88520954929289) (lf 1035953267681312868) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 8412679167994082541622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001999) (lf 1130500274231050272) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375413) (lf 8191237156723686408214) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204359) (lf 3416479) (lf 891817192172601406) (lf 1204359)) (node (lf 15235063971) (lf 1008889887871205400) (lf 15235063971) (lf 15235063971)) (node (lf 11953940559313576148996) (lf 8486484168583169130568) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076801067) (lf 8191020976244990836744) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9887580933094851559428) (lf 981883680853491723) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 783720904639398026) (lf 1035913683316555804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906414733) (lf 9150666044325327929434) (lf 15906414733) (lf 15906414733)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 29138736029715) (lf 109960223506504) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686353) (lf 9150485879449511854132) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 1130514566540247052) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162383) (lf 720657309608706068) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 126452293746699) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039993) (lf 8855464076158700388406) (lf 2039993) (lf 2039993)) (node (lf 122610177982670) (lf 1130525563267301412) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522875) (lf 7010528444612839030810) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 900803497418096664) (lf 1071978769453793374) (lf 2483134469)) (node (lf 12148121765) (lf 8264952078723155656732) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1035937872572366920) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 7010483398720960593928) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253959) (lf 963870384875814966) (lf 253959) (lf 253959)) (node (lf 97318390243469) (lf 981879282807029804) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1035953265735155812) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 8781325796003048243212) (lf 25233924214) (lf 25233924214))) (node (node (lf 12147925125) (lf 117657073336406) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 1026919678201331764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843353) (lf 1130525562193559572) (lf 1843353) (lf 1843353)) (node (lf 3162395) (lf 891794095449096212) (lf 3162395) (lf 3162395))) (node (node (lf 2214830107) (lf 6641530511643681980440) (lf 2214830107) (lf 2214830107)) (node (lf 34638576148511) (lf 1035937872303685690) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181459491) (lf 1130512369530224682) (lf 7181459491) (lf 7181459491)) (node (lf 3244363) (lf 855771895499833376) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 819740903148535836) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 85769020981276) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 8412724221582542372950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407076245678) (lf 7305676339897124077576) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 109955995090955) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1026915280154820652) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1117024657037197418) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 14093884494345342271550) (lf 6272640659568023879692) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 963853893275631750) (lf 119856096591962) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512780695877238806) (lf 1026920777309962294) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287405265141786) (lf 1130491477735243802) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326247) (lf 6493992586751244533782) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 810731504266543128) (lf 6375612447) (lf 6375612447)) (node (lf 12819243169) (lf 119855223881786) (lf 12819243169) (lf 12819243169)) (node (lf 129757741613220) (lf 138003608961118) (lf 129757741613220) (lf 129757741613220)) (node (lf 3318163) (lf 6494019617145101828134) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 1071957877793341482) (lf 286731)) (node (lf 123705863938193) (lf 9150548914451132366872) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 131949851967546) (lf 13356277955) (lf 13356277955)) (node (lf 7584145509) (lf 138003608223824) (lf 7584145509) (lf 7584145509))) (node (node (lf 1138699) (lf 1008900883859898412) (lf 1138699) (lf 1138699)) (node (lf 101166211170440) (lf 8855419025868775440412) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 8486529214475047567450) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 8191246156226359771144) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 963880280480464968) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 900818886352912436) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470487) (lf 1130534357481406472) (lf 52232641470487) (lf 52232641470487)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 1117018060974129252) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 8412697182392592056374) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 1130514567882424352) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 6051252716781923729434) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335435) (lf 3441023) (lf 891820490707484740) (lf 1335435)) (node (lf 12013887651) (lf 1026904286380720152) (lf 12013887651) (lf 12013887651)) (node (lf 1614019) (lf 981894678385999944) (lf 1614019) (lf 1614019)) (node (lf 1630363545428901930) (lf 7231799291609604079624) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10537279629) (lf 1035926879402246196) (lf 10537279629) (lf 10537279629)) (node (lf 1417261) (lf 85770363551772) (lf 1417261) (lf 1417261)) (node (lf 129755929673868) (lf 1026943867457142880) (lf 129755929673868) (lf 129755929673868)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268876947) (lf 1008923970718318603) (lf 10268876947) (lf 10268876947)) (node (lf 3959873587) (lf 9150548929844295155764) (lf 3959873587) (lf 3959873587)) (node (lf 1843415) (lf 1130485979774369812) (lf 1843415) (lf 1843415)) (node (lf 3293455) (lf 7010501419716539875348) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 136347495776267) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 9150620988537844842550) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 138001058676774) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 891797393983979546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 1026904286984699928) (lf 891820483728162884) (lf 9463472261)) (node (lf 15369412773) (lf 8855247889082935050268) (lf 15369412773) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 1080973869248757832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324303) (lf 8191075019440519381000) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 1035927978913873974) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 7896107278036934131756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 1080989262411546724) (lf 14966972615) (lf 14966972615)) (node (lf 2105595) (lf 6493947545257412608012) (lf 2105595) (lf 2105595))) (node (node (lf 30238650343447) (lf 1026940568519524363) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347742228) (lf 1035926877456089140) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950537) (lf 1130493676490096662) (lf 16711950537) (lf 16711950537)) (node (lf 3293467) (lf 828747003898052630) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 8855139800492854706200) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 109959619084346) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1130534359763107882) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 909815091028377632) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 963856091493089308) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 8265042150715703230492) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 8855464093750886432854) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856716849) (lf 7305703361494888349704) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 119856096297018) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8855473077860397006892) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 1130480481410842632) (lf 5839151171) (lf 5839151171)) (node (lf 17248952545) (lf 7305676342096147333132) (lf 17248952545) (lf 17248952545))) (node (node (lf 1253401) (lf 1035951068658057312) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 1116992771199549494) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868874) (lf 1130500273828397082) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260715) (lf 6494019608349008805910) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 1008889885857628184) (lf 4228112407) (lf 4228112407)) (node (lf 12685090977) (lf 1080987063388209210) (lf 12685090977) (lf 12685090977)) (node (lf 6912794663) (lf 1130514569895690302) (lf 6912794663) (lf 6912794663)) (node (lf 3391845) (lf 909828290939273254) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 8781541985277836836906) (lf 548899)) (node (lf 1008894837687255184) (lf 8486484142194890063896) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13624729795) (lf 8412679177889687191624) (lf 13624729795) (lf 13624729795)) (node (lf 7584145481) (lf 5534653800828964536328) (lf 7584145481) (lf 7584145481))) (node (node (lf 614411) (lf 1116987273641295883) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 1008892085552283676) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175328519692063694858) (lf 1026940570264436826) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056371) (lf 999873890375827464) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1026930675532202056) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 1116991671687921716) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 1130491476795719692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 7305604288900155785236) (lf 3260681) (lf 3260681))) (node (node (lf 12416393365) (lf 126450951569419) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 9150566945342316298294) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195735) (lf 1130494776941264932) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424567) (lf 7010483408616565243930) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 109960223064075) (lf 108863999836230) (lf 1597603)) (node (lf 55528894341157) (lf 1080947480969691160) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 8855446071655795523656) (lf 15369576645) (lf 15369576645)) (node (lf 1974509) (lf 8191029983444245594120) (lf 1974509) (lf 1974509))) (node (node (lf 11610988677) (lf 1080962874132037643) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8855473106447699329120) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 5682272791614206427148) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321931657349) (lf 1035945568885194763) (lf 86321931657349) (lf 86321931657349)) (node (lf 3959840787) (lf 9150566944242804670516) (lf 3959840787) (lf 3959840787)) (node (lf 15101255881) (lf 1130494775867523092) (lf 15101255881) (lf 15101255881)) (node (lf 3162391) (lf 7010528441314304147476) (lf 3162391) (lf 3162391))) (node (node (lf 85772310036618) (lf 9329164394) (lf 85772310036618) (lf 85772310036618)) (node (lf 1548469) (lf 100064014712886) (lf 1548469) (lf 1548469)) (node (lf 15101321377) (lf 1130514568285077542) (lf 15101321377) (lf 15101321377)) (node (lf 3162439) (lf 882806692772347936) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 1116976278524854279) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8264961085922410414108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 1080973870188331080) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361578709332299202606) (lf 7305658325498614562824) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695889) (lf 100064887128118) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 8855337969871575646252) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 1080989263351119972) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105533) (lf 6272613637970259607564) (lf 2105533) (lf 2105533))) (node (node (lf 84023517438318590189256710) (lf 1035947770391609434) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163571348) (lf 1116991671688314932) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1117015867253129368) (lf 138001058545686) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3178789) (lf 828750302432985110) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 9150359763266782461976) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 1117010363385823290) (lf 12819292335) (lf 12819292335)) (node (lf 6778806309) (lf 1130514568956166192) (lf 6778806309) (lf 6778806309)) (node (lf 3359063) (lf 828755800930730020) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 85771235967004) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 9150485866255372320796) (lf 12416508069) (lf 12416508069)) (node (lf 44535120453641) (lf 9150621006130030886998) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837104) (lf 909828288926007304) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436088337) (lf 126450682773515) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1116987273641803820) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1130491476527284232) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 7010555458514021908492) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 1080987063388209163) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 8265042165009354391606) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 1130512368456482842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 8191147084731138834454) (lf 3457325) (lf 3457325))) (node (node (lf 18143888220177) (lf 1080947480969297944) (lf 18143888220177) (lf 18143888220177)) (node (lf 17248493729) (lf 125351439925306) (lf 17248493729) (lf 17248493729)) (node (lf 131407143526567) (lf 1130512371275055172) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342697) (lf 7453376409769309945894) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 999900284157935664) (lf 1204357)) (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 9150548940839411433544) (lf 15235375299) (lf 15235375299)) (node (lf 8121000009) (lf 5682263782215928414216) (lf 8121000009) (lf 8121000009))) (node (node (lf 1663115) (lf 98965375107124) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1026906484061798428) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 1035947769519194202) (lf 14698504387) (lf 14698504387)) (node (lf 1126035161941164210) (lf 6051198665889813790732) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 1080973870792310856) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 8412616116499787612212) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038103) (lf 1130500272888872972) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 828750302298767380) (lf 3195149) (lf 3195149))) (node (node (lf 6789122479188201341064) (lf 1080990363735162982) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 1008906379203444790) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708973774) (lf 1130507971080994852) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391803) (lf 6493992588950267789338) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 774702708119928856) (lf 999910180299456586) (lf 1409359877)) (node (lf 12148056227) (lf 1080947481909264408) (lf 12148056227) (lf 12148056227)) (node (lf 1876165) (lf 1026930673317609544) (lf 1876165) (lf 1876165)) (node (lf 1941677) (lf 8191047997842755108872) (lf 1941677) (lf 1941677))) (node (node (lf 253969) (lf 98965107228724) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 8855256905078282829868) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 123153758896224) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 6493929530858903093260) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 1117010364392734806) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 8855446060660679245876) (lf 12282388643) (lf 12282388643)) (node (lf 14430052505) (lf 1130507970007253012) (lf 14430052505) (lf 14430052505)) (node (lf 3293463) (lf 891813891221798932) (lf 3293463) (lf 3293463))) (node (node (lf 119857170497674) (lf 131949851967499) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058205) (lf 963880277192015930) (lf 12685058205) (lf 12685058205)) (node (lf 6913040483) (lf 1130500274902138922) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 999900283084193824) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 83572212875288) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 8855256896282189807644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 8486484176279750525014) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235950) (lf 8781397851398063046664) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695879) (lf 1116992771199516683) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 963864886713696300) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 126452293779558) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563640414) (lf 720652911562194956) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118207768879251) (lf 1117012562409111559) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 1116991672091082804) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586635) (lf 1130514567211335702) (lf 6107586635) (lf 6107586635)) (node (lf 3211559) (lf 720658409120333846) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413179532) (lf 8412526029114077249560) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819341473) (lf 1035947767908483130) (lf 12819341473) (lf 12819341473)) (node (lf 129757741859012) (lf 138001461477438) (lf 129757741859012) (lf 129757741859012)) (node (lf 3490139) (lf 8781415881189735350308) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 1116978478823964700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 8412679153700431380508) (lf 12416508041) (lf 12416508041)) (node (lf 4899512329) (lf 1080981566769725526) (lf 4899512329) (lf 4899512329)) (node (lf 140753663525040) (lf 7305766411889671651336) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 11879456909) (lf 7114014731) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1116987274044571692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1130500272620437512) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 88520954929301) (lf 1117015862219309152) (lf 88520954929301) (lf 88520954929301)) (node (lf 135801968320663) (lf 9150485880549023481910) (lf 135801968320663) (lf 135801968320663)) (node (lf 191321466421276) (lf 1130534358689366042) (lf 191321466421276) (lf 191321466421276)) (node (lf 3244337) (lf 909828289865531414) (lf 3244337) (lf 3244337))) (node (node (lf 87046200935750735069642768) (lf 8486403077401597247512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153025970829459616) (lf 126450951569466) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 131407143297191) (lf 1130534361507938372) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 828759099868315690) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 891813892698193962) (lf 548869)) (node (lf 10805813401) (lf 8043744270026546003992) (lf 10805813401) (lf 10805813401)) (node (lf 4765294659) (lf 136347495776314) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 138002265931850) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13490069641) (lf 900814492534374444) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 8412697168098940895260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 8855446081551400173658) (lf 13490495625) (lf 13490495625)) (node (lf 1666396739890462770) (lf 882780299124572168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 136347495383051) (lf 1204243) (lf 1204243)) (node (lf 1369155862660497424) (lf 819754095341912116) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14094467220) (lf 1130514566271811592) (lf 14094467220) (lf 14094467220)) (node (lf 3449251) (lf 675621313334919188) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349911) (lf 1035953265466703883) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 8855401025763917086774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 138001058627616) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 891795194960723990) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335431) (lf 3359103) (lf 909831590682116158) (lf 1335431)) (node (lf 11476983971) (lf 8486529178191163850776) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 981894677043822664) (lf 13490495683) (lf 13490495683)) (node (lf 61030076604459) (lf 5682272789415183171592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652990688889487364) (lf 981883684142137396) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95669055742090) (lf 8855473069064303984668) (lf 95669055742090) (lf 95669055742090)) (node (lf 15839346884) (lf 1080983765792981082) (lf 15839346884) (lf 15839346884)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 981902375571374166) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 900818889976905780) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 137998105182220) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211535) (lf 8191075026037589147668) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 126453166358630) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 9150611981338590085174) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3244351) (lf 891813891624452122) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 963853892201398296) (lf 891817185193279550) (lf 2483200005)) (node (lf 11611185285) (lf 8412526031313100505116) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 8855473093253559795784) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 7231844327605877866504) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 981884783653765174) (lf 385055) (lf 385055)) (node (lf 6936768500368374268044) (lf 1035922479140782124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 8855473108646722584676) (lf 13893198023) (lf 13893198023)) (node (lf 17249018041) (lf 5903651734897633214476) (lf 17249018041) (lf 17249018041))) (node (node (lf 6641530511650192507012) (lf 1008926169741606923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347856932) (lf 8855464075059188760628) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040009) (lf 1130534358286712852) (lf 2040009) (lf 2040009)) (node (lf 3195163) (lf 8191246162823429537812) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 7379400274593406222360) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 109958276907066) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 1130514568553513002) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 8781505950983259668512) (lf 3260747) (lf 3260747)))) (node (node (node (lf 188423) (lf 819740903416971292) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 1116978477548388380) (lf 12282355879) (lf 12282355879)) (node (lf 8486466157489772093574) (lf 1008923971389489238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974385) (lf 7453250292487068925960) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 117656804573242) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8855464070661142249516) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078722576) (lf 131949851967594) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17249018097) (lf 6494019602851450667020) (lf 17249018097) (lf 17249018097))) (node (node (lf 7896026202252887867526) (lf 1026943867054456839) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091763) (lf 1035927976698921014) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066955) (lf 1130493676758532122) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 828752501456273430) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 7379517368183718068248) (lf 2080595991) (lf 2080595991)) (node (lf 17248542897) (lf 1026943867054456890) (lf 17248542897) (lf 17248542897)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 8781415882289246978086) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 7453340383171314171946) (lf 548875)) (node (lf 15100813469) (lf 963853891597418520) (lf 15100813469) (lf 15100813469)) (node (lf 13624713411) (lf 136347898544186) (lf 13624713411) (lf 13624713411)) (node (lf 8121016421) (lf 138004682096720) (lf 8121016421) (lf 8121016421))) (node (node (lf 106507) (lf 1035922479140667403) (lf 106507) (lf 106507)) (node (lf 101166882275464) (lf 9150566931048665137180) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 1026940568922259546) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 8781541966586139164680) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 981894679258415176) (lf 10134659219) (lf 10134659219)) (node (lf 1450159) (lf 981883680853540916) (lf 1450159) (lf 1450159)) (node (lf 47834326425623) (lf 1130484879725854732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 6272586620770541846548) (lf 3178761) (lf 3178761))) (node (node (lf 88520954912905) (lf 1117018059967332363) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107974297) (lf 8486484158687564480566) (lf 101717107974297) (lf 101717107974297)) (node (lf 105784551419033653416149022) (lf 137999447359520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522869) (lf 6272613645666841002010) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597579) (lf 3473791) (lf 107764488208452) (lf 1597579)) (node (lf 15235113123) (lf 8855473066865280729112) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 8412724213885960978504) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 7305586267904576503816) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11611021453) (lf 1035926877187244043) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 26941055131685) (lf 26941055131685)) (node (lf 15839297676) (lf 8855464099248444571744) (lf 15839297676) (lf 15839297676)) (node (lf 7986798679) (lf 666609716033650700) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 1008923973604081750) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 8412697181293080428596) (lf 3691405347) (lf 3691405347)) (node (lf 1761481) (lf 1130488178797658132) (lf 1761481) (lf 1761481)) (node (lf 3326223) (lf 6272640663966070390804) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 136348770959466) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 1035927978309894198) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510223393) (lf 1130507971215212582) (lf 6510223393) (lf 6510223393)) (node (lf 3547567) (lf 8781541976481743814682) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 8781560015069509140550) (lf 10000343173)) (node (lf 15369281669) (lf 9150395794262824747036) (lf 15369281669) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 1117002666804592712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291535) (lf 6272631650169745866760) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 1035927976698888203) (lf 1187979) (lf 1187979)) (node (lf 8707709974640019669132) (lf 8043681230626878980140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1117018059967381604) (lf 16040714439) (lf 16040714439)) (node (lf 2056429) (lf 828747003226963980) (lf 2056429) (lf 2056429))) (node (node (lf 47830836387863) (lf 1026940571136852058) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 8855473082258443518004) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101141145) (lf 1130494776001740822) (lf 15101141145) (lf 15101141145)) (node (lf 3178785) (lf 7010456384819777716246) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397517) (lf 9150287705672744402968) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672799) (lf 981902372551442490) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 138001058758704) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 1071944679627030560) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 8412616103305648078876) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 9150611998930776129622) (lf 4899528773) (lf 4899528773)) (node (lf 7583965233) (lf 855785093397463048) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 123154362794042) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 9150620983040286703660) (lf 16040468655) (lf 16040468655)) (node (lf 1761491) (lf 1130484879457419272) (lf 1761491) (lf 1761491)) (node (lf 2105585) (lf 7453250294686092181516) (lf 2105585) (lf 2105585))) (node (node (lf 18143619768341) (lf 1035951066443415563) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 100064014319670) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868826) (lf 138001058578458) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3375405) (lf 828755799991205910) (lf 3375405) (lf 3375405))) (node (node (lf 6375596055) (lf 1026904284635545624) (lf 6375596055) (lf 6375596055)) (node (lf 12685025441) (lf 1117015860944044090) (lf 12685025441) (lf 12685025441)) (node (lf 61029808365639) (lf 138001460625470) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424613) (lf 101166210482214) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 8191264189316566958122) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8855419023669752184856) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 8486466154184659615816) (lf 14161600707) (lf 14161600707)) (node (lf 8121016393) (lf 6272523563778688778248) (lf 8121016393) (lf 8121016393))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 58827026571307) (lf 8855446047466539712540) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385788735498) (lf 1035947768177016922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 7896107282434980642868) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 1130493675819008012) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 6051252713483388846100) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349897) (lf 126453166194790) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639129) (lf 981884782781349942) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195727) (lf 1130496975964553252) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506487) (lf 7305631313796454940698) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 999907981276201030) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 1116976278525526040) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 9150593976835685220424) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 6125012661583527231496) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611119757) (lf 1116991672695062580) (lf 11611119757) (lf 11611119757)) (node (lf 1351106279510458404) (lf 9150395803058917769260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376005711) (lf 9150621011627589025888) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 5903633720499123699724) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339658901) (lf 117654858416139) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 8412724202890844700724) (lf 12282405043) (lf 12282405043)) (node (lf 16711950551) (lf 1130496974890811412) (lf 16711950551) (lf 16711950551)) (node (lf 3211543) (lf 7010555462912068419604) (lf 3211543) (lf 3211543))) (node (node (lf 981870491076804746) (lf 1117024658043895920) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1548461) (lf 9150666024534118629430) (lf 1548461) (lf 1548461)) (node (lf 17248821409) (lf 137999850012710) (lf 17248821409) (lf 17248821409)) (node (lf 3211591) (lf 891813892027105312) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 1116976279532273688) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 8412535038512355262492) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1117002667207360584) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058063) (lf 7453232278088559411208) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433739) (lf 1080963975187660854) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 9150485875051465343020) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 1117018060370149476) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941693) (lf 828750301761896460) (lf 1941693) (lf 1941693))) (node (node (lf 84023517546404981246148614) (lf 119853881704459) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 846776247694688404) (lf 98964503085108) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1794139) (lf 1130507970141470742) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7010483406417541988374) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228692) (lf 7379508360984463310872) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819284142) (lf 117656200593466) (lf 12819284142) (lf 12819284142)) (node (lf 6778560549) (lf 138000521101360) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 7010528450110397169700) (lf 3408215) (lf 3408215)))) (node (node (node (lf 40133852209157) (lf 1080949681536499740) (lf 40133852209157) (lf 40133852209157)) (node (lf 11208532105) (lf 900805695837372444) (lf 11208532105) (lf 11208532105)) (node (lf 4899528713) (lf 1035945570495938646) (lf 4899528713) (lf 4899528713)) (node (lf 132507124990128) (lf 101164197216264) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5436219409) (lf 126453166161978) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 94566456573996) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1130493675550572552) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 891813890684928012) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 1117015860944044039) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015642742935) (lf 8412616117599299239990) (lf 105015642742935) (lf 105015642742935)) (node (lf 794715) (lf 1130514567479771162) (lf 794715) (lf 794715)) (node (lf 3522861) (lf 855785094336987158) (lf 3522861) (lf 3522861))) (node (node (lf 53328528777241) (lf 1116976278525132824) (lf 53328528777241) (lf 53328528777241)) (node (lf 17248428193) (lf 1080989262411497530) (lf 17248428193) (lf 17248428193)) (node (lf 127008828350631) (lf 1130514570298343492) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 891803991053746214) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 7305766433879904206896) (lf 1335429)) (node (lf 11208532131) (lf 1008889886529028120) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 963880279876485192) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098313) (lf 828743704423596040) (lf 8121098313) (lf 8121098313))) (node (node (lf 1155085) (lf 900818890580885556) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 8855464061865049227292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 1080983764853407834) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1080973871060746312) (lf 14161240211) (lf 14161240211)) (node (lf 1450129) (lf 8486403092794760036404) (lf 1450129) (lf 1450129)) (node (lf 16577650887) (lf 138001058463756) (lf 16577650887) (lf 16577650887)) (node (lf 3244301) (lf 7231844334202947633172) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8855446061760190873654) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373654) (lf 1130512369127571492) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440955) (lf 6272640667264605274138) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 810731504870522904) (lf 1071967774337515594) (lf 2483101701)) (node (lf 15369281699) (lf 1116976278928293912) (lf 15369281699) (lf 15369281699)) (node (lf 1613957) (lf 8855464086054305038408) (lf 1613957) (lf 1613957)) (node (lf 1957999) (lf 6125039683181291503624) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 100059450884103) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 9150404810258172526636) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 9150666047623862812768) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 828744804203675660) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 1117010363385823243) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 9150593965840568942644) (lf 12282388627) (lf 12282388627)) (node (lf 16711868569) (lf 1130512368053829652) (lf 16711868569) (lf 16711868569)) (node (lf 3326231) (lf 909828289731313684) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 136348502573176) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 981894675969933370) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 1071957877122252832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 774704907143184412) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 900805692213379100) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023109831) (lf 981902373625217110) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317645164718) (lf 6494019600652427411464) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 1116992772475125814) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8486484153190006341676) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502259728) (lf 9150666050922397696102) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1720444884563640382) (lf 8781370831999322030092) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 1117012562409111563) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 900819985864540214) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107521051) (lf 137998776270870) (lf 6107521051) (lf 6107521051)) (node (lf 3227943) (lf 8191075027137100775446) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 8486313005409049673752) (lf 2214846491) (lf 2214846491)) (node (lf 12819308721) (lf 119853881704506) (lf 12819308721) (lf 12819308721)) (node (lf 129757741858980) (lf 138001998348358) (lf 129757741858980) (lf 129757741858980)) (node (lf 3178845) (lf 828759099465662500) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205143287027277830) (lf 85771236130844) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589989) (lf 963856089278496796) (lf 12416589989) (lf 12416589989)) (node (lf 5436416009) (lf 1117010363788755030) (lf 5436416009) (lf 5436416009)) (node (lf 974947) (lf 7453340364479616499720) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 9329000506) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 7379517383576880857140) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 138001058430984) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 6051207677487115059220) (lf 3285391) (lf 3285391))) (node (node (lf 84122774184073) (lf 123154363039840) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 900819989488533558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1130493677161185312) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 101165136740374) (lf 3260721) (lf 3260721))) (node (node (lf 10625756950164884652056) (lf 900803495471939608) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1153025970829394080) (lf 1080990361923141690) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 135805189808295) (lf 1130514570432561222) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539307) (lf 7010555475006696325162) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p41095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45160f381eb1ac145068a08dcea287001c2265141a27a12c400482772275002616d86cb060243943bc800900ce01ac37a8d511ab61d9c847829f227f189c6ae513d8122024c6b5513b81ee03bc6845139843e015c36886cf0d2a1a4c34890db06aa048412a907d226f10bc2ee513185ee025c876807100461b4436683d706d60ddc3bf840301c2431c8988dbf1aaa373c6b782e103ce0244258806721ca03dc6f151359ada079c6a951339ad6079c6a851319b9e44c46cd50db812e075486d5131855e36fa897c8210e6944b6033803f01da05cc895c079019a4386870870ea23714440ac51018cd60c1a3a5c8050e951dfe36886cd01f6100a011c6d10d9e008c88d80970efe02bc17b9101059243b611382aa815f1dfc6d38dbb043201a401182ad0da21b3c05780bd018e43b46c983e51bb60b2417983d721df0d6c89240af804602bc1898dda815f1dfc6dd911b012e008c15686d10d9e0bfc16482f3055600c48658d7d012202bc89480f321dd02be179911b012e0aac01380af09620382894c2d7224f01a4872477fa236008c1628ddb0586373416a8093055a1dfc0df910f1afa449c17b83d706ee358c03381e72205449e6f3912707c2364a893d11b00460b146ed82c31b9a36ec03482d501260ab48769102a20b44143ad512183ce054a888c7790601431e0e7910e8eff43bc3bf91271a191dfe88d80230586373489082f71b76036c1628ddb05aa024c3bf911b00460b146ed82c31b9a087416a835b2222431a893c2831bcd4496180908704b1448e410875aa24307cc88d8023058a1b44366911f87ae0e44201511d90461d1a88dc02322020c6636886cf059a0b4404d82f3223102be01186d10d9e033c0698319015e0b34168911984420aaa057c0af0045445e41087b4a22b03343a388230e4d008e0118de6a227038425881fb019a43843a7510f8d9643c604c81b8a1bb43740e180971a5543561eb82ed08051bfe34a868900de01c41c290d4804743cc6e690f10046009403680d101b6432c68683e11afa0f7c6c990dd0dfe376a878c3e121e20f7c6ed510b8dea1c3c03c50f1a1e6373487882af1b4e0ac46958057012e0b5488586cb1b2643b41418d0d0dfe06fc05c90d303720d6c1b6836b1afa358c6dd810d043a443a37fc2d501260f5c1b6836b1ac636ec0b986fea21743c48798dcd0126034c06b82d305ee0bb46dd8ddb055e0ac46d38d2b00ae02e40df910b07c2364c3bf82831a191dfe37f816d02ea05cc6a38d63021e058a37fc0f321da01a40fd874f0ea21d4c37a86fb0dfe1c94389877f019a01fc18384d71c1d442e06980d721e6373487882ed1bb60abc6d382b11a56015c05c82f71b760874169835b06da358c1418d0d2222364c0e781d52215444603482590eb61bd438780ef21da443c0b9800300f1443e034817302a60964886c73b100a1d82885cd7d021a079c0348d47050634340b8803d01de44260a98079220f1cd4882c8210e1d43c687990f11b9944061ef8de6a1e7026c87950f1a20243c40499105012601bc87883d706b60ddc6dd8069043a0b7412c875f0df61ca488390f1063e0f946c9910b01c212c488480cca217364c3688097013234ac0ec8d7d0386217a884c0f51c1d441e8818ddaa20b0b4c17b82ed1b76376c0349102a203358c03390f122020b4c17682f31bb637340499103a1be383a83bc09d20ed44061eb83911bcd43fe39e821d04b243f63808762a1f7083c2dc50f990561fe641287f8a1ef03d40fd50f58ec60334380872ca1cf1b2c87350f385e60a9a878d0ed21df364c1f08de6a1db1b2c0ef81e11afa358c875c09921cd031606380c521d3087412c50c7a18e358a873c1170379439618080cd21c71de4870c8210e49437e36580f706021de437a8725019a12cc25a90d6a1bb06fc0e081c31a8e34ac86dc0550171436636584c1097a435e702908f1c15435606d83d6a1a7034c1eb50d187321b22867c43d0bb94336126908ca1971b2c864c0990379431e1b68de6a18b1b3c3668799864219f2385c70b0f31429e853879a845708a4115869ca13f0ee484f50c384ae0d821a2c12304660d1285ec70d2155209e35090bd0e1b1c3441350c182be0e1285fc0ad095d42f635086e0a1770cac85cc6c5069242de40b8787904a1e1a386c70d102a1b1285ac33706a942ce0918348a1631b9c36450af8d421b12856d07b006d42ae35686e08f2320a43c850a9904e429e4148784a14b0ca41a4481182a20d8a3a1c8110d0d1c2638487428e0f1c1c3ca83628fab20a43ea478990361e22851c32506230c4407050a1806200cc2e8509f841602b40ec509d8d66426e0a88514a1331a4483242a385e60a8a84bc2f10549425631c843d094d424e2948523024142461a78113028d423e04e84c7082a127a846c39b21170ed41a950898606421e3ad88210ef1421606a8214a10701b407f818f011542063dd907f900a1cea83ec0d901ba00da83dc223044a1a7283cc073098e118283bc4c9093d41d626880e0a0e703fc0368199090e022a838c44b09be41be3da906d90421f32835c2ef0cc541a668385631a15419e1df86d8a0cb0ee436c47ed904a1fb2831c69320c318f436c505f8bfa414a82ec6df102a416e4148826a0b31a9436241b7823e06da82bc6a70d89415627984f5006d414e11382f104e1) (ReplayFast.packedGroup 6 0x2ec182c4b90986380205dc31922ea024c400918d0d121a443059171004603ac16d86cb0176034c06a8ac704260ac42d08d2881770c648ba80bb10021a24348860b22e203ac01186cf0d9a19e41828af10562348c6898d270cda11d48cb817f19d92bc65758af10c862bea694c0931a32344c69491a322e52b1e16d86cb15be2b1c5758af10c8645da8bac801231a008c07582db22ea46746d48dc519f6130c077919f1a3646bc8d551b3819a02948d8c72510421c6a8cfd1751002467467d8dc5233e46be23a8dc8a33b026c17982a7233a0c628bac0bb00de1b44366917501360bcc15382ab07ae0c6400f836d01f2022c0c28402a35b025c02680b8a353300c3218bfca32f1b2c64c8bff034a2a9a0bfc06f0da2465c045818502fe075a8cbc6d1009a013c0ed5175804637142619171227a02ec400918d0d121a44305806f01d60b6c36786cd0d9619e46e480f70cda32645ff8c4722ee11b40698dc3031645d205dc801231a1a24348860b22e2008c07582db0da21b3c36686cb01760c64879913d2352346c6b58dc501d2130c33c8dc90cda32645ff81a522ee2a9c8cb83e103b146ae01d914300fa096c38780150dea1ed422651a9a2e202ec2358801004603ac18291a781ee03a469340bb88d620048b880eb004602ec8cf913b0609469625f84c31bfd1c163df80cd0e0a1cba8a1c75b0ec61bd4380870f0f7a450a8cfc801233a463434486910c1645c4011919f01d5468e3af81eb0df6468639480cca33f1b3c36686792335467604b82f3054e0f5c161836d050d466e89d82db0d9644f46b58dc51b9233ec261866d19322ffc0d39193819a1c9439486f50df61c3c3dc9143a28601f205dc46b1002463434486910c1645c401180eb05b61b3c36686cb0176464c33c866b1336336464c8bff19c21934243917705e635ac6e28dc3034e101c066844d0e52466640987b8a32f0bcc6df5177a2e20f5c1ad83070ef21bd4392875b019a097c8bb519585860a9a8c9c46b060946463b187e50f790c16049918d0d121a4430582db0d9e1b3433c90e7060a45cc3ad875f0dea1bec3bc8729231e19b47008d791c1a130c0f580cca31f33645ff829906050c1604982db1b6e35a46dc84b90cda07ac66c8bff019a0a64182518d80d201ac6d950e781260b6c36590e7097219b466c8c9917fe0a6418187790dea1c943ad80cd22e645de0d38d68a1cf1b2c6db8e0122e6130c87340bb9002008c05d80eaa1cf1d8c38087bd089a113c20585091c0e13242d240bb81ee02ec026809705b645dc8738dc91b6e0bcc8c5c25b2313085c15551879b220f846f2517781e602ec16d90e722e636041f08daca2e7087412d50e781ee03cc05f80bb0ec61c043de90e71b160f846ef50e788d611342038d8f20e637e2075d0e701d633f4076917681d7200401180eb230e373c6d58dbd043a45cc17280690da21b3c36686910d120a0c33a8603059217ac12d875f0df6200c6eb866915da19448c2c29917fd45f636886cd080544d6205851108a1439e0758097100236ac0119185230e36f48c480df21ce44d48be50e7843a0b9403490e722f545b6365917ea1cf45c46b6917305ca01a43af86fb0e52033487381eb1b0a45b46ec5189900236ac01180eb230e36f410e8097230a45cc17280690d961a54348868907ae0e441ad86ff0efe0e1412c80e122e21d7c6b686fb0e5203340f58dd9099a13243058dd31baa17c43138bfd034e325a8c3c09705e60a9c16183d707220a228c2c091012635b46de90cb05e6460e01882aaa2fb45cc1728069019a1ca437d875f22f20d6c1eb82f31b7a08748bd517980d2096487482171b7a0bcc1555135812e439c89a916fa18e3612075c02322e620046d582e500d21b2c18c8d1d21e6023c6de80eb22f245f406683d701ae037c8738d8522de354c89a81ef221e37648c0c20f0b4145be10e82e500d245c48c08d6d1ba607ac2f88dd904b645bc6eb50e783be07846b690e71aa5460636591711ada07ac6ec917f8a5216928bec21d05ca01a439486fb0ebe45ee2f5825aa2f3347407391779b0a0f846e7517580a6022a075c801004603ac6eb51738d9612fc26191639baa423c6e940eb9b560c648798dbd043a0b94034835b04b21d7c37d87291a3a023c07584b9019a458c8b88d6d03d6077c6ec916f1b0945c604c90e6a2df023c25c875d0df21f0c8b684c9099a37546e986270816124a8b6c6cb22d716d42d051638d2a1a241c883849003008c17b88010632458c1eb839104d6373c68f82b10d9e1b3433c866b15f72bb4579864715f545a606687250dea1de43358302a2cf024c15880e9001145968478e02a2c7200418c90f305ee36fc8b0c36b07ad457e083810d219635aa8aecd75211e35da8adc0790006054a8acc0f7097245028abc3050199455605183010e3a44c6411877a900344c413a8800a2a745340665149a29203328a8c8130e71453e2888d54a29b1ce48a5c8130e5145263959139a0fe054a400c2f70efe44c404b90ed00e2008c36886cd07ae03842018377218e44e41568800a283033433683058e5a0c143c0c7010f01200625886cf0d9a1b2c8a080bd018e44cc89a83010ef21bd44009147099a132433c914903ce357c6ae866d0c4e30140d38c9ea29335e46bb8d750cda189c2f48650a28f45146bd81ef1a91)) (q (ReplayFast.packedGroup 6 0x47666c681e11ab947461b68162a2670cac89951c9a3a235240ef8d4aa273360c0ef81e11ad645c46a8464fa27201a43958761019a193c130517ba2f6472468d51cf8d96371c8478dc4a253026c17982a7055a44a28e2d14b21d1470e409875ea37f354469b8cfb230305c40a9517d81de03a4676517b856a0ac46cb4d598ea22bee4098712958f1b2c683908f1a091c0603491c48df7189c6da46f582e607ea326cdb5211e36ca182c067019a45340ac40bb8d96142428885a51b7100261828801158e36d401180eb017619348ec8da901261b2c8478db309861a24348860b237e353c8c086cf0d9a0f846c081e1001219d414c866b0bd22ffa326c6cb211e36cc2618d4f00ce46fc16d917d232e037c17991c31b52024c06687251b6e1bd433691bc860b02ec01180eb05b6200436586950d1201a418286ff070a45f4869919701ae037c179864d211e127c0108033080a103c86586fb1ab635646a884c30be245cc3b187010f7a1134235847119e2066404546fba27a1b2c847806905b636fc6ef8d6f043a130c2f881e704b61d7c37d87291bc62bc607b80cc8c9b0c145638de0860b460405d802301d6200436786cd0d221a2457d86750c060a0c119806905b61b2c1e0913b0bd60c1457882450cd633844cd8c9917fe2d3c32691570656069c899c347214e0eb26fbc8290f350c162f591d922760b6c3358ce113360c143268cfb1aa245ec8994afb958e02ec075880100461b4436786cd0d221a2433a860315f6476433585eb0592365c1828af095f71a4436785df05160e8c3688df7239e4764164866b15f60abc15a8dc51a3617c466385d70946370a8ecc2f323af0e441eb51cf843201a416d86d10d9e46748e7825b15e219ac3ad82c90dea0bcc3bc9197060603cc6c64df780da1b2c84791cf0cd617ac57d8cc70632175c07c804d1bee120c04551cf855a0abc8798dc6a3032b1c075880100461b3c36686910d1219d43019181239d475636591d3a11e38028e7c6cb1b6a423c3358db30bd233628dcc0f301de33d2563c023158e189c8dc80eb100246028b3c21d053e44463b386f522212b1e8e79167237201a401184bf012a03ac16d8ac721e6474c8ea8d8303c2033439486fb0ebe45ec67d82831b2e17ac10c825aa2f701a40f080cd0e521bec3af87250dea1c3c0b98079000a45ea8eac3e122cd474e87980f322670f846c14ac7a39e459c8dc8069004612fc04a80bb01d60b6c36886cf055a0c6456382c9050633ec33580ef22ae078489990c71b052b1e18c8097055a473c8dc8023097e025405d80eb10021b3c36686910d120bcc15591970062432c8e8912901e6359433a86030cd617ac56351d183c2079c6b251cfa372008c25f8095017603ac40091cf1aa2026c17982a70556465c15680311a96432c0798d4903be44a28e7c627230147363b491a3a2620c0a8c0c6cf0d9a1a4434486750c0619ac2f58cd8a2cf02ec6aa8801017645f48cb80df22ce079c0f786cb1ade46046f25167900202ec8be919705e6008c25f80eb1b7e459c68f90c7234635ba8e5c1bf0359468e0118801017645f48cb82f31b7e189c8dc84bf012a03ac16d86cf0d9a19e46f180f70cda468a8e4c2af1a2d420e0279082a38f2ed45d88645175146e640091b91b59471601e8078a3871b2c0f381ef1ad236e48c0d181221d46e640091b907c236028dcc023100203ac05d8d4f00ce12fc04a82db01e6078406687250dea1de488051b581e645a28cbc6950d120f841c283d6817720048cb80baa33b36d42f88dfe817702ec400919d236a46e46da51c190461c728dcc80100461b2c84791b8a37f03dc6db51a3843a01a43658c9f23461bd48dec779060d46ee1ad90e8a36f1b2c6b48d770be2423c6ba519da2e202ec4008023233a17ac6b4519d8046467405d8801236a189c8db8db922da46e62f48db2a36f1b3c36686cb0ac6328c3228675193d46d601185eb0175468e3928767019a069c150519f9c0245b4706519da2e244f405d802301d60b6c40086cb1b5235ac03485f11b8a423c8b6919d1b8e372c25f81eb0ac6033439286f50ef20c1c401c6450c82328a37cc057017102ee8b8802301d60b6c40086cb0176423c8b68803232e36a46e58d6b1b8e13148b68dcb0ac607ac04a80690df203348cec0f71b911be604a80690e4e1ca437c86fb0f861d7c12d80150921465e04d82f3054e0aac1eb823b06da0a228c7c09300d208748b9829f0eba45d641187689007008c40080eb017619ac401514ba2961d7a4d4c20f0805200e8b6917105b645d425f86270ca2200c37d875f135236e48bbc06922e526a636786cd0cea1b2c4d48c9f22e6158c6b45175812645b4365908f22e20b6c6bb8db51c1201a48b984c503d61d7c37d8729019a03dc703516d899a45b205dc02301d6200436786cd0d221a243059175017619ac33a8305a30a336205dd1751002463434486910c1645c401180eb05b61b3c36680bb1ad245cc3ad86f50ef219e46bc80f70cda463a05dc6cf060a02ec40086890d22182c01180eb0d9a19e43358ac69a53190c64e4ac7816e465a182c8010d121a4430580230d9e1b3469440bba2ea20048c686890d22182c8b8802301d60b6c36786cd063202ec1828ac7056234a633c8af0958f024c68c8d131a2a45cc07981df21e902ee0758023234e) (q (ReplayFast.packedGroup 6 0x1b4436586cd198a034c06f876b1ace0abc15a8d6b1a260aa417a801f1afa02e436d8d7b0b42083c1ff476b81d60cd46b88d6d198a23fc1568275050633cc0778a391ad2037c6b88d6d05b223f447c8d6b05fa0874150876b0ed2204c411875f0ef645cc68fc5e719a30c1c333865a998b0b6407588fd11fe23e415682a71ad60abc9078d6719e609d40778d69043a0a843b587691026208c3af877b22e6179c2f583071afa1e6e333865c866b0ab48799201025235ac6b783a307c2479c90789f31aca0cce6a4817319e504a6900915f23ae373a075c6d10d2a1a2419a879b10521dbc3c2812924020ccc68f9171074e478c1c2835504d603ac862800881d7026436581b9074e09ac900915f23c61b4434886cf07ca09cc19081dd0bbe197404f802319a203ac4da8235198a19146664cd196ae334411a82bc9a3f0ccc6b74cdd8d56161c370433382520a5690091d6825304a419982951ba2337413f8d1f1b3933761998ddc852b04a41998d7122e2355c1568b071b820a5466e83350f3620a43c282af056234849048d3d0212481c4dac32b068d04a619983350f3620a43c282ad06b60cb44da83a7160e370414a81291b5e377413a82791b3a0abc6e8412986b60e9c1568b071b82024c6ee8129055e0acc6e88d21050a340407e91711aae026436581bd218e00940198d8903c244b425880e1093e0bbc5c8cded097e37ca583c099160d04a66ee8099055a36741a3828304fe34046e881291a420ac46e08a3984420aa2094c0ef241645c46ab92091a7a04240b8870123f204a24dac35b066635c41d3d20107ad0cce15686d10d9a0f041d3833306b60cb41e389b5136228e46b582a9054e00c411382e91ad20fec1af83a302c6352251cc9b507820ab434a9219211a2d5c51c8b07855200c48654a398d221b3c51c8d9686670e9c1e083350f3620a43c282ad0da21b341998b07172202641fd830f054e36fa5c8c2ad1ad62e4404d8ce7842e0aa2583c3910d221b3c901834704664852199c3a707820ccc5834335866a0f041d383b106660cb4583c32b1722480c8b880990da21b2c34a868907062c1c1aa811103792e4615686cb0d9a1b3c6b5809b05520a9c01a822701be0b4c17482f5093e35a46b68d7d1aee01a412c8095097e1d8c3f2872d1af219e407b866d019a0f2c67343a7852a0e9c5c88d7f1ade483c13a827f19e635a46b6806501de43a43ad88210ef20c1c3378d789aff359c6b78d1f8d221b3c2ef8391174608d49014b91874e0ab434886cf06b60f1c4d88b911ade09d413f839b074635a46b6835f05623524689816300ae00c4867825497231a5434886cf1ace42345ab8a39846a177c66843a7874e0f045c883c72432347c1d18a390d2a42345ab917101321b2c34886cf037a04446cd85df19a208d48f08d7e9b370a4c1f890c722f634741598d989a3f1b4436683fd218e347c1598d9aa4331b2c65180990da21b3490b83fd0372083c2bb8cbca42f08cc1d2839b19d22d5c909c34724231e3c3d7881f20ad2e468b883a707821a543448cdd242608cc5c882750712480c1d28bb3068e1a849084b91a2e2026436886cb0d2a1a243668b90a42745c404c86d10d961a5434486cd24262e461c18b9107fa06e410785771739484e34a908d22e2337434886cf07222c1c1d28bb30d42484c90ac2350bbe2e8a909c34724231e3c3d7881f0d89337634a86910d121b3c5da838307120e6413a826b19d2177c66e92058c1e334219ac6d10d2a0eb41d78335065a0cac14a9207176a2d5c1c6835523c64812906d1fd0805481e903920d01d633cc6b7920f850a0a0c6b682af1acd48361568d711a0245c46ab920d1a4203e48d69209039e34f46c4816f22e2355c07c91ad039e36240f092091a7a019c0a987350e76208440287310ec204a487480471b5e09dc6ce520d85660ac46ce82811ba1481e36592071ae202648b88d57241e36240de90c70222348469e80e502e24832907d1711aae03b40b9920da416019403c870f0e222084411875b0e6643a46d781291a420acc1588d9d04e63742094c0990d96482469e8129037e06e2904c0990d964822905c0990d9600ec01e8d211a7a482608881d10375481e07592059ade480e1c8839b160d03ae90086d10d9602648f181b922be475c075809f03ba0f946e7520185f60bb400440eba2e2478c36886950d1203ac190830f07be0f5c1aa838504d62d4c32e8b4d223f191401140eb8da21b340758d1d05f6431c88f515fa2e21a5434482ff00120bec8eb83d722be0e128ffc32d078e0eb28fec0fb21b547ee0b981711a62431c68751f98e66208c38851f79ad6189c6bb5069a0d233ca8eec10d06091f2617f800905f60f5c87991dd23d60bfc00482fb0d2a1a2436686cf06b60e143e484cf23df19f433047c9a2e244f48f8918d23de02fc07b8dc923ea132c2688db71af238347038e0121d2102c2b187630fca1f2424851f58d221a248f9c6070cc947c616a82d71b5147be8c683010efa204c3af91ef21d236b28f7d18d1b5237142f6825ea3db13442d051eb85fe002417d83d722bf09ac862d0c50cb9446e0338dcb1b8a457c0f7911aa3d3130425e864ca3cf0db41eb51e581f246b28f1c11121954786699816f1a99474603791d0a3bf197433286670962455a8eed1db05f6475a8edc2ff0011) (ReplayFast.packedGroup 6 0x11ac03e480f904a203c343522b80b60d440ca8146a43f019490f522987520f42913cafb0ef9489628d8deaa447019403f52218a12169c2cf521f807e01e290ec17301da0b5c884521b8bce199290ccdcd1afe369a90bc6cb0d121b343498093012a360c6e391cf211e144429585b91b9216b4496521580ca44aa909c2df05aa3742907c5ad0a222f42885c0652215481e2fe8664a40b189c7045203807600f468c92091a6947a636591e8a3f30b9c6e651eb9b361b3436786670cea17f46e28dd31bd60b7c0778306a3c311dc22651d78b5a1392884c06522b61f943b1825900220014884515b80ca1c5c39e915aa1b3131486c514ba296097a885d10b0e4946d66e8835f1aa519260f0910f0da21b2c04c81bd022207cc0ee80fd020e06fc16e821d0126054c39a873b104220143a7872b0ec207f406682610b4e1b2c04c81bd004a12c432480e10b420bbc86c8e10a3470bb41eb51199b3236f404d9118a31f0bbc3305169a2d235f26bfc2211afd4626037851d02c945a61d48dcca2cf088416651598f5a1efa88fc09705820a9a3a6c7e50e9944468d880cca1db1c9c066506da0da137a870c0cd09ca41b68368724a18b0bbc33950b79b7a0ea46e84d9b81362aea6bfc09b057e0aa26accd5903f534ee5d583c719c10cce348868906652fd603280e517e934ce0b88d3a998b00ec01e8d331a1e0b1469c4bf5814601ec57d871e976b04340a94ba981260a7232bc6570d9a1b3c3394ba38222077257bc2e905552bce8b891e303392bae282848895cb20ac3cec8250f391c8e03280ed03c207ec0a991510ea106e636880990d9606e4865811103ba027c8b891fb1a5a05d46a546f98f5a1c8a162c09701fa0b1437c4ac987ca35b255dc22705e20aaa51ccd610db6358a47fc47511230334870807a8fb720943ed4819903620623b5c72d01991d9e6b891711aad0f166aa83a7a2e235ba19ac7d90fd620c2094c32b069103ae075833502520e9c8b883c51aae1d9c6c481e100ce37443b586d10d9606f40dc8033022207744488dc111fe28e46f98abb096212fc24f8dec95770b5404991b4947336246ab86890d9a1a4c4d884d1099e37bc6f885b91bd614ac2d6851118cd26c636686cf23dd23fe6e88dc105aa024c079876b0d96037c24f8ded11fe0be46d7918f043a179c14f865b0ed2199c8d148ff9ba2370416a809301e637cc25f9168912302dc58347678ed60f146e886cb037a06e48638031022206fc6908d3d011e03a402180a30e3a1c6c41188210ef61d9c44882ab05a60bd41818df30cda37ba448cd21011e37446e082d5053e087410d8daf1b3a09d46ee477f9ba21b4436586cd07fe06f40dc90c7006204440df8d211a7a023c074804301461c74411877b06020b4c16a82ab1b810f168b8876b0da21b2c34886890d9a1b3c1e2877f07f60ffc1d2839b037a431c01882cd05a20aac13a824905ea180c44888ff16ae2ed4195921691ff22441e38bb31746183c5d44891980e2fd43078bfc878b1a54344839107050e9e07581291ae226c43bf83351ada0b6436886cd0d9e0fec1d38d6b227a22441648d6905060874679829f01de44421d3c335025235c44d883a71ada0b6407582f105ea35a46be806911fe2aec4d98bb5078a28e255dc2d9078e0f2c4698a39a2b235e24d8c3a702521a54344826707220e0247fcd7d1ada1b343678d790cf223ee3368c04874f04a419a80eb11f60e9c6b448fb8ed61b4436690ed11220e441fd48919ae21b44367877f059209d46b7477f91fe2b221d3c0eb066a1dac09486d10d9a0fec1c883a507460e9a3b5c6d10d9e026c04b82cd11210e9e19a8d6d025235c416c80eb0ed60e9c3ad88210ef20c0407b8d788ed71dac19a8d6d025235c416c80eb0da21b3c1e3835f15ee26c46748d4902c600c41558d6b0592463c12492048ed70cd46b681291ae20b6407586d10d9e2b2447d8b69180e0d7c6a4816300620aac6b582c9231e09243078bf4874f01a48748259231235aa094c33501d604a46b691eb1ad20b5c03487c90632025c0049201052a1bfc3bf83d701c20d6c2658d771af2025407b9167060235ac3be82ab1026085c3af8258866b03ac34a8689066a48043b58a3922e20e9c8eb838506260c841358af30cba447c5754a3981d60cd44f9c3df1add1dae1898af6866b0c4c3b58d71066a1a5434886890d9e2bdc1e38abb06420e44579838104e609ac2ef8aeb0c1a2b9247fcaf7078e2aea3b5c76b0d2209fc36785df06260e941908af315ca186457a476ba2e20cd434a868907060c4c57b8abb078e377219ac31315910cce3018607099e1982075c6950d1203ac60483350ed648041999171074e475c1c2832104d630145fe865d223d0cce3b5833501d635bc1f28d6524020e8c14291e7066627ca3b5c33501d61a5434886cf0ed635bc13f8d670bbe2fd411a908d16251dae3b588fb11fe1b2c5ef8c090da21b3436783fd061e0c7c0dc90c701c2083c5f585831bca1324255476b8d221b3c13f85df17ea0e941908c070c32301219ac0eb066a1dac51c82ad160e36f48b88d531ba223e436886cd07220ffc5b48d9b06be09d46d54a3991f20ab458386d10d9a0e441d2839b07fe2da46038b130652431c8bd8233242523f685b834691f31b4436683fa8ed735bc6b680eb066a35c447f8c09055a)))) (q (q (ReplayFast.packedGroup 6 0x208c37b872510421c6c68b803f25e636d468c840b03454bce03292f29a2f1c9c41186f70e4a208438d809100ca368468b840b0076068e0d180a2a60b0b9c04881e900ca033439488130f721b2c6e38da9260637148b684cd25ee3542981c5f1256a372297ecdfb2536382c97e93018966383a97ecdcd01362aec6dd83c1246e07a404880650d96033439287291042204c38787b9232a38148b684cd1ac64bde2d2810d06be1424182519588164654964c4751c1d465604d80650d96112c03e8509007600fc2d28d2b1b4e037c8ca52198e52204c3af872510421c3c6e6809b157636ec1e0923700ca48641748219243e0aac12c816d004e00c41ad835f02c6358a94dc1e901221b2c26885a10b4e4b246cd82f9240e19846e292fd0cce4a6c3da847710421f342728dc8a5931b2c26885a525924be497b851b25f94bfe1af9108a5fb4bec6ff84b31c014bee25d84b51c0d4be616c82e31b554bde96484d103d2024403280cd0e52204c3dc875f25364bdc6e2918b05ea486a97bc6cb09a2169428481e9012245b49788da925763542978c6cd0d9e0bd48f7518b80ca36cc6e2809b05ea462a94dc6cb09a2169428480652532102c228844b0bce11d494d8664a5931b2c26885a50d221a2417786650a36181a95dc10d230f0d7c1824dfb8d9637ec2ad92bb211e380c96492f1258637c497181df230d4b8e70892e305c2130c048806525eb0874979c5f121e94b0e978809103d20ea496152f181e23832977c6cd0d9e19b433c8c0d25d7191c60252c38d96423c9758e111c06130c1708065019a1c94410872910261ee439388230ed21f3470692c325db17a495b52c385c2005415092c30c861382966c16d02d14b266fd855b1c221b2c95d908f1c06130c04e80911b962aec6dc82e50be24b249668df103d24bb2964c55b1b9603bc96482e91bb14bb697586cb211e464c70152eb8d96423c70184751c194ba66dc8e110d221a2470192e78c164b962f88bfca23f0ba488f52e39b72496440052cd8122019404d8abb05e643cc6dc82ab07ae0ab4172821706b609643b1875b0fca20843968779019a0c040ef8dd907ca36420d1c1a3002d194e966866d0ca64b8623a92db0c82138296dc47500ca4b6a96fcdef25bb0f7c6f152db889e160426f52d987ca363a96bcdeb25ab0f7c6ef52cba59636ba969c35b07ad4b4620792cf81fa12ba966c4750b06137a965c3df1b5937ce0118df2a4c3019470292611bf94b0e365908f0d9a1b3c33992c2a59303bc07280f11b92375c88f8d26a58f00ec05352c58be2464a961cc090d221a2460686410c02300a960ce070d9a16e46c685ad17e148b6032809b15760aac6da8027006a085c11082e51b42033401f872521ea20842f3922d23394afe03290e89bf71b2c2ad92bb013a423c265849f1c0610142078dfb008211c4706809100ca03c425a92bf05a60bec6f881e924ed4afe25a80f10cc2199433385e709c241bc95b52bd81de12ec92952bb8ab6157c7045087860e421c87452b58966019420592b4a57319942f384b301e2024403282df019a1c9c394882310261d1c3b487b90ebe495495b8e03240e45cc6dc52b780ca4ad623a844ca56743a43ad9143256320842f38779254b4a9432e4da580ca2aec1558db904420b8c93a8da4a55f03bc0728d1ca55b03bc26085ed24a54aae36686cf0cf91bfe85183df0dfd4aa6225807b254f14240b68164a54b199c18352a386ee181a950c09b05ea0aac01a86cb0996127a94fc665253b179c87a529b85ea372294cc0651b8e381c04d8abb05ea03c415584751b6a08841718da124eb033401f9274a52f481c70052959c2214446b152938d261a24222852b0d9637046a88dcb1b9a144436d8c62a523358c6f9810d251f0ea40d8528d87be36fa945cd9b1b7d4a2624891cea50f423c6f692858c4e1252902c6db240943766c98df321ba0ea415681b100220a72941c72f01994a066b085631ab949fe708856321ad49f693e82df05c237ac9038df2a4fb366c6e08dc5240e47e2931d1f924c5435e36590d6a4f71b2c6f58df1211e158c6f65279a39e158c6e552639b820b846f94de9893e498c2078de8947344f4365927917ca06c40868a38a4f345a41d48d511b961b6c2888592a4ef033493ac72510421c3c03e52739b06070469b527188ea05c403d526f82e20552936c06502e60552932c06524c949ae2888d5ca4d303ac8fb8d7ca4cf189c24b51f985be47e2932c0cd24c71c94410870f00ca4986020847100f9497e36587d10fa6204c3d687b90e5e1134066840508160b7c24f8dc6a1c316b4870525d9042496e3e684e0a4b30f7c6f2525795f61f42926c6272499495616f83a9002600540d8848f05412f5e28886db17ad494e23b919380ca464a928c6db021a158c0d6857b0b21493e8478e08a49b157c5ef524b8a220c12391c1730e4549260b98bb4a34b469470284bb1c15491e39280cca48b484c16c8dc0a48711fc2725241a27a35ac91fc21d21e9457636584bd09824572871d0e3060d48f623a84e4a4770ea45ec5239862e0a9a91bd23705ca0b9c6d752379b760b8c6f95165a2ca3822916c70f245948d63018466a4671b2c36d83a90ab62f92918c62717bd43d687a825aa45f358c36586910d120a845fe87690c16208c84787271aba12fc066522d88c6) (q (ReplayFast.packedGroup 6 0x1c9441087cd08ea0194365840b256a112c2f885091b56167c336923e83530bf46fd84c9265606a417e8dfb09a237cc0d184cd0d9a1b3c3138c09261a2ff4322867318094c3634886890c0106a69868dfb0992037c17e81a50352157c6f683d707ca0d6c1bb8d8d0e463572986c2fd1bf6068c264930d26524cae6f683df1bc14ca66fd84d10d121334348860b05fa37cc3138bfd0be24b2a986c2fd1bf613446f981a305c2132425880df012201940d380cd0e52204c3dc875f259608742f892b504c24b4c6f641a39bf6134417e81a3261a366c4008dc0a61b37ec26886cd0d9e068c33c847505fa37cc26484cd0962037c06c819f0d221a243058d15054e0ab48a081a7251a4c0e2f892ef1b554a368d48bfea283466c0488065261a45046ea519b85b60b946d54d1580ca01d46de8da90be2466a0d1c2fd0346366c94641a385fa37ec2688df30992133425880df01b2024403286910d12182c994932b265a068c88f8dc11b520f94172930322721c120d1c2fd1a42068c1f281df1a294cb6367809f09554cae6e3919d054e46a418d8bfea6530bf46fd84b10122069c0d293290f9e068c88f928da51a37020d1c2fd1bf613446f984c90962346c0d18d18a6530bf46fd84d11be613242588dc71b6a068e17281a28f9f00ec20580a50e3e1c7440988230f721f3c6e1532786be189c5b44df5899a380217ecdfb05fa03b407886cb1bea16842da8d8ea64b01c417580e09beb37ec2648df49b3f381c70786271b3d4bf6693911f1b914b9e348868925f937d617e80f10abe381a6cfc4450d221a249738db685fb0bf46cf8df4a5f71b3436784b92622435a6fac09d0d9637ec264849f081e423c6fa840523aa0104032847b00fa1c4441187b30845367e97d8dfb05fa13246cf86cd0d9e130c25a8e0f1bf20be496791ee9bf3027436584c9093e103c202803300520b7c04880651b6e37e410e804108e201f438788210de61d6c00b90e9021604341ad8d431abe058c0c08de2a5f71b2c6fd82fd099216842d385a50a12027424f840f080a423c6cf82df03d2024403280cd0e4a1ca441088130f9a1ee497d8df523aa11ec26f52cf813a1b2c24f840f00521b3c17592cf01c14c8e95d851d1ab54bee0328dc3089611c46fc42fd9bf61b2c17e84b10b4a4bec991851b1bfd481e17c9206a64737ec17e92fb09661b2c25893218b4a4c7e28d8e00a6131a4434482ef0cca4c2c30342fd9bf61b2c17e855f261237fa8f5c6cb0b42169c17c86610cca490c8f5531d8d964c5c2d2851b1c09490e17592970cc2199c921531ba33e357a98cc06525394aee0f4809125754a7e032929ea62f13342688e04a5db11d470342fd9b3e0b7c17e855f25da381a98ac66d09c14bb623a809103d20194066872910261ee439288210e1e4bb4989c0652593001c03e523f8b4e139291ed19d247d0bf66fd86cd0d9e48f417e92c91c161344988c2f923dd4b266cf82df012207a403280cd0e52204c3dc872710461da43a38dfb0d96495498880df05f2169428492c908950bf691e8d9f05be02440f48065019a1ca4409875f05fa36d4966c5ed22e50bf66cf82df012207a403280cd0e52204c3dc872710461da43a3872510421f343bc8293078237ec36592551b8646bc91085a505fa142422885e70cb6199c1838dd6a47b367c16f809103d20194066872510421f346fd86cb259a0bac9888e0b09a219842d086671c0e169c91e53119b3e0b7c04881e900ca033439488130f721c9c41187690e8e1c9441087cd1bf649546e19220a59b11146fd86910d124b3470584d125fb0bbc8f952cd9b3e0b7c04881e900ca033439488130f721c9c41187690e8e1c9441087cd1bf649546e1922105de383a910c0650d9646bc2d2850908a2179c3328e0ea35f13447074dc380ca1b2c23a844b2442137a6cfc1e91bf60244966848b1b3e370c95091af21ae12e48ea51af898612d47074dc38916473c6d8c4b51b91367e36584c90b4a142404e849f081e10140148035211e0f040328dc315764a84155923705d2033439287291042204c38787b924c236c46cf8db29b630194225845108e217c46d84dc38d9613242d085a7013a127c20784050916473c6e191af08e21ed441087cd09be3722966cdfb25364b3498591a4a59b4bf417381e91bf6024403286cb019a1ca440987b9259a366c6e392f7261237128d7c0650d96169428491af08954bde6cd8dc90bd24ad2966d2fd05ce02440f48dfb0d964c14966930f0abe37fc8b684cd25ee3572987c6cb261236ca6cfc09b0e52204c3af872510421de438782e700ca374c98782ad055200c410b822104b2367c1ad835f243e356c0b68162a61f0b9c18052cd81360b9c04881e900ca033439488130ebe1ee439288210e1e11149868db5233a096c12f8217002a00141ad835f0556114403c8d5d01b61424966530d81220194066872910261ee4365840b1a2e4c3406f85a50a12112c23a8db6a61b026c39388230dee1c94410870f0122019415582170442365401f801700fa042c2388d350a0a36c268bc40b01360194066872910261ee436585f108a214242d280df0556085c87a41a38136024403280cd1bf60ba46bf911f054e0aac15682170346345c985c6cb26131334983c51b0b49345e39288210e3602449638d228347024403280cd0e4e) (ReplayFast.packedGroup 6 0x4b9c91b860b089237c46d78df303d617c40668c9d192e1c9439486431042204c3e687b909ca161c6624449888a0604973923708ea12d40d18091033e019436586950d1207a406687270e521cac4118813100a1d1c3dc87e3198a142464181030892027424f8029006603841748a3902d605940c3838088931ca440987b90e4e208c3e18689088a1a4430584b50346024422492b7253212448ce5299896a068c34484450d22182c224872710461f0c04884911c151126365840b0892382470592738db63272641c065096a11d422292e70e52204c3dc8cc50e4e208c3e187470e4a20843e6870f03d21a24348860b03461b2c91d8c83013a127c20284e110064ada641c6cd0b7211d425a84450346024464192b7233a17c424b8db91b0219048eb523b8d9a16e40d186cb1c22364c90c85ad2475320e0d1809100ca1b2c00380130816112403d81ad1b1a07dc6414cc5888a112c227840508164ca48ce8e0a830311d425a84450346024403286cb0d221a240c08df11b5e07ac6628df3246e182c2f880cd193a325c39287290c86208440987cd0f7213942c3844e998b12d40d18091099637b420587bf0bda4ad23dfc7b70df3208c3e18490830311d425a82ff012201940f486f9246e033439287270e52208441188130e1e1d1c3dc92730a124a640c087bf02da05f403d8007007a4adc6a385f11a690bf62d384de830303740d1819f00ca1b4434a868905fa05ac0b2838102da060403d81d7007e331294cc09103d20194066872b100a1f8c39388230e8e037c06c81a3033e28e494a8da50556144410b92f31a9d49ce39488130f721c9c41187470e4a20843e6870f03d2035423a84b503460244032844b089e001c009807b036206b40b683a9037e137c90c85a703ee17c410a8d808df307a406f80dd01b212d4048806524e61be42849299019a0b7c1718db91b5214441558d4f258f00c40c48164a5331be42849273099612d439387291046204c3a387b903524adc8f98d1983121efe06e86950d1205a41f883808df3132c0f480df01b211d425a809100ca4c0c06682df05c64a646d4840b223e0a9c2258d19055a1efc37c92c6a607019439387291046204c3a387b90352112a939c4cb03d212d404880650d9e49cc06682df05c636a496cd11f095549ce2658475096a068c03287270e52208c40987470f7206a422592b70a1237ec8f9c5ed1b7214446a74dfb81ba1a5434482fd02d605940c6838085fb07a406f80d9012200c4083810f055606c40d683a924e506a60f481a30122004c20581b107524a620d1c2fd034603b407780f11bde4b646eb41a3a3e606a43658dfb03464c828f9c1a903460bf498192d5266620048f9533385fa068c6fd86cb0b4a06a498192d51be612e46cd850901220bac8f983d707ca0d6c1bb932f23bb146c6e28d5b05c2477296ac6cd0d9e0be490386611bd64b5433e53039bf6068c98191f300124cc636585a50d2a1a2417683d707be14741c25311819a45340aa53039bf6068c98491f325df1b3436791ef85f647ba8f9c1a91bf61b2c0d185a505fa4892397c097095506a60d182fd03521cbc8f992cb100237ba965c6cd0d9e4c428f9c72f03520bf48f980091bdd47d622291f4a3e71cbc22281a305fa1a443448def05f647ca964c40508164ca4703506d819a1c94394882110261c3c3dc92c908951cbe0d486cb1bf6068c2d085a70b4a142417e809100ca12d423a906d1b3646a46f988011b823744170866d09ca1f443e988130f5a1ee4397844f019a069c97751a985f24b2a836c475096a06a43658dfb034616842d385a50a120bf4048806525be37cc8cd91a9034e41b406651a98d121114348860b260646a296fc475096a019496582d305f60bd46e08daf043a4b7c225840508164ca46f652df8f6a1ef441087e50f9a1d8c272825b0cce179c32d41a985fa06a496f532f833e077c8e48d89265b0ddc1eb50719b3637220d4c1a905d61b2c6fd81a30b424b3c6cd85a70b4a142417e809100ca12d423a92cb1be641c46f68dc707ca0f5c1708d8d06b60ddc0ef91dd1ab941c603281a31bf61b2c2d285090b42169c23a84b520e14b2e25a86610cca199c837c5e720dd06a622281a305fa37ec048806525ce37cc26181a92596439c3dc88130e5203340ef932b25b23622995c3e51bdd439e26184450d961694284806521ce10142059329233a4bb422753298d964b5e04e849ea5970b946db50e789861b2c2d2850900ca11442f88db683530bf422281a325ce37cc26186cb1bf616842d3809100ca11d4873906d035217c49658daf05c20f9406681df1b0106a603281a31bf61b2c2d285090b42169c17e844525ce37cc23a906d09861a24348860b012206a48d452cb888a1b2c8ce85f1013a127c6d4803515ed46a626191a920df113c83784e4a0db130c83650e788ea0bf422281a325ce37cc26186cb1bf616842d385a50a120194838c40b20e106a60d380cd05ca4b2a0d1c2fd1bf6133426881a31bd6002417e8dfb099a4b5c0d1c2fd1bf613440d18def00120bf496f81a385fa37ec26884c90352068c400855f1bd9068e6fd84d10d9a1b3c0d4867905fa37cc0d182e108ea132426684b10122067c03286910d12182c8738627261a03340d38c05a51a30243228c04a1cf01946ea919d21cd4c3639488130f72))) (q (ReplayFast.packedGroup 6 0x361a873c2370302008c1ef8dad03020bb41eb835b0122019417285f115bd08de0c083df046e378a56fd14b019908de0c084cf07be08dc6ef495583d6077c6c8423783020f7c11b8dac8f7f0b7487442378302132c1ef85ed1bc2102c95a81a301221efa0c0c181046e37ba4a8cdf31b5e1b2c3488689088a17c4305895112aa325c5ee8c9d01c2190c1748c991b820c3414c8ade8eab033439488130f72478211bc18103461b2c11b84b10eaa1694984931f0986383a3aac4b10d96112486c8e11098612fc92792d8889312c436592e7211e383425e8e06846f07a40c0809100ca08dc2249309246e033439488130f72383c873930f046e060422481e9012201949849237019a1ca440987b91c1e439c36585a50a1215fc95d931a8893068c36586910d12036406f84cd09a213248d78df51b6e381c30585f1192e32743138643260a48e464c4237830236dc0f4809100ca060411b8449246e033439588050fc61c9c41187c30e4a208438781a30d961d54222908f244a48b41d48bdf240a2f92916c6cb211e11140f480911c1a48d48e782e9245948d6039809103d211240d186910d12164c284925508d648d292ac1a30122348a912c1e901220194066872710461f0c3b487470346486466290d68eab06040d186cb0d221a2430592d91c1e17c44a88c9717ba32741d486db0c86372c9428c9888934b9c177866100e60c746db8dc905c6087494f423783d206040d1809100ca1b2c06c80df089248dc066872510421c6c38787551c1a383c36d8be50752372497e8d7f05560a9c01d8da3003e00c410b82ad243e08dc051816d0686049c0df81471a85331692a8490889307a40c0809100ca132c2678e071b6e380420582e3019a1ca440987b90bda47820c0c181198a11246d7818103461b2c94e85a50b424c2428485a71be6489436586910d12111423a8a390be2182c3da8c9d192e2084953c6430f9a139294ec1a30122133426884c91bd637cc6f685f108161efc95a529990461f0a224c1810892331625884b5097212cc98490d68893060436584490b4a4c2491b851b1989370e04d82e901c1331636585a50a124c2404881e900ca033439488130f7228e49918db29473019423a8cc4889307a40c0809100ca133426884c9246e033439287291042204c3e687b9089236cc6da840b1b85112604881e900ca033439388230f861c94410871b0992133406f80d90346112423a93171bfe12542488627000e28e2224c09103d20194066872710461f0c39288210e1e1a242688691099a182c26480dd034611246ff8d23a6261242224c09103d20194066872910261ee439388230e8e1c94410870f03461b2c22483a903622f740838013000604342f8844b00f64a9c6b14449812207a403280cd258a48620c0c1a3012201943658181089236946918df11b5e37ac0f58073211e37b494e9237019a1c94393882110461c3c3e18491080a0054989846b25314a7617786610cca0c742f38dc108fe0b7468c4da58d9612dc25991649a4707a422481810346024403286cb1a4648dc066872b100a1f8c96c80731b4a36e46dd86db17ca25942c883a90b5a36a46c082e92513040c0704da58d96423c04881e900ca033439388230f86068c944929d1b4a0ea45f292c703d202440d1872710461d1c1d481b1020e01cc91d929103124cce29081649b4b1c9c41187c3034602446d2529d88d601cc04881e900ca101400a9299a53a118a944c6cb211e1c9c41187c30346024494c928907522f9499992c7a4ce4b1a999d23b07e2379a944c6cb211e1c9c41187c303d2068c048921925120ba4248922ca5b31b2c34886891c06381430586db193a2f9465189630c820ea46538dc5250b0ba418e4d2383d2068c04880650d964b9c17786610cca01cc33385e7063a348c6dc8da908fe0b7c1d480cd17ca2efc392845910422f3c3e6858709c9348e0f4809105c611fc68cc065019a1c94410870f00fa001487a431d81360a9c18e80e09907040c10a44498302068c04880650d96036406f84b1190637c46f581eb211e133c6f692371be6033439287271042208c38d87c30922001c22492851b81112688f82a708923482641c4b10302068c04880650d9607a46419237019a1c9c41187c31a46423c9908d191b4a0ea49338be5258f1b6c7044da58d9e124496c91ce9a33060403281a3190612c404881e9246e03349908d230e4e208c3a3872b100a1f8c365908f1a323694235872910261d7c06e8405002600540d883a9258e142423285e704b54b1e0f484b101be037406c92bb0b2635846e582ab0a424b1c6fd53218e4e208c3b4874703d2024486b921924aa4c8268cc1e9096202446dc8db51b761b6c2c985910a1216b49288d811a32353a6d2c6cb211e1c9c41187c303461b3436792992642369436d8ca3185a115c64e86410ce6329a6d2c1e90962037c06c81a301223692990c72710461f0c25881a30122124486b4da59b4a38249338dca8b271b6c2c952998e4a208438793129a47037c06c81a30d961a443448e031c0a182c36d8be5194632741d486411b8a48e46534c8383d212c406f80d90122132c2678dff1b660b8c06687250e4e2084411871b0e8e1da43e18491000e495451ccdc5223e0a9c6918449855a029a0c0c1a30122019436586910d12111425a84750302) (q (ReplayFast.packedGroup 6 0x2443658c8b046e07a40f3932f07ca040c6c08d5701c216942948097013a23b46f58d211bda06843e74237991606041758d9b01221b2c22483c107ca0f5c1ad837712aa2ed496a8023046e169428491dc846f02440328dcb046e0b848a94bb592aa11240c082eb07ae0ddc1ad83df07ca0f046458d9b03461b2c366857f176a16e46f992070cc2362c37f85ad1291255622481811916068c04880650d9611d491289551bd2008c97182e10b4a168406685a70e4a14d44108c27254e30b26f4c3df21c237924aac449244a11140c082eb07ae0ddc1ad83df07ca0f046458d9b03461b2c34486cd0d2615fc5da85b90a5637cc92886610dfe0c6c4ac829911151126645818105d60244032844924fa033439288210ef21f344aa8de923d637c49858deaa3d7366c0d186cb2352169498e92cf23ae0ea45ef8627261637fa8ebc51b1b8946a63658e031b96384484783a9246238226f4d20723d6380a4aac09100ca322c0c082eb089249f4066872710461f0c39288210f9a366c0d186cb1bd225549274de9991606041758d9b00e2068c3659207248637ac6e285ad0752362c47692888893322c0c08d9b034602440328475089237a493180cd0e4e208c3e1914f1b8237cc92c92cf1bd9453e39488130f721c9c41187c30e8e06046cd81a301220194365914b0b4a1424967844b2432004c947514b834602447088dcb258649647044de988ea11140c082eb1b3643846f48df0a1c311d403286cb0b4a168428485a7235137a60d180750d96372c95c83a922963822224cc8b0302366c0d1809100ca1b2c2249263019a1c9c41187c312aa37046f992591bda02746f44955991606041758d9b00e2068c0cf86cb12aa040c07088ed12ca1b6c8b449558e5620143f1857f0302366c0d186cb24761b6c5f28591075216b46c1444988ea322c0c082eb1b3601c40d1809100ca1b3c330866712aa11246c4810301c2361e04b809d095511262bf844921c125560c082eb191619942f386610cce366c03881a30122019436589550206038404e88ed12ca06a41e480cc92ab15fc23a84450346024403280750d961b342dc8d8712aa360c06683a90352452e4768bbf093e109c2444d878d9616b48eb894924bd322e0c082eb1b36322c1e083e507ae0f7c997835b06ee452c6ef8bb5004508de03282371b212ed604880651b7e0b84066872910261ce46aa8bb502e6361a6efc4cf1bbd452e645818105d60f5c1bb835b07820f9499783df1b36068c04880650d9611d491680232296453c264922505c2033439287270e52208441188130e9e1f0c3dc873924aa14242cf85a724b236346ae8173040149662059266a4ab112c009840b02b23572912c18107be4a2a8a7d2e31b95452e23a84450346024403286890d2615fc8a5852b05c2033439488130f72453c3659224a45b322c1ef84d11bca1a4c645818105d60f5c1bb8689088a134429583e50d9a16e41e0932f1b36068c04880650d96452c91680cd24a20a6c6518c850b0e317a928c6cb17ca2f642c38bcea45b132c645818105d60f5c1bb83c107ca4cbc032872910261ce49168d8d1aba05cc086851102a948b639388230f86068c0489254a2971a4c34484450a561b342dc86cb1b0635442d6851118b1322e8a58c8b03d236042668dea9917452c0c08d9b1916498c0d1809100ca1b2c066872710461f0c916924f9b8237ac9438df2a45b06046cd8c8b24c6024403280cd0e5620143f1872710461d1c8a580d503461b2c36686cf2642472c91683a917be2f94321867317c148b66e584cd1b89472e6cd807101221b2c36d859317ca164428483a90b4e16b48e792511b0635440c48165042a041c8e5514b8302452c0f4922ca29706046cd8c8b24c6068c0488065019a452c39388230f86493c6f884c91bda49562058490a49f06046cd8c8b24c6024403280cd0e4e208c3a3872510421c3c8a58475034648d41d492398362000c03e52359b36372c26492198e52204c3dc8d9b24324bdc6e3514b991606048a5922d84f23772912cc5f089e191c631514b81220194066847503461b2c8a583a917ca49945df86db086637f28a5c72b100a1f8c0d192190db616a62d48590991706046cd81a30122019426884cb099e36046458deb1b8a37fc16f90e7819a1c9c41187470ed21f0c6624d8183d207ac6f84c8b812201946c080cd1916439c16f8ddca1cf06046cd8c8b1b7d112636681f30b5a16e42244d81991611d426584d103020bac6cd8725035220842f387cd0cba199c2728de5099611d46df8ddd03461b2c98183a90b0e2f92645c279030125566c482df1b0511263658bd91916321414d83c91b8108de9248d6083531ca440987b90e4e208c3a392b5256e06a46f641818d2a1a240c082ed07ae0f7c1c28237096225546c092e722da11226c0c02321b2130c8cf4955896212d49988da4846f439c11b818105da0f940d186cb0d9a4cc42dc89551b0236e42d68c8b190a252437f8661190e190c011495587ca255417683c1229637cc902c3210cc108de11b90e7a5ba060211bc18107ca439c11b81df12aa4c2c6c54237a1ce060411b802307be36b41ef914b2616377a8a5d1e105da0f5c1ad83e50d9a16e48a59258a3c30f7c1f28d86a297024403282e503461b2c2d68c8b190a191c56f50e783020f7c1f290e703be) (ReplayFast.packedGroup 6 0x20843e6870f0346060436686cf0cf2317c0c18475046e0ea468a42378d9637343368ca709ca1b6c2d385a11b9501fe0c086cd0d9e06a433c8183088a068c04880650d221a2491b860b00fe03340f48df31a3e374203fc4450d121a4430592370d9a1b3c33c84750d961c94394882110261c3c3dc875f147214242d282371a3e4a54037807e9a3f19b43cd407f8a1201946dd929500fa01fc002816d04b20d6c0b44237888a1a24348860b0d9637446d58ddb1bb21b6c2f88c9c8353060c0c086cd0d9e47bc0c0818325961b2c0d481e91b0216942d085090b4e4b7a0d4c18308ea060404880650352484c06687250e4e1ca4410882310261c3c3a387b90ebe34541d48daf1a3243a403e807f0bce0d6c003816d0cca112c06d850902a205a46ab41a9830208dc0d492f905ae36ba0d4c237030611d40488065019a125c95082f5243606a224bc09100ca033439288210ef236a468f8d18846f06046e88dbd25420bd486d41838302068c36586cd0d9e060c6cd8237100219e462f849703d236046f98dc1099219b46e7cded0c4e327a24bc1a30302060c6cd823710021b34367867918be498c23a809100ca033439287270e52208441188130e1e1f343a387b9092e34541d48d95a62a37ca68ac1a30122019491c4c5f8d9642dc6ed8bdf17ca1df63218be0892f1b3436786790d9637046de8dcd0cda329c64f86db0c8e372c95a84c91b8d08de0c180df09a208dc6c0932d228908de26584d10306366c06f8475088a06040d180650d961a24349823707ae0d6c1b583770a561df424b82d50f6a317c14d8bce892f11d40c0809100ca033439488130f721ce492a87b51bca125c93547b59bb214446a9477d888a372c6e38d510816446c288873f22b2112a11bc4cb01be11d40c0809100ca37a426581831b3606040d1809100ca37046de8dc705b206862058236830711d4222818103461a4434486cd0d9e060c33c860b0de606840f48df30f3619b43be8dd08f371b2c6538c9f0c8e32623bec0651b56452c2f89142834306040c180090302060c37981a10526024403280cd088a1a24348860b0d9a1b3c33c84750f361df46dc8daf1b7613241d4930d233a4a323cdc29303021bcc0d1877d1b5e322c6dd477d81220194066872710461d1c39288210e1e068c0cf8d1900fa17c40018df322d206c2379d237233602ba0d0c6cf0da2060406f80d9033e11d40c186f3054e0aac11082d1055a11140488065019a1c94394882110261c3c3e687b903421df42699141232a382a3bec475088a128c270866d24c11bce22286890d22182c36686cf0cf234546e641a19b5644646ed821925e5060e06f8475030201942688183018e07ac6c08db91bb20f5c1ad81a12566372a0d0c0df01b20aac1538217055a44920c1c4d101be0604048806503420f5c1ad81831b72376416b80cd238a453a0c1c18103060a4c3798713a3e20b746d546f38306037c0d083d706b6132c23a818101220194066872910261ee43af86f3092e4afc6da449781220194066872910261ee439388230f861c9441087cd08ea068c20592b5092e112c2f385090cba477c333829909ca169c92846f381be01946ea840b0896373c28891e71aa5060e06f81a10996036423a8181012201946fa82ab054e00c410b8221055a453c0c182d71b6a365401f807d0e1e1c4c41088130f6a1df495a83090bce1e6a0c1c0df01ba060404880651baa4464205803f00fa1c3c41087b50de6112c00b85090a22042c6a98d39030605928a7c0df01b211d46fa82a7055a0194066872910261d7c872914b81be0f5c1ad80d922f236aa6fac0651b7a36a416b80cd1a324ac439241a189a211d404881a11b7237c417185ed1a31068626580df01b211d40c0809100ca37d40d082ab0442436c6d78dd11b3a0b5c93a50db8302024403286cd0d9e4be406681a90bce37ee33e865c9beb132c06f8475030202440328de9a426033439281a91042179c3e6865d0cce13820d0c4cb01aa037c0c081a3012201946de8dc11b520b640668d190e4a1c9c98185e71042208c28485110cba1c3c3bc87471aa2199c03e83031bf600ec01e82ad1a36436c69b41818302366c17581a1096211246f492971bea37cc25f89549beb43640d191a9261638026f4c449096212ec4aad2cf1c0d112625884b5097212cc86b9207259e37fa0d0c18105d6068422481e926564cba224c1a103020bac6cd809100ca11244aa83e507ae0d6c1bb8df5252e008c6f48dc89beb02440328dc90eaa37a617080cd0e52204c39c80651b1e49246af4955889206840c082eb1b36068c6c592971bde47ac6e486cb12a9362e6fa86f91b921d546f791a919171b2c1d486db17c91d5670786f9899e3802224c1a125ba06840c082eb1b36068c048806508921d5493180cd0e4e1ca441188130f861ee46f786f9229e452c967921925da102c92c92208df302440c08d9b05d6068422486f90eab01943328dc90bce37bc96482df0ea911260d081811b3602440328449176a498c0668def0e4e208c3e181a1176a06046cd81a3012248d48a584c9235e49647034bb589a23832224c1a10302366c0d18065089237bc0d086f983461b2c37c895587522f9436d8e0e8df306848388180889302442658e071bde372420582df046f033437c87268343060417580710346))))) (q (q (q (ReplayFast.packedGroup 6 0x38048478e068b23060c0c085911b8236c48e7848b097a4a6c6e5459189624bc20c1c181030600240c187c30026060417d83d70b220b543be835b012236dc1bb92cb1abe1be45da810d03ce492a3bec7c30b220b540c182fb07ae0d6c009809100ca43a43b1875b0fca20843968779019a0c1c0f58667176a19822c8c18305f61f0c00983d706b601946e4809b157643cc1558db7055a085c16b91248307004c6f781830b22004c0c081a307521df2401c5090b491df63658be517be1b3436786790efa383a0c1c1831b36004c6e445918026327c04880650f8606040c18d9b248a033439388230ed21d1c8388def002606040d180910d960ea447681b1035e004408581bf053a0ab415882af1a86349c6d192cb00b6035405c41838026327c3e1809100ca2f8491b80cd0e4a1c9c39488211046204c38787790e8e1d7c0c185911bde068c00992370d960ea45ef91d510061bee37d8dba9007004c64f809103460ea40d88003020e1b2c4748be500ca43a48b9807906b6339c0b68163252116460098def03062f840c081a30d9a1b3c4018dbb261e16446dc48038026327c048806517c248dc3e181810346200a673c645060d200e36586cd0d9e372433c8e0f19ce179c401879a99cf026c066872510421de487a821719a30aa415683008307004c5f081810346060a662c2a9055a455a0c1c6890d22111430586cb0d9a1b3c6db86791c1e17c40c18c9898bf0194066872510421de46624be18026327c048806503022f8490980cd0e4a20843bc8c5f0df21f0c6db821d198b4c646684c9f83d237ba62fcbe10302484c009809100ca36dc6f7821d03d217b487a4be18f86004c6db8dc91bde0b8c04d82f5054e07a469147c3802606046eb45918db619d43658ca30d221a246538641046f180c64e401383021b343678013096212d425c84b321ae4bec977867d097212d425990d71b4a12c40d186cb0d2a1a2433082f5239e08dc847916d1bda36d41c48d5d092f0ea41af8b60846f12cc25a84b921ae12c432d86910d12181a03fc6cb22c5004e0c080130012060436686cf002619e403f81a30d9608dc64f84971b3634a42c8866d0c9a2f848d483a923ae16922c8c013092e366c931809100ca068c03f81810d9a1b3c33c82371a5207a4066872710461f0c3b4874718bd125e64f823703021b3436780130cf201fc0d186cb0b2233140f481e7092e3602662c013246e08dc0c086cd0d9e19e403f81a3012201946628df31b5e34a43368d1f0136179c8ab90f5055a339a662c013246e024403280cd0e4a20843bc8237198a36563368306998b004c91b809100ca033439288210e1e068c03f81810d9a1b3c33c82370b2201cc64f90d71b76331403e846b08f637f420684610a12148495d8d62998b024403280cd0e4e208c3e181a3000e124264fc23703021b3436780130cf201fc0d18c9f1b36498c69481e9198934a63658df31bd63704336908f1b9d33160488065019a1cac40287e30e4e208c3e187690e8e366c06a81810d9a1b3c009867900fe068c66284cd2352472c62f4cc58d9638146e2866d07522f8264fc23703021b3436780130cf201fc0d18591099a360436581a300fe004c0c086cd0d9e19e411b8591211e48dc06f80d9012201946628df31bda19b464f91570c4e0ab41538dc0998b068c03f801303021b3436786790b22133406f80d9198a0a9c691c2ad0122345603290e4998b024403280cd0e4e208c3e187690e8e060436686cf002619e403f81a32352193462fd0d7198a3732326c6cb0cda1b6c65345918d221a24702860b1a3d08de0c086cd0d9e004c33c807f03461b2c6e88dd31bb6317c8478dd50c9a34546ec86db046e164268ac6cb260d16460f4809100ca0b9c066872d0fca201c39588050fc61c9c41187c30e4a208438781a30db6164432a84db1a4519360c0809b157636ac17381e90346024403286cb01be13341558dd9042e1b6c87a823799461904653401380fe060400982fb07ae08dc965836b1bbd08de0c081a925de0bec1eb835b0122019426884cf1b66380c16b81eb225203348e28dc48353374c26792ee802701fc0c081a3012201940d480131b364b2c92284d10996133c6c08dff1bd6439c6e2401380fe06a43658237002607a40f38d811bd6125e8bf8d56802701fc0d482370302068c04880650d96004c6f58daf211e4bc416b8ded1b82033410e87272632208c332865b0e8e1f0c06b80d30cce455c15682b1055e34846ce8057017206fc24a8299035d004e0c086cd0d9e19f4048806500fe06a416c80cd0e4e208c3e18747046e068c365865b092e0ea40d8801300224c64248864c892f01fc0d482370cc20bd423f8496846f024403280df09a2133c6c08db31bd60b8c06687250e52208440987790ebe08dc2f392a4846f36cc0329173231506a60c080910d9a1b3c6e88dd303d2133c97892071b7a36ac97c821d263202be33e865a80ff06040d186cb0d221a2436686cf088a06a433c807f100202bc3058d1f0f3636ac2f881839a52325a03fc1810d9a1b3c0d48679030611d40d180650d9601fc6cd8c5f046e07a46c08df30b4a16843368d1f0a12169c8374237835201fc6cd92630346060436686cf0cf2317c23a809100ca033439288210f9a36540d4807f1b36498c0488065019a1c9c41187470e4a) (ReplayFast.packedGroup 6 0x3640de80310d22111406f86011b4502a606f80d90d9606f401882ab0222041c8b8801301d61a543448389015213241e48c5d83da358c6ae86fb8c4e35421e4d1f901e212c400980eb00ca0f246918093019a1ca440987390df601942f88d631a8e193e1af91808793111434486910c1603c425880df01b201940c08e0b1b6a2f946ae8d41043a024c32740a9a2e21a543448389088a1a4430580df01b21b2c0de8031055647e40888107221e06fc23a80f10962004c07580650d2623a42958d2907924a4c04980cd0e4a208438d87cd09c2137c2d385ad24a20a640548c5d0c8236966c990c71a5531763658c9d0b0e3172694c01311d2111434486910c1647e40328e111b9636e46b08d45012617c410e864f86be05c43278bae879347e423a80f1002603ac03283c91a46024c06687250e52208440987cd0f72137c97085811ac6461c6dd4d239b9a17c46d443c9888a1a24348860b23f203c40328ce701260f22673cdcd1b52354436d835f175d16a607884b1002603ac0328d7d05ce339c6cd913d23ee13244748d7b019a1b6c39287290e56208440988050f9a1ee43f192e10b51339e0098d7d05ce11d422280f1096203ac36586910d12182c6b485f119ce47dc2648d7b18c649ca673c01300ca447c8d58d1298c7004c6be8d690be2111434486910c160b9c07884b100ca23a46bd86db134a0f2606687250e52208440987cd0f724b6a18ec0130da21b2c1778d27063a35c46f78099221e06f401281111b4a004c3b38d710d9602640de81111a7a05c490580650962132c26884cf1bda37c46f5840b19cd0c7618e8bcf18c60bbc1e4866098c70bbc18e866125ce01cc8514bcf8d9e361a1e4c32326490c7618e8d2700261b2c344869301b212c426584d1099e23a46ef8d231af22ed47039171037a02546af852b020e14446318bcf079234a26efc01309a223a426784b101b2349c1778065193e024c16f80cd0e4a20843878dde9a47004c26888e9099e132c25880d9063a349c17786cb0d121a4c6918be51aee382404982df22e206f46ae852b020e14446318bcf1a530f1c1824d239a46366c00984d111d212c406e80d91a4e0bbc03286cb1a5245c40de8031020e04446d185e7256a06043dd82df100a372c6a88d370e7637d6288926e9b471a54344827104f20e0a694cd231b36004c26888e90962349c1778d6b05be1c12691c01309a223a426584b101b2349c17786cb1a5236d45f28d771c120b8c0498d229a53004c26888e90962036417786cb1a5245c40de80310556368c16f8de985c636a26d1c40b012a11d469380650302033439488130f7247cc2254d298026134447484b11a4e35a417185ed03010c7669382ef00261b44365831d1ae237bc04c910f037a00940888da500261d9c6b886cb013206f40888d3d02e2482c07580650962132c26884cf1bda37c46948dea863b349c17780130da21b2c6d1831d1af236c604c910f037a00940888da59b62038218ecd271b46004c36886cb1bd20c749038d750132443c0de9325022236c218ecd271b4637a41778661063a0b7c049801300ca4c244748da5019a1c9441087cd0cce349c23f84e09bd30bbc6938da30cc2199c18e82df0126004c0328445096a11d497390e111d2363e066925d0e49349e00980ed01ca03c46c78d27218e35e26d1c01309a223a426784cb0962036418e82df01260bbc03286cb019a1c94394882110261c3c39c8ddf1b4635e45da9171037a357c08381111bc714449378d429bbf004c03286cb1aea45c40de8d5b022234fc6e9c03d1b9f05c403c4da38026019436587051aee38248b881bd1aba041c088851124de3502691d171037a3574083844986be492a18ec2ef00261b443658d23063a366c6e48d6b0892026488781bd0222368c9928db181fa040c0ee4da3802635ac8b88d510d9602640de81111a6e05c401e80eb00ca132c26884cf17ca372c64f8d29891e339e23a851100f6112c64bd1170e1d255600986cb1ae2370404c8954863b348c1778013192e4b9c332866100e611142f3831d239e37246d4809509660b8c23f930b11d2346264bcd2305de004c06c84cb09a2133c64b8c9f17ca23a41718ce69a47039407892fc99cf025425882ef00260194066872910261ee43828d79176a17b48b891351abd327e00986cb1aea25546e24c9780261b2c6b489551b512f9600986cb1aee371c4aad183037923a60f681f11ac245c46bd4705812a11d40328181019a179c392865d1042199c92d418180ca025438292b48027004c07780f11bae060400980ed23c11f0e6d78df30d961a44344860b1bd617c464b46f9861e03820d1cdbb0bda38120c1c5ed1b7506060d1801301de039407881810d961a443448dd71bde383c97e83a919162f7c5f28e0d0c4e191c7038bdd211e13244aa860a8303004c07880e501de038c0d186cb1bae37bc69392fd05de0ea404b88e901c2060413c8de28303133c37c86cb0d221a246db85ed0c0e2f72009c1810026060c004459180ca421a0c1c1810306004c25892ee80271f0c2c881830962004c0c081a30d961a543448def25960ea46db8c9f1c02423c70384bd2636467c1af838916c1327e0c0818309624b2c00984bb0982381c6fc8e0c8b2316443e14be18d96459255dc39707011f0e0c180130d96383c26184bf0efb)) (q (ReplayFast.packedGroup 6 0x1b2c0de811113620bd497c806519ce36a49018d4f1a6a36e4049817123d244aa673c157061a16a462f809922e2192436581bd022226c417a92f91a86351469f8ce69a8b4aac32d4d3f843a024c03285e7263245cc25e87631ac235143f2835f02e2456a448cd5b112234fa6a1cd371122354262fd2f900261b2c6bb8d751ad24c1c00992f11ad6087404a8d6d01de23a46bd915d18bd16a6186815725960c342d491710e62055c32486cb013206f408892f923ea0bd418a8d139b6a339e6ae8d4111230d7c0b891088e63004c36581ed03c623a48b58d4a8c9303b4077916f255d0c5620584bb012a4be43658099037a0444083917100ca033439287270e52208441188130e1e1bdc39c875f062a192405dcd4f1a6a02ec93746498d9602640de8111020e45c4032821d002e00f4696835f21d10c563658099037a04448b88d371aa20c546d445a9861a055c0098d772596055c0098d6d0da21b2c36685a90b4216d41ff45a9802635a404a82d911d24ab46bd430d82ae004c03286cb01b2037c25884d1099e349c474830d22e206f4018811105561c142d48dff1ab634fc04a803d02e244aa2d4c15701be0364365830d037a00c41558705022245c400984d111d219242f385a88e0b484c9228dbc8b5316a46e48e071bae024c95e46498d9a1b3c6fd43c99a4e019469b8d511b9200f4938431d9a4e36dc6af8d43062b05c4380430d802613444748d27099e12c406f8d6d1aee35e46ba82d90e09055e00980eb00ca1b2c18e81571ae21d9c6f98099037a482c01981111a7a05c4186809305c2189c6f6908f093e37ac25884c91a4e37bc6f8847503de2242186c15712aa0ba46e04157863a1b2c36783c902ae366c175877d0eaa027424f92d12649055e1e480130d9619240ab809d211e127c6ba80330379055e324831d246e0f2400980eb00ca1b2c34a8689062a02648b8910f037a1df41c481bf020e0444174830d0b4a14245608ce70c4e36d46ae8d4106be00f40b881570e6a2084398812a99cf45c46e38d5103da2bda560c0651ac637346dd81ed06be43fc6fc430d85d21b2c04c81bd0222041c8b8801301d601944748a3915ee473c5f08db51aba350410e86db06be05c45b7815305321cec5608805061a1d845dc864104c12bde3658099037a04440839171002603ac0328095097e189c6d48d371aa205c41af81530e76201439580cd01da03946c190c71a3528e600988e90d9602640de8111020e45c40328dcd1c2237e404990d90e7620143958d1301990c560098d750eaa01cc04d82e9054e0c540704649863a48dc1e4801300ca1b2c51c85a50a121924245809d093e00d40198405219635f46b491b7098611443de87e50ec62bdc009806522e635aa324c3c90d9628e42d285090b420c7491b801301d61a543448ce722e21df41c482e90a7214d42da8d2703721924694847525da189c6e44d2993ce28141e389ea8c9306e48b8801301d601946b18dcd1b76364c1af864899cf11148d2801300ca35f46b48d770eaa17c42058d7f08a2359c3de82190fca1d8c12d4a398d120c7434884450c1648dc1e4801300ca1b2c4748a390916027424f8033080a103c8658d731afa35ec8db847109861b6c22689a50f72204c3948d27019928e6344831d0d22111430592370792004c07586950d26469451c8e0322e21df41c4852b05d2327c0498d290c4e46747048d5d0db6339a694c6cb013206f40839171002623a46b192951b760d7c1828d1381da03946d24a39863a11148d2801311d248dc1e480eb00ca1b2c34a868901e2344c04c9171037a1df41c4810702220ba464f8d290126033439488130f721ce451c8df90a2244fa689c0f1088a46940098d7d1ad235dc2f881808efb1b443658db08eab004c93443c9802603ac36583c91a26366c6d187551b92189c3be4da381be037418e8e0322e21b2c06c81bd0062368c3488689088a1802837cd510e46360a701c0131af1344e00983c91bfa23a406f80d9063a1b2c91b8d131af245c40de8031020e044415591d31a4e377a6fec0df01b2004c07586cb235e13246bc8e07037a189c01882ab1b91344e344831d0d22111430583c900261a4c7078d791b6e38342f891710db6357c2958ce78a2231da64fc6890d2211143058dcb1a46339a1e4c0df01ba036418e80130d961a4434483c9193e23a46fe8d9b23f2344c8b881bd006204446d18e03211e1802701c5e71b3647e400988e901e212c4075806509a6115c7018093019a1c9439688210fca1c3c403906f0c4e2f8436d86690ca941be07880651ac6351c01e817108fe01ea701c6cd0d9e19cc6e68dcb0db619a423f8c549bfb004c1e48c9f11d20c7491b8dfc993f037c06c801301d64c5c98584c9193e189c6ff4dfd81e212c406f80d900ca1b2c6899171037a00c408381110556377c245908f239e36cc6ad8d3f01260d7c0b891489bbf12c400980eb00ca377c04980cd0e52204c39c8df90c4e36d46ae864f1a8137e60328d631a8e193c6dd4ddf8962037c06c806500ea2f946d48d51012a0d7c066914d237d344e07884b101be036400980eb00ca1b2c6ba8d7d211e47dc6bb8d7f223e0a9c04a8d671a260ab4066803f2362029a2d4c47501e212c406f80d900ca06045f28d5d1a82024c01e817111210f26344831d0b5245c405480dd0d96) (q (ReplayFast.packedGroup 6 0x134496540af896212ec9038dea81530254009807f0ece35c43658099037a044469e8171221e06fc0ab864924161c0438888230e3a02a40f08d89218e029469040a982ae01fc6e880130ece35c43658099037a044469e81710c921c0438788210e6a1c9416b8095020e01940668155096212f428485a51be101fe0ab80130d9602bc05480711b361c1418a830d0d96423c04e848b0026019434486cd0d9e1a4c1e490d700fe35d48e780ef22e206f40498033093e12c426480cd1c0219e45f0852b0e4a19b432686db104231f43e6858109c50f26365908f013a019434486930a6a0f2488781bd0c9200cc0838111093e12c4264852b0b52193c32980cd0126023c6a88dcb1a36431c90b465380ca1c94394882110261f3439c86531abe378c706465388ea4c52327c0651b9a358c6a38e0f012600f40b888fe8b5306fc00980eb1bb2354c3da8d391b7a376c6eb86db17ae00f40b8809308ea0a645fa8add016e34721e4c01300ca1b2c6b68d49227a35f407784c3019a1c94394872d1042204c3f287cd0f72201c1e49329080a103c6b984710896142428885a51af514d6009806522e235b489e8d7d01de130c06687250e521cb441088130fca1c3c3e687b9100e0f249948033080a103c6b9804108e24aa21e4c0131afa130c6b680ef0d9a1b3c2648d790cf235ec329864c862b132c96540a98d9602bc00980a9061b23a426485a50a3a1cc2054c15725f21b2c057908f013a122c00980a900fe35d46d980ef22e206f408888908153055c05792f901761b2c847809d0d2a1a24349830d22e206f41c48033093e02a42648d5f1b6e383c706852b06be1b6c2888b88861b4be405d848b002601946be8d6d1ad246dc26180ef24820c34994840f1ae611c468c9143001a096a186c0131afa130c24591b71ad21b2c84786890d22182c264830d1af2318c4a940bb8d96423c009806509964a849948033081e432c6b98d6d1aea35a46b5804108e203bc03e870f10421d6c96640af802603ac05783151b361d548b88c5d015e0c546cd87550d9602640de811102ae19248b891f9017601941e48dff1aba35046e3803d02e2024c88580cd096243649838e08879302bc18a8d9b0eaa1b2c04c81bd0222055c324917123f2019404a83c9019a12c48d284bd097e4c1c70843c9802603ac6cd831d00ca1c94410870f0792189c6e98d3687931c94410870f00ca374c6a34315817602bc0ab86cf246e0c548b883c903da078c6a590c709550f260ab80af017648dc18a86cb013206f4088864922e2344c057923702ae02ec18a83c90a6a12fc9804535960e02543658099037a0444083864922e2019406687250e522084409870f0e7237e429a85a92406353c6e78d348b53025403280cd0e52204c3af872510421de438d82ad002603ac181864121ea097c002821906be029c6a682c31a2114d60328d531a72193c6d543c98d9602640de8111020e45c457b8ac0862b004c6be87551ada35dc6ba8d69012a12fc18a81ed11d245b46a4431581de026c00980eb00ca033439287291042204c38787790ebe0c546a4835f15be0964320821719890c56077809b062a00c4668431580e6026c0098065062a487c03c8d67007201041108037081a35ca18ac07302da4cca05dc0af02ae004c07580bb1b361d548b8864918ba1d543658099037a04448b891f9088a469403283150792371c6ae8d41012600f40b880cd0e4a208438792ed00f50f263658099037a041c8b891f9002603ac0328095063a033439488130e720f242d285a10a1216d40dc8154879347e40328095019a1c94410874f0e1e004c0759171063a1b2c04c81bd0222443c0df8dfd07921f3c31391fb03f6369218ac7550d9602640de8111020e45c422291a5002603ac0328315012a033439488130e720c7429a8627252a49bc6a3453580ca34dc6fa8dca863b1bec6b1431580ca371c6ae8d411c12024c0b88511262102ee0578157002648dc18e9171017623a439880a91bf902ee0ab80af246e0c743658099037a044408380310d2a1a248b883890c9211148d285a9017616942d085b50a6a14e40dc8d2908ea4bb47078db7012a345c57b40bb815e48dc0ab831d013245c432486cb037a00c408381110b5211148d280651472033439488130e7202ec0578157246e0c748b88a390d9602640de81070d2a1a241c48649088a469418a89b1160e0ab468a4a398d261a24222852b0d22182c04a8e0b1aba38248ce8511126926c66ea91b51aa61ed404a8304862b0c7404c91710c921b2c0de8031020e04442d48445234a019418a8c9f1472024c91e45a981be0aac6ef431d888a1a24348860b234a004c36686cf1afa35b46bb8d690be20c7433c8d79251a19b41e58ce0863b17c404a80131ada03bc929430d8136004c03280df0556085c87a825b11d2450c23a8dfc815f055c18692cb0b520c340ab8c5f22e21cc40ab830d0b52317c04c91710c921b2c0de811113620bd408392f900ca339c2d28509015e36a46a78d351b6a024c0b881550e6a1cec41088050e1e1cac18e80cc815f0c340ab86cd0d9e02bc18686cb19ce169428481570b52317c04c91710c9206f408889b105ea041c97c80650bce350c8b98093043a1d8c98c87e50e2e1cf418e8d5d06be056218ec4b30639339e0ab830d0b52317c04c91710c92) (ReplayFast.packedGroup 6 0x44f40608183035206f61428ddc8353030497383a9035206be36784ab094e013483941a98d261a2429584b1231a1b342dc81bd250206bc0868db51bfe38240d48448837b1b2c5b092511b720d7c6b041af8962158c9408db91b222ed4086835f01ea2d8c06687270e52208c40987470e7206ac0fb815283071a54344838900261b2c67c8cf11a0241a424b40bb85de1a54344838900261b3c67d8dc11b8e36a46a8806d02020d7c05d84cf02af1cbc07040bb9aa21b2c3448693018237142958dcb0a22158c5c0407f817601fc934829b02ae060c0d78521037906be05d807f24d2055c0c1916d088a06bc6f6927b1be6189c6f88d890d961b342dc8def0b5a32120d7d16d088a49a40d7831124662f82188c3a90d9649320d7d16d088a49fc70886cd035d060e14d81010d96060c6f68deb12a2158c18a8df083071a24348860b020201bc1d481831b6a37fc70585f1251a23dc18841838d96060c18ac51d0b49060e1d481830c4e302436d92e883071a24348860b1c0a38442b18182835f16e418a8e0e82af01fc05d829b02ae06f429083f10642378434486910c1606bc6d78def1be617ac313866919b106be1d48de70c4e30120abc0bb00fe12c4057913d066645b48c681571b6a37fc0d492f51c15055e344807f0d2244f405d829b066645b4305918d0afe12c406a80af035e36bc6f581571be6102c2f880cd0c4e1ca43e18bfd102606943dc8aa5089a11ac0bf41afa31a12c406a81490d960ea41d3855f17be189c6c980f5019a1c9c41187470ed243740d743a79b3e4c6a199c4d3088a0ccc6f68e091c160ea436d92c086671b342dc83331be2157c8d443338d96158c6c583151b1237cc2d6862719090c5636583a919162f642d68d9283071b2c1d48c8b03062f7214dc0130d961a443448cf91a02341c68683a90c4e2f7c834916d0c164b9468242978c0e19720dec18500de1a543448169050a0e020dccbcf01c106a670380f51b19055e6f780f51b1103160098cf501ea342205dc01319f60a146df40af815e0b7c16e8dae815f37a46e040a9853a004410e81b11b6a158c6dc407f85de0c84199865c802701fc05780a905ee0f5c1ad8377002602ec1f291c902ae13243be40bb802602a40d4807e802701fc05d915f015201fc00988010176026417b8071221e1b3436883d706d6100c10580e109a20ddc0578d5303de3762009c0bb00fe02a417b83d706ee0d6c6cd83e50efa004c0ab84d1004502ee03f80a905ee0f5c1bb8d9b015e47248a3875507ca0c32054c07f0d9602a404e80bb22e206f4019849f01be13241eb919706b6055a05dc0bb01530314054807f03720022009c0af002603ac89c862723b106e603f917101520bec1eb919706b6055c26892ee82af1b2c04c81bd020e443c0df9171015e055c39181ef1b21055e6a581e51ac1031605480af017a031c03f801300ca35a46b680c5013643cc17982ab055a0f5c10b90ee818b004c6bb80af017a031c03f87551ad60bec1eb835b0b22031433387630cc219743f284cf0bce1ef46bc92b51ae9030626892e6815f01fc0578d270182055c0d4c3151001055e03f80af1a4e030417b83d706ee0d6c6cd809d0d960f940ab910f037a14d43be81bf020e132c83782e10045055e03f8d27074e0306057809d0d9602a406081bd0066127c06f84b109961bcc0ab40c1815e02ee054807f002635a46b682d701760022057cd2700fe02bc17b83d706ee0dac6cd86d10d9a0f14271910f23c606fc0dc88010806431c14d915f018201fc00980eb1a7236f468e81a91bae00f40b8829708ea2fd214dcd5305aa35420dcc6cb09c602640de8107221e06fc03f91e307ae0d6c00980eb00ea1b441f281b915e641bc0ee829b052e02dc4e844e380fe004c07587551ad60b5414d82971ada0f9427186610dfe0c6c44244e39af235946a486890d9a1a4c26884cf1af614ac2dc920f1ae90f1603f80af05ee0f5c1b5807100ca1b4436586cd09c6026488781bd23c6041c29a84030416038425883c5019a024c04a8be4878b01fc17b83d706d60d6c032872910261ce41e28d3302a50f1603f82f707ae0dac00983c48a6b1b2c04c81bd020e443c0df807f23c60bdc1eb837706b6366c038806507ca1df40dc906f01aa12c40499113019a34c401e910a89c701fc05783a785ee0f5c1b580131add02be03f86950d1202bc1d391710c920f268d183df07090e9e07780ed00fe004c5648d64815f01fc36586950d1202bc16983d706b60e9c04c9171221e06f48cb8385037e00c408383df05561c4c83743a780fe004c6b482d713e635b2057c0a900fe002405784b100fe02a497740af80fe02bc90081578d9602640de81070062443c0df917100fe01941eb919705560d6c0dc906f0126033439287291042204c3a7873903f6054c6a540af8152004c6b68d771ad202bc2598d78815f004c6bb809500fe019406691290e521d546b5881305f61d7c8dd83d6815301fc00986950d120bb41eb83df074e0e1203fc01300ca1b2c0ab807f1ae237443b3809922e206f432480310066041c08880a91bda423c24f8deb01be12c426584c912aa0aac9318df31be2024c0f78653019902a6009807f0ece35c43658099037a044469e817102ae192490580eb012a02a46d78d9b1b821c143138df3015e48540f78df1061b)))) (q (q (ReplayFast.packedGroup 6 0x4c18690688347004c67e8d070d9a1b3c6868679046d065e03f8d9b002633ec13e8dbe82ff01fc13d801304f233fa060cd0104fa3772054c19303ad01fe36686cf00fe02a46b88d771ada4be404a81a3018235e425980f702fe35f433c866d1ade35f46b48069002633cc34886890506359c30182190bd6338487a83cb251905fe365829c818302a46bb809500fe35c46b492f91af235c44748d6d00d235ec0de872510421de407b866f060d02a603f86cd0d9e02440548ded1b5e3744060817f1be62e440cb8def0cf203dc0d382971bb9069e6f98daf0d221a240f38d5722da182c6f58d1f0be2069c9464297802634041418d9d04320b5c03485eb21e9065e0cb817f8d960a746d780911b0237c425e8ddd1ba2004c68082831b3a086416b80690d9a1b3c6f780f721ea179c0bf82f51bf505fe6e880f71b3a3704157866f22ad0306054807f1bda03042af817e832f37c42b1817f9be6374434886890d9a1b3c33a86030cd61e6a060cdaf018213446e88d8901e6077c6d782d700d202446f784b302fe1c9441087cd0cde37bc36585a10b4a169c272851b08e637aa060cd8903be02446e880f300d20b5c6f884bd019a1c9441087df0ac637bc2d681c50af902a6048807f03d24be405480c11b6a37547058e0700d212e407b866d019a1c944108779060e3752060c07f0152068c06086cd0d9e19e497c81e901221b44348868907f6065c25f8297063a180c335869105061b3c2ef83a507220e9c6758cd50c1e33821d3c3a7078e4bac94643a79756191c8e3431d802633e489d8d0900d20a6e066866d21c50a5e36686cf0cf21a443448dd70c0619a42af879a846f004c67d8d090752189c47d41af899a182a0cbc6cb002634346ed8dbb1c1e03fc14184b301ee369c11b831d1a560ab415791ad1b9a083c14b85a0818302a403f86910d121b3436780c11b6a37547058e090db619d4301866b0bd63382060c6cd00fe1b441fd81a301521a4434486cf0182065c0d78db90cea180c14d41af832e06bc34886890d9a1b3c1c886750c0619ac2f58d3b25190a6e36585630db61e6c65186411939065e0d792f903d2024400986cb0d221a2436686cf1a1a36ec7088197050601a42b183910cea180c2ef83a706be0a6c6b143a7971e2e4c3068b8c8537004c686806d0136058c01882a9055a440a11bcda701d20ad418e41af9bb637642b186db1bb636ac36586910d1217ac11b40c18152068c34a868905360e240d780c08537068c05483a7035e0a6a1d3c013035e33ea199c2af15890c768938dba852f01a404d80df235e0a9c15690de83ef01a412d40a980fe1b4436780a901360bd415382ab004e088416881a301f6038405dc4cf0d221a2436686cf0cfa0a5a054c07f00261b4436586cf0176341c6e38183014e02a426885a103ee0b241418de081530ea46da80691baa4be40f480911c1202a441187271c0e06f607b84b7019902a60098d0701fe02443a3876901520ab48d691fd037e06f46a04315a106141a188c72b019902ee03f80bb035e068a14ec4d122d508262598af083ef013407f806d0d221a2436686cf235a0824253808b090619f4303865a837b042c0d541a98cde13820d1c07f03071b4436683fe82ff12cc06680f701ea36120abc0f90d9e46b40bf8487094d02ee97c81e90122004c67c8d0919f633f403480f709660ea410e80cd0e4e1cac41188050e8e1da43d4829d055a0ac41578ced19ee025c02b80bb23fa03ec67780b9021606fc0d540bb875207a400986cb017613442d2922906be147467840c180261b2c67c8cf11a1a41a4685835f030502ee36685b900261b2c8348d0b1a1233d42d68bd880ff01fc04d82e906260a9a053c6cf0955028688880a680ff1a44344807f014249a40f481e71b0237b46d78dc11be6355c8b686270c1637ac3e185f1034e2ff2050c0bb1ae207b447480a11a9102ee0f481e71b02355c050d16d018101fe89e801300fe02ec9348157034606e434a8689071202bc36583a9014236d46ae8e0b00d20874086835f16de2da436d86471c12098426685a50ec614243f2873d02b102861d484450d2a1a241c480af0d9606a408080a10abe2f7c18e862706be36ea050c3a90d9622fc4608b6116d212342b1831d0c4e123c0868dbb1c224c5c10e85a50a124aec0ac873b0e72201440986fd0eda1d2400b829d035600e405082ad037e02e469541a38026068c0dcc1bd1a01068e34480bb0d22182c0ab92690d2a01fc1c483a9034636d46ae8e0b233a0d7c5b341a382ae02ec93486950d1201fc1c480af227a0ea40dc81a30d121a4430581f707e236b20fbc35f1ab6358c18e92e483730ea4365855f17be2d843138dbb231a08741af8d5b1a96357c6b1831d0be203d491741a38d121a443058b6916ce189c0d141a9802633e467893271a19055e05d92690d2a1a2403f8389015e004c3658cfb1b82371c6d48d511b9a01a4086835f02ae11140d484cd0b4a14240ac873b100a1d841408d97043209620d4c6cb1b9649e40c1c6db172d055e36586910d1237143058d230abe2e3a05dc6950d1201fc1c4801305de02ec6b88d7719e601b40808157099e06e20abcd691a920d7c36586890d2603046ba852b1af614442ac8b80817701fc05d81a900e6133c98582ef0d9e060c080815683531a543448389015e) (q (ReplayFast.packedGroup 6 0x16542694809822207340da4807836a43c408f84d2853f0abc10d829e900b02dc0ec45f98be617e434e480189e2138a3fec5d10d391fde20c84170d391fd68ac844a8fe711fc03e47ef877a0d4a3f5d10503ed0fbe1fb83ef0db11fa6297808a8fcf441412c47e58d161b223f1c33706a51f7e242808a87d70fac36c47dd80de03823ecc6350db11f4e087816a8f9f0594019846086f707dc00a844c86eb0dec1ba869c8f970b5c2f5866b0ca11f0e17d90748f83146c26684608f7f0cac1d547b989c616923cac10d0f291ea623f866f00fa1ea438b47b585ae17ac335908903ed1ece28881588f5f1b4c20147ad806209523d5c12f047a00da3d4c781060d1e9e28e81688f4b1034073479b86b60c123cac57703591e3e28485e701cd0f8e1f186d88eff41ec12a477d95f601f23adc5ed0eb645da3bdc2fb0597133c07042c785961b5c163429f85aa473414f4777a3861f423bac03102320d5412a441385f6038201ec1df038200f411b412b807a04ac03c44118826104434e47718f221e123b6c3b903b11d8e3b181648ed30e441bf476782e615d23b1c6bf07010e1e290846086ff0dfc347838689cf19bc273475f84be1d6e8c8844c8eb3023c8aa475780d243d23aac06915bd1d4e04a92bc830312ec0c0474d80d6450a3a4c1e12259029e03480a68e8f0b641834745812a49622c9c4c50b251d0e17192ba8e7712f489a40bb81be02ea39cc1e124d91cd60f0921c8e6712d495b4731802641a203ec06500f901e6032807880f7019403d41ab812206aa12cc06904b10a7e049829e835b02440d641b1812206c2226c06b0899124e04a8492889701ac225445180d61142227c06b089d0976034825c84c301a4130425f80d2097a0acc06702b10556033815482a7019c0a94491812a124224ac0950929029604780a48543024c150472f90361d0a396c81b0f291cae40d87ee8e5320943b847279042491a392c8210f811c863d787a48e3f1ebc3c7471d8f5e1dda38dc7eb0fd11c4e3f587dc8e0b1fac3ec470390161ff22d4c8290b511c0641487f68dff1eb440446fd8f5a1fd237dc7ad0fcd1bde3d687d28de71f9440346878fca1fca329c8050fc5193e40287528b23208c2c8464d90461eca324c8230ead16a64068686802f1c0c00b45918dee005a11bc0ed00ca08da1e8c3a903d20b7c1e8457d80d21efa2bac10d00ce44822b9c09b212d0a8e04d82a28ae3016c848456f80e2417a138c07104e10aae04d82aa854b026c15242a781360a9a154c09b055115b6365856e8a6b1b2c2b844e38d9615ca269c6cb0ad9118e039846282d301bc0b4416b80de05aa045c06d011502e604b80b882cf01bc0b3416580de05920dbc099036d06d604c81b4837702640dd449f8d9615d2232c07308c9119e039846688c301cc23040a18916028224bc013158d123e20a9078891b014c839448380e2414a234c0131a1511260098d088803004c68343f9802634121e9c0131a050f2e0098cfc8793004c67d43c5802633e21d3c01319ed0cce0098cf4863b004c678430d802633ba14ec01319d90a5e0098cf284b718e436c416380de061c0b142379ab201e2104c06f02c504ae38888230e6604aa0dec80b0ee906e61fa86d90c720e6c12a418580de06140b141a7877618f416441a38346070c0e08eac83473b6c0e38f22832f44c43b441838de20edc830417f876e0b220abc5b50429039e0398468819b16842d184f70ae503063f287aa815f1d343b140a785c607a41d490e907a61d7c40987a68147100436a83f88143010c34a8689014245c41e440a180860bb41eb80a30142029c3448695070a0c4c0ab40ab8f5a1f2a051c0c501430f7c021407f90421d12021c0a111f2028403f91710026010c6838ded1baa357413e828325f2019c6da8da106be086412c87630fca1c8405590c7221e34940df808f01d20ad402280a2815702840c14043833e03ac8b880990da21a5434486cf012a033413e8283071203040c190c7221e0b440df81cd160e02bc02180ab22f6083c3bf80950d9607b48d390e5096212f424685a11b720d7c55c40ab815e030404a8dab1a7234746cc8dbd236a011c159821904b21d8c3f287210155010e0608d4f1aa635346888d2d22f60864074804301461c7c38e881310461d643af877b0472096c3068302819b004c6808cfd01ce0b6406640e7812a443c0e681bf218e45c40098cfd19e245f46768cef05b2019c0f6804301ce028c38e88230e4e082468440e780260ab41588b0719f503368b8801319fa46e46788cf503da478c677810902de004c8b88cf100ce0254365910f037e07ec3a887531026201439c872b02aa033428484b1097a169468540a18026028413c827b19fd028603f80a1218e029a062c01319fd028600981b900fe028414286d10d9a0ff2060c06700d2353a050c19f01d645c404c801319f2341c67a8cf100d20b8c04a81e306be030468684bf0c4e33ec5838d7f223e0ab467b8ced01ce011405040c1812a01a400982ef1a12031425980cd0e52204c3af80c104c2085c10e82ab19f5030617780130bce199426785ed1a0901fe009807f018233cc13e8d6e818301fc00980c100fe1b44366817f032e09f41fd4197832e0ea40bf807f1b36004c0d181a7037a09d467f41bd802633f436886cb0d9e33dc1648332834f) (ReplayFast.packedGroup 6 0x202e04e809b101621fc43783c710ea0a642af900e8fd300ac1d1801b0736051c1d28d1719f22144433883b1a0e1fa469ec29910e934e690889b48fd3218c3f48d37a42204a23f4c83b01b2033c04e801b013620044378d371ea605440b8886d0fd2390269bc16f02ea3dc4714856301163dcc29785410b39341e04d809910ea0a647a58f0f02de3e3a428c02b0746006c1cd814719f2025c04c8d0d0532341c69b8d391d6a3b1c0b788509a0f0e8c1cd88010056006c0a38d0d0532341a69dcf1703863a7269cc2b10566072c7c8827f1f1934de04b80991d320ac41598f1104fe3c3269ac09701363b9c0e38f329a670acc1578ef49a63205c3c389b49a5b025c04c82b3055e3b32686c09b1a1a34b40e181c71e3134b6686809701363a840e08ed49a57035c04e83d70085341e68388749a53083c0ec4d279fae3d8c1af8fd09a4b048c0ed4d1f9a3e34841f08f049a433bec74b81c31df9347e78083a91df5346e35988109a2f242468b8d1b10fa069468ec9611003027404c88009a370ee404e809919f6083c4be85771a3d345e04b80991a2e21f41dc8d211a3a225c68d80970136026469189af05323b2c15a8fa09a47025c04d80991d923e6c1588f9c9a430e6c45d88df065a08cc4da87851bee0ec440f8897053226ba68fc80112c134761dc8097013602641638d1b87e2076268bcd171a3606fc04b802b0036026c04c83a3073621640a388bb024e3a6478682b31e1d346e0df80970056006c04d8099074609fc1cd8859028e22ec0938e991e220ac47874d17912e025c04d8d17112e0edc04b809b04fe18f41664d1786260b1a40fc63d076e025c04d881e9a2b18dc1664d1385320ec43158d118e061e82686c097013602647658f8f03963c3a685c965078e231a684c03b112312ec4484d07834a256240fc31305991c1e383882c8e170d8c385881e9a0b0a042014d03813a026427b84e29a030ee410381d899ff1a9c19683490ee31dc41b14cfd840e0ff267dc0970132076267cc02b19ef0824299816a99eb1cbc4164935876e24d2679d10702a508be116822f0d3933c604982d50ed533be2da85a299db21cc96b4ce7812a12f43934cd985c607c48d04cd18d521b7a662c3f107c2407a651c0510115327e30e8619188d30fe30986170c1e30fa293c4f90a4e106434e4c978b7e1762645c0fb1d5d318e25a8475041a113a14fc627053d317e2fe82708357079c08681aa98bb495c27040a580760292604c6390bb9301604d82f301c12ff6084810d1d312fd62c8871097bf019c9884bdd80be00da5d4c0ff0332022a5b0c5cd15831af434e419785aa0c040cb8ba893a3130c2f4844c9363045c0b549a58a36268626684669233131c48c499b866e0ef41aa49958cfe1b724c3c3c7217925be05b81dc92a7134483549358626100a47ac24506a522be09e839d06a921ce27b856c8e53190c36f471d8e3a21cc39489a10af6150c4b7471d8e3a254c49a8ac08e3b1ca44d088f50d961c74447c6eb0db11c765ee899b11ea269404780930da622bc4c3863b16c2223c3ff8703132a1c7441786430572269439489a105fe0e941fd86c907821a7c36f48af8c7a223c4e886d311ea1ca44d0808f01261ffc38e82bb057226c411a82ff12de22bc107839f08052f7647a86cb0e522684578c6e70fb123d60488095011e024c36b83bf077a223c45788f506560ec43d081bd0e060aec1198235130e177c4ca85bb0c5d24d639485431341246620a8462919f1b9c36c471f8e3e0d1a394c9a50e52205c85747298fb6233c4c38729126a141c219861d123124d64d28091012a13a427884ef12a624d42b2c58d0ac9233e3948af1102e1e745ef896f119e21cc2bc8bdc97cb13c428348cf919e23d25b0c9a5012a024c3198b6113352f7e3948bde97c30e741ac4bdf8aee2f764a98bd789e22f3e21e8506976b1afc2954b978dde0c8433a4b89876a09341ac4b818dda1b625b7c3b50db128e61da83548e5326943508b810d8a21cc5b789530d9602540478093102e1ca43ce87f913a22e2436c8a39111e0aec119899511fe18bc4c385bb172710f42f14b9189c62e3e08881b4971315ec378896e9703050c457812315e2205c3c3812911e92dbe09189a5012202542bb857912de21cc0a188af15e2205c3c387db06921a142b2858d0a5a24d25b4c79f0f1204a25b3c57f0ad92d864ca8b078c8618b2467c9a50122024c1d891ff075e0cac46783c1115e0e2c1de86f115ef083c1fe4af38b9600da578d0af13492b7e377832108052b7640b86c495931bbc36c4ac78282141a562c5cb0b9200da560c57712dd2ae627884d29473024404983bb14710d5e0a18356954b1c7415d4a3991ea22bc4f9c32b0761274631c8995130e23fe04a809311fd26c636b8095011e024c2bd88730c7a18e44478995130e16fc31787ff0e3a0aec1198235115e050c4aac39b06b1254618983fa9033206436248ff8b7e18ba47dc2f307ad23e603487bd233243f48d0800d03ed23a604a84bf0e4d22fe206848108c1224620584770a471134106cc9700f906de2668523036e15a4106859c8e77019c288873b21020562414c04101de11f403e4185822e06122cdc59b104b13dc26948238c7a12b20dbc569036d208606a80d30cc1206e08e81b49027078c11b480d83da0d7c0a9480b89ee))) (q (ReplayFast.packedGroup 6 0x8541f08e7d03da0d7c17187431c76073c0e68e191c42023c08483049ab318f405b84ae9aaf08644b24d5388161242449c893116e08d44c64d519a8e39ca6a7c07300da11cc7394d4180e601b42398e208a47005400285229a3f0e946a086eb0a96151c68f88449a9b18cc2ee4d4b884a19343884d3d80de01b469e4d4788ea11ec8164d419a8a151c6a04d458d720e544204d418dd635141d28d1f9a3e1b246a084731a4535164618d451a8d352631d86d89a8f01bc44283a51a823e026a2c151121a1adc4424d4387820e226a0c0dd0d6e168a699c6610c11347e06e8d1f1a6534f669c8d3d1c3e01bc0368d3f82de38aa69ec06f1a7201b47214d399a7205cc0ba8f029a733c740b88f549a6f098488681589a6b38cc0b78e229a670e948204d2d8772051a695c1731f7934a606883b90429349e037806d1c6a39340b78e249a4b17b42f590509a4701cc81b4d1f8a62168a68bc019004e18e431e825492df0efc4b74d1582e605d478347978e0a1e5a685c07300de01b47bd8e7302e63eda683c07100de0cdc1c24d0180e601c44c1c5c70c0d259616b87568e9b1d340fb495b8a42062c0b2494f8432252617281f68efb1df43e8404d809a03e40454945899e118a497c2f7265924a606a80d30cc9042e08581c7035915a62b490c8921f158c0d8490383ce04340ac48f380ce07bc3b540fb81f6073c05c48ed89f2235620e869c82fb05f40b2467b85ba098233bc6770da619ea292c11b0a4a05aa465c1d1171d231e0f681588b37126c2cd41d383a62e3a460c19f091614d2459c7010f0922a627788a78d7e1a72446c38f1335222e27b84d3123214aa444c62921f21b72011c02305f61972442c3a51081220e2e385dc88770efc31e80b7059910ae215843b006d21fe8188e7b08e240e23f8c6b510811c7e38f87f090eb06e404b809b062621a612282c6901709141ac41b9837221d4478884310d215e440547eb8fd601f243ac5771017200447641b99016150c40581b910df3474421857910f9202e0dc880b10db25f4400857712c1212615a8ee890170114405886f10920ee406c809701360264400853103b222242ce8ef91f56402c1d482b120560f9480e484990de202c02288010a6221b406c809912521674424486f813a02642bf8535008a1bac40586c90d6e24a449785831289202e40588678afe219c42ec09d013214d2405c86f10160ee428480450dd633e406c80d707ae168c1fe8207013602647d5902b078e0ea442e81511ee521be284880b008a036406b8099100216741eb88671f5640ac1e38d0b034a21fa433c8671292161c4b248678b0216344c1485f82a23e02424c1a51f55210637586c890172104022880b1086219c0d2886f1105202e40088c68373011440581b910be21244338801118e0694437c09b01323e8c14c88d49093202c0dc885f10de21242bc8801013a025c256889d087a256c30c894e9093202c0dc885f10de15e467c80450372200406c802f0036252443a8211109214b42a08929121e11845d481511ef638ac23a8f7e90eb1b5c369804501ae0f5c1fe486f900221bc022809d0136026443a82991f46157c80448818422100a42fc84311961a9c42183b9012e02640ed8123028642ec45441b98af606e4400885f0aee21ba42fc801012e02641dc81db0246050c2bb8d37114d20f604b80991a01207e78e8f1303863a92405c801111615e42bb885f10862232022c3a51a2e0114442881f11062004445880b108615dc446480b873622041d1883d065a202c42f489d8c6a361a442c045074a345c04b809b110a218c4818619062623cc44dc249058d218e1db809701360c6c68a48518652049c1a447e9812e02640ed4045874a345c02287e91181210e1dc8097013234a23f4c3a30736210c44e83290fd221a4405c12724220d223f4c89d0652025c04c83b920ae205c3c38d25069101161d28d171a5633e404b809b01320e6c3f483b919f60fc41f0820f1016210402288509083232c0dcc8010aee231a022c39b077233ec1f883e11016035c04e8097011a026c01681b91082011443182b51d760d7c77248639eda0d7c7f2404584e209f40224841812e026c7ff82b51dd501162f381e907860f1c0228eef1d763b9c70b80670ea603bc77685fd1de219ac42040458bce0ad40228f6d1cbe400c03380e5112240042fe900511d22104387861f00f9210625f86550de61daa0dcc39b077233ec1f883e11016035c04e8097013600b40dc8fd71a4e3d8c7708fdb1fa607a41e1827104fa019c07485e71c9e1d4c7ec85fd1fba19ac47491bc83730ab400d802d077206e467d480b812e0a6442083a91a66202a420c2991a5a202e46a8d3911651fa61cd83a3055a34ac67c801b005a1fa41f883e107da202c42088631a5a06e469148638056006c0a38097034a0ea46838ea705623cda420c3ed07c20fc4015801b028e0ab404b809b005a218c44d8841024e3a8479982b503723ca2431c02b0036051c04b809b013221440d28d351a0e3a8415a88629a0f20044248127114d218e68f8f351e520d7c13a8f2e90a33b2c7a58fa11f4a0d7c15a8f9f04ea3e6a405c097013602644338863065a202c69e83b11d963e843cf82b510771e244da480b9076033c10a880b10da054469e80cf013a026c04c8f7102ae14d47b9856310dd) (q (ReplayFast.packedGroup 6 0x133428d88be914308d415d484d91fe08d455287fe9097212c4508635116a18e430d88aa909718d445a8547117218e430c88aa8a47148c12e48378d32181a3a6c0ef0e7f148c3a6467b843a19ea386c6190c262fca357c6af0d4a1aac67146fb8c36185430f8cc88cbb196c625864118a1196e322864318891826501861313f916de306861b0c3231222b9cc41187e30ea2b4c11f0ad103e603680f90f85135e278856c89ab173c01b4425844e15ca1fac04b08f2175c21243ed822e47421ccc21f04e10b0632d80df0cb907f602c80b882af17c44a4412b80de01b40ab812b03fa11cc719415783fa369c26a84d7058204ac6a0807100da1bec0ab81710b6e0e641f683f51c7e17b430443f580e201b472c85ed133e187c4cc86351aca14b42da89330a223a521f6c17108d60e64084806d0bce0fd41f686350942392c74884bb08161c3429685b51b1a3a52386c07100da39642aa850907c2114474087bb03da0d7c83f815887eb01b41fa8e4a87db05c42db83ed0db11b1e2b692d687db0fb40368e4a8b6f01b46c8833287331b1c038806d0a8614c468f87310a2210f4498861b127218d46b283990db238fc46283d906be39120abc4d7025616dc2a1853102ae347a37dc4d71a82048c235816f0df6169c386855510ae16bc426470d8df6169c2d58d1e8df735040b784d71096150c6a0816f0b6f135c42b84d7087a21322d9c70d0db9135e1d182c089ab11cc09542c180da07f46a78e7683fb11dc0954195a08a40f4313900a82af1444423412b82ae01cc095847f206904ae6a0815702560fc40ca817107c20654039807108fe3fdc810904705ae03bc6c2419580e601bc0ca41cf88fa36720cdc27f0bbd04ae0ab812b00e611fc7e4419588fe3e1a095c1950336055c6a0806f00e63e1c084817501da04aa0cdcd4100e600940df81c1032a06d47d6419588fe055e039806d1a8239cc2db81571c92065474585a700da01cc0378e2f03c204240b7815522a21d4439f86fb07f20344012801901ea07f46d981bf0396070470c8e3b017206ec31e85570db216cc74684b70b1d0656036807300de38bc6a08e730b6e055c72481e1021205bc0aa91510ea23a2c07a819503fa06fc0e5819b1c3106562d68194833703d4036807300de38bc0f0810902de055439e878120fe01c472a80d100c6006405c81cf1cca066c16084db09ae39b441b82d70621073e07a806d00e601bc71781e1021205bc0aa91510ea201c472a802501260b745ef84d51b6a07f20cdc0d1003202e4156807100e601b472a82c11cda0b5c079830282af01cc036806f1c5e04246c08e8b00da01cc0378e2f07c239f40f680711caa0fc473682d706be055c07b819b060a1d0c0478e3b039e38620cdc19b1a5201b403983f909aa135c4b986351b3d36061078156998b171c31a85de82af066c038807300da39540378e2f01a200940ab8e8d07e20f847368e7d1d1603dc25b87431b0116de03680731d1636b46a0806f1c5e39cc1fc8db702a205bc0a78e490b6e16d474683ed0db218f425b807100e601b472a8db91b760b5c1718cc49b7736f4038807300da395406d8063004e46848e1857d1b7536f606d807300da009c0498dbb854a39926dcc07300da03dc1f88e6c9b6f36b46db8db90b6e150c039806d1ce60fe442b8dbb07da1b626dccdb71b5a150c42b8dbd0dda36e26decd4100da01cc7398dad0b4e392474580f51b660fe436c88571b7718d46dcc61f10a536de2a28dac9b6701b4039806f1c5e078408480711caa36dc0fe875122a220346d94db780e601b401281bf1b6b07046c04db387b239f26d8c43d0bba36be34b85069b5b01b40398e731b5a01cc03683a31ce536b6284846b074a15526d5c5ed05ae03cc47c8451001e00544b24da98aaa368e27785069adb35b46d14da780e601b46d38da39b463a126d3c06d1ad9369636984ae9b4711e47454da185ae36826b6c4731ad91cc62bf80dd00e601bc0368029004a1a4c34486cb063a4ca4865852b0a221cc44934da185ba397a39ac35f0e69367e5c08d649b3b11fc82643f38c66220a1f5c3f307d536662c089429b2f05cc7904d9381de0b5c3938bdf0e1e000c03c4d9181ba00a499483e10085363628889390c3e24f26c5c21d0ead362616e91769b0b07b497f4d81836a38ea6bcc06d1b0a0f2a6b7c3b705a135066a08d791ade36026c2c0dd00e201b401493291b0702842004d6f80da11cc6b74d819af23504039806d1d1611e42828e849af714b42d24d7988fa3504282807308fe11dc8264d73902e1e1c8524d419a8201cc0368e2108fe3d126a0c47700da35047114d2d804a006437786d916de34b26b8c5c70bbd35be2828d6d88de3a1a6b3c2e325fd35966948ac89ac71e1c1a6484d8c3a2132304c99f0c3a10f44c246058c121a2c3024d61807644aa6afcf7902e63ed2238c471205d35760078450832b11cc0368073032a11fc7394d5b9ab63e5c0e38ed89ab7072c0e08ed0832b11fc0ca45af89de2f3a26ec6a10db90656239806d00e63a346ad84d509ba03742d7816d032a066c7108e491aba14242d14d5d80da01cc0378e2f03c204240388e5517be0b8c16b8e7d07be39b26adc06d00e6037404a80911d1238ec2b585a08b5f01cc239806d00e239540378e2f09aa13742358d1f01a2155428485af1c92) (ReplayFast.packedGroup 6 0xa727fec43d095d3f5621884f30a0d364635d8d9090933ff44248fd4a1c324a433b50d7813a435a79ac68d1e69413617482a6914f13dc4534efda09a3bf286fc29907551f2687987c905620f2286ec2210551436e08b8208a1b307648f181dca1af103c01b50d185f60f5a58ac2f305552ade58a8ab6a18f4ca402150c582ca0e12782cf0509c5430617d8664a17b13342315087a10e2bf23b1c76306fd1c2e350870b215d42de35e90730d3942ce16a8752a1532fbc2c38bd4a1371c043155097881a41d2848c3852113046c34e4b15962a0a645aa508799d20a6460750798d7e3642097c12f006d41d619c833b006d41ce19e833f006d41c633286769e971a847a545b38d4216ca6c9c0691b2536662c38c6092c725fc6cc8962a0df1afc27d833f0d3941a635f90c0943702dc2554a0f82be0dfa504c69b0701281e5038a110b1a282208aca1b0b02283a089c113022a1a7282fc33f0701081610280e0a0bb0cac1948b62a0a723bc2c388e6a0a31a8c63b504d8d76180a823c6a10d4a31f25dcc6a10d4e2ee281ec9b103ad40c63078619169d221e0958886a05b2bbc11a8b50a0571034232502196b2186c592501f8b7e18a280ec28f19460a22807c61119bd350e3558d42a0031634800500987362b7a801cfa306a54006275909a9fff2be411a8b589fef0e7c1fe4f9d8c223e727f2c0d50b493f6e37790a308053f6635d869d09ab173426a4f338b9e3cca7ebc4f31f49350e3ea905b09d6163428a86e10292350a7e9c3350a293f461c88df89f6b18d43cc4df98dde37e240cccdd103220b238fc71f192d1cae3958789069a0d1c09186830bb317642834fada0aa3e9621685069f4708f412580369f431af413585cd08aa181a797c6bf1e5d3e7e27c8b6095bb1a9c56e40b3816607727cecf9719313e6e0cf81d69f2f0e943f84f919f0e43e43714995932a18aa2ecc4210bb13e3e2bb8ca6940f160c2c38a069f0f16fc3154f738aee32427b8cccd101d1d063c38740859701cc1654f538fee039a7a5d05d0d893d161d28ade9e6f1aa460b4f3589ee3ad2799c2650c0d3cbe1cb90c09e47171c2f04f198d7a3c6278ec6330bc93c6622c86069e27014c1454ac18b8e2b02788c24f0bc93c3e2e086470c553c1e2f889649e0b13242d14f018256211277ec4610c093be62e5823f0bc53bd62e086410c55397e72f85069ddf187c58f4eed96a6187c5904eeb849e17825c1c6a50d4e2e0a774d0a906913b9e35090b89dcb190c26e4ee184ea1b22701c1391c053b4635e826b0b8e180a666c4e90d0a3332766c26d1d6b181c3018e95899e1182748c6391b693a2e09190b8999b42cc28348838c7210f44414c3d999a186430f8c3c999b333430e8c4c95173a2c2bd8a8a9d1732142bc8a949d0f15dc65d4e858c7e19d2740c57b155539b613d86049cbf04e42aa4e598d7a173c34e4e4f992615dc6584e4d80aa391607e80b89c8316342c18c6a9c7f38cc6448579153138ce2bb857b151d38960e88506965f2cbc2bb8b369c472e642bb8b8c9c1f048c6b1434b8f121cac1a58e0f0bb138862e5823f0bbd38668fe84ae9c2f1aec34e4e1184ca173c1184e0f8842048c2834a4f967e15ec5274e0d899619da705c4f11c13017c703c05b0a0d1e6637787989c0b377c87c8e009c07081c0ee4a8b8aee2a2a700c6470d521b7256ec329101e2b726ffcdf51bad37f634387bc9bf70c8433b4af38b0e1b72220c5e50bbe11045794df986420fea6fad0c50cf937c635e83849bb7171c35e8dda9bdf08d447ec8fd20ad37b63738deb8d7243426f4c23506520d1a46ac41b11a9378e13986769bbf170432386289bbb0c5c1644ddb84d6181a6ecc41d0ba1375e26586649bab09241644dd38256244247ec32911f92d96094834906522d926c0c3b71b0137460d28a6e9ac7358c3624dcf826200da6e6c6190c3a2c8a6e5c72b192d372630c861d14e5371e30c861b189d2b1e21f8ac690331a8440c4dc5825624826e0c03100660aac6dec0df25ad36ee37486d89b73429c3df46318b821aa43184db7a1521b7a6dac435110536ce11985e29b5b132c3304d41862635026d3c6a90c8a1b726cfc199042936763c4834c988f190c3238c469ac7358c40b4d9189f61a726c6c4fb02c22ed26b5c0f71b1d27ce4f990a7136918c66b585c10c8e18c26c2c7fb0c5d360618982d08cb7196c6264d7d829214526bcc5bf101d35ce6b990569aef2c1c3218703105e1b7a6bac435091135ae39787fa99a319146684d698c2e32aa6b2c12b113d353e12485e49a8309241684d2d825621aa66cc3c723fe2b9657286de993f00a469649878d5a261a3d5c24b0f551dd608787748eb303a43ac4c6380d2336262fc0f118c51cee0f7873a830303c40c040f9812e03e2487c1eb121d30fe3078c9e97130bb4944456589d6159245ac6350cf900f60ba803c8e8f03cc3a3474589761d122c9c1f10b2522be1da88ae911b0be462f479b87362e22398c0910d9602546bb908f1aea024c6b58d9b1ad24a846be86910d1222d2014c02701b60aac01290cb227a01bc036831d052e043403983f900521b2c06e92d7080212ec6bc8071078a0b5c39884690b4a14240f38043232e46e43cd83d6826f04dc4464bf380ae0952552c5f10e7d25ce048809313e5252617a80e0916b17c4305871c9157)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c45188bd22be20fc2c39059102a1f540bd86852139143e2a988a30d3e239c2f785b11192416440a905b01ba168c42785871b4e143c2d988d70c7e20b2427c39111c116c646483911256238446685b30c7e16c2287d059102a416c352807300e201bc2c38cdd0b660f0431f8389064e3494287471b8e2a01ea2f7c69f0aa6228c473832910b60e8c0bd450f80e601c40378ff91ed617bc28785a882f7154c46488a30b0e16cc31f9059102a416c09580dd0b4601cc037806d02f616c44278da7105a214a2d8c07300e218120bdd059102a416c66e83cd0b0e16cc40e871b0e121e44352815106ca38d47c485ed09861cfc0bd81f90b61216e2a988a302562494482854910b52416095892520b220543ea86a502a245b427484f112c61452473c8c920b2205482d812b01ba168c037890511ce24942a4885b02a23e044b184f122d92416464812b0d4a03742d1807100de24144708925070a242c34d9168920b416440a905b00e601c4037858719ba16cc81b8ff1078218fc2f6837f0c0a2332473c0710b0e457466e48a38aa6228c482812312861a8485d88e6920b04ac48688c90aee249c447c4f122c9154e2a9893d10bf347c69588c88aa723242a9915b116d154e464812b229e154c42f88c91ba626fa42fc9050aa603742d1869f119201bc447897f11b6217c4d583911f0126ae0368171072239e242fc9ab137e1aac039807100de3d1c798885f07c23ba41c449ab80de349c4d58f2702e63c224d5c17102ea3d7a447c0dd0b46232468f8963125605b4014807100de0e5469e83851a521a6c2699053111d241646489051a5625fa482c55302461a7c464807300e201bc68f89bf116e1aac6e988db120a04a43c2905b19ba1b741e0863f07121a64305899f1c0226aa774c07300e21a6448281290f0a416c36e863f0be2182c4cf4dd3916e0ca40a88dd31a471aac3838cdc90bf01bc691885f11b5348e45b89bf00e201bc1bf838507820c9c7748cdc908f067c4904553908e348c4648d1f0aa6454a423c8c910ae211c68f515da2ba3fc2745c57b119134ae0958e8a9a4715246e249119f0234ac73c472d8256243234fc9111a461cb4346869f12864164095881722c6249234fc72d22d61a7c2d9863f00e21cb436189110d8201cc302516b8d3e1cb4038806f0ed20f0441350538942141a490c32b07591a7e69188c90e5a244434f868d22d6250c095892120a645a61959169217145ae46485870e5a2444691868d025641648b58920a2db41648b5c81722c71e1c8b19169824645962198506a2c704a4485515f8a923592691c72d1192244445180dd00e601bc2d188bd0b0e457c7c49163107e054469183911131458e03880731ff201bc7c48827206e0d7c1c98898a2bf232448888a3117a161c06e85a30e5a01c4037806d22be396c7b588a3117a161c23b889f0a9220fc0a888990b661af42f488aca2bf01cc03885ed115a181431f85b2a2bb01bc1af8f808e5b2444464872d116e228c8adcd1f0b0e22f28aac19f23fd258e46489630b0e160c493515382562482423c85b0b0e211a396c911119204ac396914f9a3e3a2e2a38921921a161c492482d80da0c84038828b0032009c5cb914d0c660952396c91112420e4446d83a310ae0ca449e88db02a2232434f807300e226fc4bf86c10c0a18fc36e882d0e5a0d8c6e9c3c7120924860958921122224f446480dd01b601bc6ba89b70b4626fc4bf8f810a92215c0a888db0d7a267c3318645208935d6038806d06420a3a4bfc9bf0b0e24f2495c8c50b0e2382488c9110d6e14bc6e249118d7604ac488852f122d244635f891102561a7c29788c3065224ac7458da2925714bc095843d0c1e244a488c52f1ac91f6637787d8919304ac48888c90a5e24aa4bcc07100de25b634c868b070925a63c3832b199a16a2477c04117e923266e989790d4a01cc03886c5102a416c4b4896d0c0a18fc47788c922960f048a748ef80e201cc4b4896d0c0a18fc6e988ef12f125a66e9897902562444039806d0c1e35d44b448ef92fe3d2c1e388eea29f1b7c4bf417b81e203d40bd4bf597ea01f26e9c5471ba5453631b86ef063619d28a5c07300e201bc35e90e30d320e22683c6bd1a0d452617a9145845e0aaa8a1c3b71a81450605b8822a0130ed480450fb8de243ea89fc63b1a9d2e4e31c8b92848318ec120417d821e05f289ec067229108360028015097611dc106844aa27311ec020807aa26f1d8438a8079000a07da89ac051215944c60938128a25b013c04548f5877623d2894c5dd1c4210aa893c3bf20c144961959121824e42e2775c2ef2511340619f833d0d7a34042e38fa108563bac8394df58b0642aa6ebc43d0c661bb46fa867307e6375c253511b812e027425651198132027427151139232129a888c6d50cf9442e0b08384a2130e0c13a8388a20715dc61b485d81320274066885c82b7056c1c250998c661bbc84c90cea1ff171c87cc6bd04d63ad287ac5c9226d2b7e1dc820f15bd34260728d08a1df18cc2218f10a1d317ec34e50e78772083c0ee50e38d7a181a828cd651b8a04ac47e88c29c3f13c427a90c88483172c12085de9b330cfc8644d3f9c8236646444b6189f2107a357c6af20a121ce19b8b60856f0a6415b45958b2a21ca459cd391c8634fc70f47c9916618aa14ec3cb0f92) (ReplayFast.packedGroup 6 0x124424fcdeb0da6361a248c9911f6a26ec30689a30d7a09ac248410b8dde2dba066c0cd0216127c6a289a2893f033424f860d1a8a1ba224fcd451321033608580cd0a7217b44cb80d707ae127a29cc0d701b214e48b686628a73035c0168271013a395c04d85831cba17a44cb449f99f2035c016827101b2026c332849f0a72160c2f688d1134e0f1c47b45839ca2189c72e45399cc6189c741449f81ae00b4138809d1cfe38c472b8f2106be2342085c0d70d72042c35e83d68217042c24f849181b2035c699410b8a72124408581490d72033406b85830d2e14ac1eb8ded013a02644b089410a223a4c2af8e3c8b07181c24fc6b901ae127a29cc6b901ae027404c84e30d1a1a5c303849f84d60f5a085c10b1002124606c8d7b0b41042e35c809d013602640858e391cce38a47348563093d042e08586b9093e027401584911d261f14104816b0a7e270c2c1853912f91f1604e836d1ce9127e06b83d701b2035c04e80990d7a0db41bb860521c6198434b849f21622582248c0cd0bce124435c85e7019a00ac04c87c70f7a43f43e28cf68f8f102c25d85e701b2035c01584510a1205ac1bb8605113a19823e2c35b06ee19ec71b85631cb5124620584bb005612443e2919908a214240b288010a962582085c5e7019a027404b80991c4e385471a8e310ac613040f5840b09221f143e391990e961134085846f1c36141471646b9808a34ac35e86b89a57025c04d81b9076e0c4c4a886d3059925461db89508d7309ac3038699070101161c880448d0308641718756819b1a047cb8e730d7244644b080991c7634ac06646b981ae1a3434b860722c2026471d809b1cca1ae473e4d2b92120694421887c8d730ea448446818d0225641d286b892b3264430686e9913a26ea066c9c307f2036404e809912fa033404c8e3b013a3a34695858712c2250427b849e8d73026471d809b1cca027474483f901b2035c35c86c90dd21b9c33080cd0a6a3a3c695862712b11ae606c80d7005a1ae433282711d1e17ac72a468193460e9473944418c7211022ecc4e90d0217626d7c43d1b5e2e4a8bbc03309fa45ce0da84e292df081c09c896e904710b424e8822a2e3126c2cb84d2a2df03fc651516d90c606e28b5c56b0b39097610c825ca2c7278c11a8a2a940f082401882708cb3196433a4115940e0454512429b81ee0a6a8afc6bd07114576295852f1289456e19582990761454e1cd8df88acf146c247441b8836159c96b514f822600da84ec385212222a40b250538c72433a6b7c2490c7635ba827c2490c76177a7fdc0ff04293bae2688eea860f03bc33783069ff3186454d4fd38d961b62370c6ab1fa61b827f8c3c7065a0eaa784c4d11c393bee7f88efb1e113fd631c85e49fe3072c7844f8985c6097a7b5c49d083d28263468a08945b17b45164f338d763ccc3f08036954b130c5524d4b808210246a58f5f81ca01f27a7c2f505553d1e1c88f3184d60a22793c6850a2d3c867908ff50bd23fea790c5ed0bd6413a78aceab1e42070c78a4f099dae07047674efb838e3e4a774c991112e08d445d4351876a0d44201475980761d6270ec2fb0cc1374e01881469b3f08bc1524d2b9d1a158c7444301a44e0c02694c1e31e9d349e88782969a4b17b439f4d1f881612ec2264cf58916134a1d6c32d07592a4e77d81731c39176e2ed86d485370b6c14d419784360abc0cb4a7b82de3a92183c2d5060d29b67f5835f20492796538861b154d27664ed89d90b0e2792535ca7714da160c5354a55822e0592522c4c7082a039a37ec5eb129e1d9437e8620945b23e422689bf801e00543ab49ab8c662e5a4bfc04d050d05fe31b817e92c728b42a28cb2924b043c0b34905827a0d62467c7e120e641a23f2c4b309c11b5602f825487430e8412688cf06a61b5c36a87e50bbd233e34786990d921b4c2ef47e18b9a117430346a999ea1b82286c6cb119d06b62c781ad223a1f821a3cbe7078e2e620c8c9050dae06441a3850d153224943548a96924b0e941908f45052203fc6cf46a9952618e4492450d868e2a4c48286350c262a5a1a3c9050c6a241454b8f97068e18e454843478c322a620c8c2330c722a440c88a931f2e2a6431a8619152d064636b86d30d5216f43068a9706422a5432389630c1e0fec54c83c1032237b4522884114aa1adc1948a7b0a1a0d1a4b1c3a50c1e2a620c8cf970dae0c848048df910821a3c1aa8191210a430433b4943876a22c2495c3b5124f09344584905920a1e6454b89271532184c30c8a931ae22a42493cf97074a2104549868b0bbe2492482c9051f6a2a5a485c321116914363c2905b0f2216a4372850d06c524164858a930c262a6448289258c1a2a42482c233049a29146a2890514aa20ac66883c714c5242e7cb8a991f6a2a5c30f861914da36d454849058f0e26d453148e79f2e0e946a288e189060a2245ec38b216922c61c587e2915b1b2c5b748a380be435a44cc5330b451d3616b874c8e0f1ab438390aa90b703dc98a4017a2b2005a427c06524ed20fe5b9857716e920b625d840b08951ece1f483dd0db11a7e0f787b28bdf095414545b181de01f22a9c6a52175143e0918be482f71a7c464807300e201bc2a988a320b2205482d850f117a161c66e85b3078218fc0bd889907121a6430588ad1c0222c20bdc50f1192)) (q (ReplayFast.packedGroup 6 0x26c474c4189923e3a8c07b803f00fa1c6437b870f222e12c42c485e712363acc26884cb1d623ab404a882d0a12144474b8189140e29541bb8e991d4e07a43f44589896203dc95a8ead09963acc336858909c9343607f8c8b1c26247c01f8c5c9a1300fc4484cfb82d63a5a67cc01104b133de1f88ea498bb03c403e4a93891a3aa42038eb30f0619a4751828115252fd675182851d492dbe07b866f09c92da62f681f6923f11d42368e13091a3aa242dc36f1d49162623a84c30e664ad4227891f1d5a162442d8eb0952717a4754853908de27446fe862093870dac752499d8126362a4cbc0f705ca11d4552498b896a3aba46fc56b211d1f2e2f58d890eca1bfc3e58627030e3ab23e5c7cb0f6b12e475747598cd617ac39a8093001a3a843da82f3055a0a9a39ac2d700d21d5c8ab8217043a0ab41518ea087db17ac3f58758840b0a0c75241878bd6032475787831d5601cc263908f040a3a9c0c38c051d420fb46c4420583e207a4758856b1d31061e75787831d56131c03982ff0bd6032416b8257040a3a640ef81e703d63a6c74b8eb10a52061c0b4835b04be0fb646f8764830f03fc0c3828e840b15ac75881ef03ca3a5c74d8117036a034c066820507da3a922f9ceaf0bce0b5c3f580cd00ea0bfc6878d19096a12e425b8eab1d663ac403984e71d3604143e18ea70e6a3a5c29485f3091d1fae000800d0fd5139e2f384cd00e617f474f82d7019a139c0708eaf01fe384c23f89591d5a262c2b34959812a12cc68c45f388aa116406685f30bce01cc4ac835b1f12448c387922300fa05b401c8165023642da4c5c459099a33ba273c5fd1d3e0b5c2f382f51d42024c10e8d890eae1d9437b84e71d5e12cc2b38eac89cf133423584590b46169c2738eae92b305ac29281190bf1216e25a885b1a1e101420390771d5212842b58e9903d2077c75387b31d35247e00782db0cda03dc25a806b1b1d1e0e2f48473096a1e0c42dc44d2332216a3c1c473096a1e0c42dc7d110b51e0e00a80070cda0b6c07b878306060ab42f4847315f6470c03e81f71c263a7c13b8e9d055e1094750478388e612d446f878292373a8c16d80f708ea2a9474f891b04ea3a9248dcea308ea12d407b8e9d007e01f438c88df8dee216a3d3c7a7031b0634752416391be3a6c0b181171d3207a448ac3e11d4d237e0ef8e99031a436a468c1571d5522ee5b48920913b04e45c7489b89de457240fcefb103d21be1cc82908deb03b437a486d90da0acc1578ebc90db3ae41588f6490c7357c7384417882e141a42ecc5d00f91fa616c884e8efb03c43be87e48eb30b9468c420d8b42083407045518d563cda29fc5510a7e167a374c4ef1c2d1ac6135828e892318e424845ef812e14de04c876c892310f488d40cd819a227429b85ef0922247c30b8883133917be44e8537019a262c30e891f013a025c2f74537819a027404b86190c3e184c29b89150bdf10cc25445378922220c48d44918c7212420a5c3bd02861fa2066c14b019a21b2163c6350ce5083636580d910b9033606c802f019a151c298846083470acc1588f2a8297033406c802f10de14dc2a68460819b226c0a581a3019a268c4958958834721d40a540cd9136033403a814b10ea24241c6833704d623d430290e3051e0a3444b863f0b760bfc11989af056e0a6484d876e8297033403a80d901ae052c10682c704d6068c9028604858f0334106814b072201d406c80d7003600b416383210522265c12a42c7819a226c4d1820d112e026c48480d901ae027404b89bb0c1a18544c88923135e197c320829920323bc46a58435202508360a580cd11360e4403a80970626218c6b7828f13762644135860d1345068e00d802d0d7a09ac4c185ee8297052c44d883d10fa15e468e414b819a226c45d88df0652019404e8097011a00ac00d885904121d6443e8147024e42943c28791058e068c1f0814b1e063cf47528f3f021a08320d1c3c1013a025c04c8d3911a21ba46868d210d620f7c0d181e702e642cc78d48f782e23ce23acc1bf019a226c46f802b041201d406b8097013600b416383b919f60f841f2828f04e2179c47b900720363bdc16a82b10eb123de066889b013a025c23b892311ee3df46848ebe91ef21640a8852f1281052e032809d012e023404c8f4d1f523b3c7d3814b041b054420580e5007611dc1068bf491a301d4468817102ea3d22468ca931e15073e23b81ce9137035c6a283d7058d1ac6358836106c617b46cb48379a763c3224fced31f1a071c78b40cd906e127c0664491886a446a066c0cd11ee124444b89af106e026c1c889090532398406688f70922225c4d789090532226c4d180d901ae025c04d88d104ee269c32f89bb0c82401477882b51fb9269e319879891a3033447b8491112e26bc48482991136036406b88d1132f19944d548d19136268c4d780d901ae026c32f89bb0c82234480a48f7913620dc06c80d7013635141908313135e268c484865f1376225c14c86411cd6405413d88d18bda3f9a2f2c43d0bc9226e41b8ddb019920de066809703721f1e31d91428f8b1a642f046e99ab63c52248c0970136226a163c0451a55033606684910dd20b1c1428d2a858f1ba404b809b03720b1c1418d2a8dd3035c1eb46b98d1e20da331c1511dfd160e1578ea28a733a742eb8ea88923) (q (ReplayFast.packedGroup 6 0x3ac475784b509663aac75685290bf22912479c4b71d5d197e3d8865e8e770aac750465f9d660b7c74f85eb022e3a640f482df1d3e0b7401882ab1d421ed44ce42df90b60b7a2ffc4c30b06384c23a85e923250b7e08d81190062343c13882df1d5617de2fb85ff0d390b7e687811b023200c413885f51d66045c74c82dd088a197c29c8e130f621cec0f58eb109923ab475782df12351ec669b8eae8e77343c2fa85391c263acc26185e70122494a32fcd0f0236046401882710bea3acc32f8e130b063aba32fc02b004a03840718d0f0236046401882710bea3acc26185e7022e3a6404882dd24a600ac01280e103be3a6c64592891235163e34f815302b23ac428485a30b6a259474d42df9d5609c413985e71cda3a746848e1285bb0b7416f8eb305b61dea181c65f02b10b7e16e82d3020e00c418184cf09a2132c7578eab1d623ab416f827106b611cc2c78e970a221a7c32fd0811059163e01882dd05a60b7c1388d0f02360df41bb8ea72292163a16fc3030bce132c75684d11d62133c75582dd05a6041c01882ab1d420b7c75383d7125e0d6c39d8e9686070b741698025005600c407082ab1d420b547518323060634e2191c3230cbd17d62fa90e885bb3a7c16e8ea105a61bfe01882aa8b170b4c8f34525899633b20b1c1f102c60db475342658bd60b940fb87650dee1bfc2c542178b9e18fc01a80311a1e085c74b816b0a4a117c35d845904563bf210bc5e7042e099474f42178f6234dc10b802d004e0b944798093012a3a8475682e90442131c74e8d3301c2384c0818e9b03ee05cc891870f243d23ce17284b91a6e085c3ab47b1805a009c0f781e103da3ac474d8ea7099a2e222c7c2df1d410fd625c82e7234103ce16b82391d3603cc26781e100d212142c785e708c624644d28405081a3ab47588ea919ce1ec41fa458f85ae03cc0f0821903ee1d743b090fd0c9a194c6fe8eb1096e23cc2d680951d5a123c84785090aae163a6fec4cf0a3622ac2308ea9080a0fd26b5c093055e455a3e0c7c1082a10342544d3781e203d469b43ed85ca0fb25fec47f17f9352e07980ef1a6f3a6c11c8e1299e30b6c8804bfd896e213a549c511089d25960b987cb8a72384a3bdc6fd1d451d6e0498ea08dfb09e4752465180e603340708c0505ee0bb47508e9f1d46024c10e865101de25943e5847f1d5d162e17284b1099a131c32a8eb11d5e3ab423f80f112b2162c2724649899e039a291c4770bda148a2c4c1030fb9160e13d87831d4508e611c853984fa3a9211cc0ff1d3e1bf40cc848d0b063aac242877b1752328c750802100723a7429c821d0471160e74f85ed091a3aa423784070eb63ac4260844d0f7a43f46c48ea10dfa3a9414182851d3a16247514239928a179c6c4875d0c923a9411c82850b051bf62468eb317fa3aa474f8a930dfa11e47574a93833203fc65184851d5e2a4c7554bfd8cd62fd237ece9d0a721bf24a4c46b08fa118c2068ea88ef7133c07f806d013625222c4c2f5013603fc0368eaf0b120382328c0cd0bda17ac755877b1d6503de1788ea101260bac75182f91d66019c16980df01ee12e4336928321da1bfc88e86510caa189c36d8ead1d6216942ab856b1d322ff462fc3a903610e1e759866d097203dc2f382d301be142422c83871d2e019c0f682611d3e0bc47508cf10de6195436d862084c307b4033835f140e468418291c300220982503c00b001a34da1c3c45d070d26c6130910d12051a1e3368d6a8c43146c75845fb9d2e0ddc7534303812617f4755806b01c6035406980cf0606384c07f8d331d5e3a6c75184b50cde0b54157915703ca281c75843038bfa3aac071803f08ee01f438787170bf61e0475182d5055e0c0c3378eae8bf73abc2fd84b509723aac2fe8eb28bf7040c74d8eaf01c6035401f85e70126343c3108eab08ea317c62e85090e2a193c34380c705be0b847538eb30bea17ec4d88e9702e6144475885a30b4e08024d8c37702d61d2608c90888d0f01943a487271d2e077c0f18e991d4e0ddc4d8462182063a6c75780e301aa00fc03280930bfa3acc170847f0e921c9c62e8e9703ca352c2f382330e1e1c5c89186871bfa3a7c2fe8eb308fe19a431088bf0a7137f610d82dd03ed376e882807c9b2f48fc2d14d8f9ace362e7528d7b87be3a9a67dc16d02e6082474b41898a12144467d418583de07ac0f28e971d323a6c0c281891c2535be17b8d0f006204746b7869d20f21aec1384d6f80620bdc2fa89c304e1356e88b89c30ade120c75585e708ee113a6a5c5291d6134ee1ef8ea49a733a9413a8e9c840b081474e4d3380da04040704d2b837e06d2690c09305be4682273c0bf019212d425984b709723aac7568eb11d6602745228eeb09ce3a8a5eec41117b93476752836f1d2d1d6e03680ff033212342da8ea91a3a3aac7578407096a11b40668a9309a2038416982f505f23a843ad8e9e9a3b12144d2851b1f2e1552503c1e103be3a5c74c818b0a3a29523f4c18b2311162610c82d7096a03dc26884cb1d623ab404a85891d3607942f689648b13025425a806b123e16243de919921fa468412c81ef03d60d6c74b81851d31162620585ed0899062648f806b1d4603dc01f807d0e1e445c89181891d3e0b5c10c899704b23acc1ad84d109963ac47568ce7105a07bc0f585091d2e) (ReplayFast.packedGroup 6 0x34dc019811908c6179c23084fb0a1202bc74b82dd020e343c0f784b7060a02445038e991d3e04742fb411982b241fc38a84851c26065c74f81191d4612044148ea882bb02bc01884b9096e3acc758888d067e237c20d8120823300ac08c82eb264a1ed40ae4197890a384c0ac907f0e2a1cf487e846b05ba06c40cb8ea3017e04620cbc46b05ba065c03e41b18b62065e002825882b311ac0578e970066343c0d88ea702b202f406481ef03c2079c7588e9b1d3208e408e811f1c26065c74f851b01ce06dc2fc8c8b0543194475941b782323a8c16e80331a1e039c2f385f904be3acc3b2866d0dee365a0cbc2f7032d05660d88ea708d602bc74b82dd020e00cc012802b02b2054c284848501ce384c2f38173117e3a6c7528ea91d5e2e240208d3709ce3a8c0d0866f1d3e213c2fe836b0cee23620d8c46b015e3a5c16e8107006600940f688c702a6142407385e7090a384c0b988bf1d363aa475784e7008234dc08c81a11d463a7c33785fd109e19dc13588d883431fac3aa4119815e3a5c03382dd020e00cc0d082eb05da0ba474f8ea71d4207b404981190f6246820d0c0af1d2e0b7408380250056038469980e302063abc7098e9b02e607840a9913d20fe000438a847f00f5065e015802501c202bc74b80331a1e07bc0f081e71d623a6c74c81b7023a17dc28d80e6830f1bf474f415d9d6617f41914119a2a2470c0ac878f0cf5045e1af8258815f0b740838033022e3a6404881870342057475982ef05f60bd417c8ea31d4e3a8474f8d4b075201a405781191d56259475885251d5a243c25e91148233061c0ae8eb305f23a7c08c82f51d42087416e8b688233061c0ae8eb305f23a7c03481171d320bec75382f51d420ea41778ea31a96068406f809105ba041c019875d2386447462f91a0815f061c0ae8eb305f23a7c17a8ea1043a0bbc7518d4b05f63a9c06f81171d32046c08c82dd1a1e179c2fc8eab19da02bc0fb415d830e057475182e905d63a8474f81970eba06c42f38d888363065c3ae818702ba3a8c1758e9f05d23a8410e88d1030e057475182eb1d3e045c74c82ed1d4e0ba475083a90232037c01980e721263ac436d85eb1805065e08b8e99030e057475182ed1d4e0ba475083a905d63a7c10e81a101be0b74083803322ea447415081b10c4e1b1a0aec1971d56057474f818701be00cc134852101cd065e0cb8e1300ca045c74c8d4b0342024416e84c30ed61e04102cd4b19e1065e08b8e99030e057474f82f71d4e0bc475083a91a96065c13b8e9c82bb352c0d081171d32024416f8eb1098a057470985eb1a96081224acd4b0be208166ab820482bb068403481171d32024416e91a123321dac87e815d1d5617c40ab8755002a00141ad8451225614240b6816882bb068403481171d32024416e91a115f6061c06f815d07da11ac29087ce82bb00cc0b6815d244611ac23042df8f6a01a46a581a1022e3a6404882dd0ed61e0416f8ea7092a384c11c8e9b0cd61d1a24ac1a1022e3a6404882dd030e037c01984951d5617c432444958a52039c23085e708d6346216fcd4b0eb106860c380df01a6045c74c8025005603240f581df03d23ac474d8ea70f8608e45c482f71d66384c7518e9f0ca23aac4cb8eae830f045c74c803300560b7c74f81a10e963acc2b18ead0eee3aac24a8e9b0b123a8c2af81eb1d6214a4230846b030d157e01580250342038424a8e9b19161d2c75985891d4619b425c80e30abe3a9c16f8e9f022e3a6404887a70e6912563a58eb30f6a12523d3c7771d56158c75685e70a42291224ac1171d32077c16f8e9f0e963acc2f582df1d3e045c74c809105ba00ac01281a101c2038c2af84951d4d1dde3a58eb3005600940d080e101c6157c75382df1d3e045c74c809105ba17c426187771d36077c24a477781c608e464586ff923e2a9470945638abe3a9c2b1816107ad158e37f8eab0e963acc25f848b005600940d080e101c6157c75382df1d3e045c74c811b05ba00cc07385e70ac61ee475846ff8e963acc16f8e9f0be21bfa3a5c02b004a068407080e30abe3a9c16f8e9f0236046416e8d0f218219842f385f90cce3aac1eb8eaf06b612d423984e10eee097a37fc02b004a068407080e30abe3a9c16f8e9f022e3a6416e84bb0ac63ac437f81df1d3608e4645891f0e7e384a37fc0910c931d541ad87a68ac702440f58495a5a61d520d0c2df1d3e1ec437f8ea1096201a408b8e9901220b740d08eab099a131c2678eb11d5a3acc0f585630c4e4a0c055849483433abc16f8e9f0f621bfc75084b100d2045c74c809105ba192475984d109963ac475681eb0ac60682324c21d0962045c74c82dd003a055c2f88765133a45640f586491d62102c2648eac8cbf0f9474d464989620354226873308d6384c0c5808a892b12c424a455f822e3a6408380310cbe23cc3a5855f09a2132c3248eb099db07a416e810700660ea44ce8c5f836212ec363c55725ae3ab22afc8f30e96045c74c81e9020e00cc01886c70abe3ab415590771d42155c62f455f822e3a640f488f30e96041c01882ab1d420ea42af81b08d8f045c74c8033023623cc3a5810700623ac436386499d5a243c1d4873a8a4b149432449a593163aaa4b2c5290c9123ce32f87b1022e3a640f482df1d3e01a4048811b02320b74687831111e6)))) (q (q (ReplayFast.packedGroup 6 0x6dc268827101c20d6c18281e103da3a6c7538d6f0426168a0acceaf05fa384c08c8eab0dfa246a0a7ceaf02aa3ac43d880151d32046475580af1d2e0b742848159029e0c4475982fd1c2605cc74d85b507a23ab404a85fe862302bc74b8159029e05440aa8eb10f620464755806705ba041c0db84d1062241fc2c741599d5e1ec400a8e99023e04740578e9705ba041c0188d0f02b2384c11c8e9b03c20bf475985f5036e09c41ad913c85fb04642c18eaa82b3046475580af1d2e142475781551d621ec416e810700620bf40ac81e103da3a6c75383ed1d660f9448d43ed89a233ba1e8c4c922d50bf608c8eab08ea055475880151d3202540008ead00f613242b587190b3a1bdc17e415980ce44f4941921506b6456400382710bce1cca0aac1551d3e05646a5877a82b3005474c815907a20d6c01881551d3e0bdc1388d0f023e04742fa88fb1d42024c75980af1d2e07bc08c8eab05ba17fc75743d182aa3a7c0578e9703de0464755851105ba041c3d88305032f024c6cd8ea082b31ec475381191d56041c0578e9702b21a7c8a881551d3e07bc288806705ba0c146908ea105e206da0acc1551d3e02bc74b81ef02323aac28882dd06b61bf47518ea51a9609f413a81591c263a7401f807d0e32065c42791590bce35720acc27d08ee384a0aac7b102323aac0aa8eb30be202bc74b81ef0a220b74060415582aa3a8c0578e9703de0464755851105ba041c17787b1036e0c140ac835f1d360f9475341b78062024c39d415982aa3a8c3d880af1d2e07bc08c8eab0a220b740838bdf02e629ec1428e1282ab02bc74b81ef02323aac28881551c2608e46d58e9a82ab352c0578e9703de0464755851105ba00c406085f11d6605540498f4f1d4105560578e9705ba07bc75281191d5614440838bdf060a05cc1af89151d35030647c89bf08a1005608c8eab1316030475380151d460564969809102aa3a7c0578e9703ce00547518d4b036e179c16e87548183005475181551d3e02bc74b835f0181005600a8eb302aa3a7c0578e9703ce024408c8eab05ba041c012802b05de1ec41e880e11a66040c7098e9b1d5e05cc25a8ea5227a0d7c6bd43d1802a3acc0578e9703ce024408c8eab00ce0b7425884cb09a24a0c7568eb11d5e4564205851108e6112a0dbc0af1d2e055474f81b706be3a9c1ad8ea302b20f5a0dbc1191d56262c75180c11d4e352c00a8eb3015e3a5c0f3809102323aac16e8107004a00ac18285111d6224a43e140c182b2352c01881b701821cea0dbc119134905666a580151d66055474f80af1d2e046475582fb05ea3a9c750835f1316030200ac7b10029055e1af8d8a802b046475584c302aa3a7c2f880af1d2e079c048806705ba1dac94190fd22b205640db8ea3092a055c7098015000a11440a8912a836f02bc74b81551d3e3a9408c8eab0986079c16e809100ce1dac87e85f104fe253c74e415982323aac26180af1d2e079c16e809102aa3a7c2f8875482ab1ec40cf815502b202bc74b81e70122046475582dd036e3acc752827d1c2617a492941b7812202bc74b81e705ba019c0cf815502b20c4483f81191d56041c01882f904e20d6c34f8eb109a2163a0acc1191d5602bc012802b006212c426184c11d663ac417c827101c20cfc09084ff09f63f92060c0af1d2e02440f382dd00ce1dac06083d082ab0464755898b0f62179c0578e9703ce024408c8eab05ba3a9413e92531c2504660578e9700ce0b74687815902aa046474f85fd1d6606dc74c809103ce1ec43b587810dfa33c475141b7823a047c2fb4119823202bc74b835f036e3a9c75281e106470f8474d41b785ba05540ac85e7015e3a5c08c835f1d4e06dc9698118836f0bb41798ea31d42352c4ce415582aa384c08c80af1d2e06dc753835f05bf14e474f41b782aa384c2588025005606dc07082fb05bd06de04387c102bb3abc25b8eb082ab04641ad80af1d2e00c40aa81730f6a3a9474d8eb3111a06da0aac15d017e032425881590bce02bc74b82dd020e00cc911846b08c214240aa907f226e3a7c2fe82df8f6a3aca0aec075019212c408c80af1d2e041c012870f225e448c0aa85091d5e12cc2738ead02ba3a7c1af82df1d4e3a941ef810485bf05642f38119015e3a5c012835f1b123a9c6028ea082b33abc019815901ce188469b803302b2118c0578e9703de12dc16f84851c250b7e019815908c611ac0738509015e3a5c16e810705be05545ef907f00021c6a16fc03302b2118c235811906b602bc74b817309023a9474d8ea90082065c0dbce9f06be24520cbc2dd09063a84049884e82b304641ad80af1d2e0b74083801d0062037c06a84b1099a131c26782711d623ab47578eb31d3e07bc04a8d3706be3a9c752815917be05b40cb808b07c2384c0b98e9a832f11ac24283ed1c2505667578d37015e3a5c03384b1099a3ac40f782dd098e3ab404a87270e1e0464019850902a2119424084851d5244e47094119815e3a5c03382dd020e00cc08c84b1099a131c2678eb11d5a3abc75981ef012a34dc94183050dee14240ac846508d619a43f241598232133475880af1d2e12c40f78eaf1a6e041c16e84c71d5a0254182913d02da019c94186f70ed61bcc2678eb301aa00742f384570116384c23f866909ca161c32a41199d5e00cc08c84610c42) (q (ReplayFast.packedGroup 6 0x30c75584c71d5a13347588ce70ef23abc2678d951d65058e75780f701863aac053807d1d3e0b5c0348e131a960194049899d2342179c57d81551d5210340ae894505363aca0aec0691c263abc57d81551d52030c2408eaa82ab010423d8c5c823f078474d40f782ba030c75588ab0a363aa475780691c2603240618eab014e01f474f84b308f63ab40aa8a4481af06340b240c39d5e029c03e8e9f05ae01a47098d4b08ea12d469240af80ca1c9c8d0884f20da1c3c8e180052446054412c407d814e0bfc0348e13023e0be47598eaf00fa246c755407d8186047c0538eaf05e23a841698d4b00d2384c23f807d04d23a7448c80ae8187047c17c8eb3014e3abc33684b905e23a8404982f71d4e0b4c06b80711a9601a4709801508d601f474e821f0f063aac0618eb102b2179c22c826f02d63a5c0f680f6818701a47098065002a07c45fe872700721f34061407d807e0abc180807c815f087c05380691c26047c1788ea105f23acc06f80d700e200547568627015e20a4754805f006e103475584770bd209a4622411f823e3aba0abc1571d49047e03880a705fe01a470980cd08fe038408f827d1d561e0c759818509a2132c1388eb11d5a0d6c1028d1d0a220c0c416800322b21c6408e411f80d2384c053801502c63aac2fe84cd098e117c7598eb11d5a09ac0b5811f036d058e2f380691c26029c3378d4b0f063acc2658ead256a1ef43c0830706123a84156842482af058c08fc1ef1d2d029e0538ea2823b11d462e411988f61df42048c5d0c821c3c392849281e733ec74d40a7830e029c06685eb0bda3acc75582ef0595029e053806f00e23a5c74f80f30232055c4664119814e01a470980731d5611dc0388e9f023a0d6c08c8e9d04fe3a9208cc25d007e376a079cea5014e0f7c0348e1300e23a7c037811d1d2e0054753914b03da359c67d811e814f03cc75980cd00d2384c11c81891d3e1814172821d1b860384750811905da024c6c48ea70ec2470c89186530e1e085c911816d014e3a5c0f6835f0f6a068210bc0691c2611f475488ab0f6a318c7584189847203cc75980cd00d2384c99282171d5609cc74e811d0311085e258801508b63abc132803920fa09b410b426580d2384c757847f0cd234dc42e42398472061a0c4c0691c2611dc01f84b1002a224403e8ead0e1e132488b8eb1089e2a4c68e8188847303cc75980691c260b9410e8dc31d4204646c491230e1e099475584c3047109960348e13129201a4709807d00823aa4206848108c5087617280691c2612c43d882391d563abc3348265043a3a846bf82191d3908e623b873e81e703340348e1305de3abc0708d3708fe12c426784cb09a23aac7568eb1256a02543de919922b243f438c8891007e3a741398e9f00d2384c00a8c630a46488c753835b19f6197a061c037081a10547548ead08f21f92034cbf51d5e0b7c00a80691d2e0a8c061895b1d55030e16b84b508e617b45b787d12332470c1bd406985ae352c11c8e9b03c201a475584b508e628b2034c2391d36078416b80690cde352c061848505ba1dac3c087471d4e3a943ac82831d6603cc74e42dd896612dc75685671d61030e04a8ead01263a8406182391d36078416b8d4b090a123c48c85090bce281c130835b11f63a9a151c2391d3600542d687e91d610a7e0f28e9a830b0bfc75984d11d6201ac69b84b1043e089c74e8ea105aa06143378d6a830b037c102818484fb3a8c3378d4b099e131c7598ead04fa087c1138e9d053e3a8213ec4c71d5a133475884cf1d6609c410287cb036f11fc0db420583de07c42fd41b780ca025416d84b10d0d0566455847f0a363aa452280411d5a1bf4751866f0ef9055616b8d4b0bce25642f98eac829f0254756411f99ee3a6a08cc11d1c25029e00a816504121424294835b1d621b6c2c980a70aae046208ec0ed1d36352c67b8ea28233432474c410788ee2742057c0710e2e1e0406680e1264a0be475182051d6502ae6b38e9e802b0464755898b1d5e1ec400a80ab1d3e046475580af1d2e0b740838e9b03c203062f680c0820f046475580ab1d3e247c0158025020e3acc0aa8eb11dd63a8c11c8e130bda1d32083ceaf02323aac0558e9f0be21ec400a80af1d2e0b7406081e11d3608e437f40158f62046475580af1d2e14240558e9f02aa3ac400a81e103da3a6c753823907da384c7598eaf132e0f94751401581563a7c08c8eab020e3a9c00a82ed05e60bec7518ea11d66024c10e8f06802b142400a80ab1d3e041c75381191d5617b40558e9f015e3a5c03382dd006226743ab8ea104320a8c74e8d7f055a4394751410782323aac0578e970a1202ac74f835f020e06dc2f682dd01561d5474f401582aa3ac400a8e99004a00ac04a8ead099215ac7f280e0820f055475880151d32037c08380951d5a15ac2d2410781563a7c0578e9700ce0b748d091c3020e3acc17a857d1d41041e08c8eab05ba17c412f40ab82aa3ac408e82f11d420be4759809305ba0bac7518d4b015e3a5c03382f71d4e07b494180ab029e46848a880df020e047c74d880317be1ce453d827d1c25053e00a8e9902323aac2ab856b0e8a3ab208fc2391c26047417582f91d660464755891b1d5d04760aa8eb1002a3a6408f811d015e3a5c16e8107004a00ac0188d0f0f62053c0ac8eb30bea) (ReplayFast.packedGroup 6 0xf047a5407ba07a067203cc49d08aa107a03bcfad006d01a636984a6808318f450d403f9a7e1b7201cc6990d160e0200ac63b049235c2008c3b91591003e7a681c31d7d00361dc83fe8017013c3ef4007876a22f2002c573187e16dc629400380063a7c37e8069000a002a001cea500060b8c75382d707be3a8a002c00300fa040c75182d91d4e0b5475082db1d660b5c74f80cb000e3a5c0348e13000a3aac006870f1ab6142428883ed1d61003603e81031d460014755800305ae3a7c6868d38800b000c16c8ea705aa3a8416d8eb305ae3a7c4e1856e800701f4068800313163aac0028c8b09ce12dc310400580d20014005c10500f9001600180c9000e3a5c03e80e300d2384c0818eaf1d3600140b98d8f1d3d00164c58eab00d2384c25b84b91d623acc2fe81588007002c0038e9700d2384c00780071d2e000c08f807d0006001c74b81e71d32005410581b48007001474f8197001a3a8c0038e9700fa038c0348e1300ca44ac01c8003008200fc89e8ea91d3a0d6c0574005801601a470980071d2e0014007cea502e60c8a002c00b000e3a5c03e80e300d2384c00287150022193c74d81e10dea15ec100400580fa038c0348e1300f2003c000800480230f84752400f80fa001c74b81e11d36322c0f78eb101c601a4709913924463aa448f88ab1d5500160078ea3000e3a5c03e80e301aa01a470980650e4e46848958d930e1e470c0028509244607dc23584470bce119c755400f9a76002a006c0071d2e01f40818e9b03c23abc07180d500d2384c032872722561c3c001804124462f7c75484750a1222fc755400b800e3a5c03e80e300d2384c75381ed00163a8c0818e9b02e602ac3bd800b80fa038c0348e1300ca001c74b8ea703da00348d091c322a21c9c3a7870f001603540078ea900f63a7c1af8d670eaa06c408b80a70bce01dc008811d118e3aac28487a480f7002c0038e971d4e07b40348e1300ca01f4071800d0e4e1c3c0078ea900f600e401f8e9d015f087c03e80d301a2033c0348e13002a09c42f3803721ae103475687531d5501ee00580071d2e3a9c0f680691c26019403e80e3001a1c9c3878015225633ec74d80c11915003e0348e13008201f407180691c2600540aa8079191603ca006c07d1d4e003474d8c8b00d2384c00080e30f5100360348e1301223a6400080071d2e00540b98d2b1025002e0038e971d4e07b403e80e301a201a4709801506b6003474f800f012602540058ea11d5a089c03d8ea911463a740618c8b1d3605cc05740c3812a3ab403e80911d32002c000835b000e3a5c06a80690dfa0414060870f225e231c28488bf1d561a7c75885b507a103060348e1300fa038c3f940af82a6441c90f407b801e002c000835b000e3a5c0f6807d01c601a470980af1d46040c7578e9b08f605cc679807a815f003c0488e9900160d6c0038e9700fa01a47098015015e322c74d8d2b0e4502be03e80e300d2384c23d80af0e321bdc0d440af80d20554709400f86b6001c74b81ed00fa038c0348e1300ca1c9c8d0870f0e9e4544053800f02aa3aa2053c0071d2e07b403e80691c2600546458e9b0ece3a6469586f4801f001c74b81ed00d2384c03e80e301a2033c00a8d0f1d4a0da41b8800f1d3a00fc23f884e801f087c5ee400d800e3a5c75381ed00fa038c0348e131ace0d6c0038e971d4e07b403e80e301aa01a470981731d36322c0818ea3001e029c75488bf1d5611d40578001001a1f9c2d840a78082055423d884f0e1e00348918258801f01a4709807d000e3a5c0b98e9b04ae3a9c0f680e301a6034406780151a1e142435f874304c20e2474c85e70d364324007851b09a6222c20a846b090241cc01c8061048e213c6cf875a801f01a4709807d1916001c74b80e31d562ed423a80af0ad6053a003c007030e01f400381031d363abc05385090a4214747558eb1096a079406082e31d4a162c7534007814e058c003870f1d46030c74f82d7014e14242f6851d001e3ac2003c015000e063410440079d46030c74f80a70a120d6c003851d1d61001e16b80691c2601f426080c103ca3a6c645891f023a06c400387f50ec9030603e80e30181030e00a818d10b60822007c4c1222e01f407180691c260194227845108ea003c645829f0e4d029e00a80d680fb030c755815d00fa13340ab8eb080fb030c75580691c26057403e8e9703da3a9c07b81e71d32026403981ef1d621f0c150407d830a3abc07b80c31d5601cc053807d1d3e0b5c0348e13002a05ac0b2835b02da062438791230afa096412f8ea1000a179c04d8a450f4a03847568ea905ea04647594189830a3abc0618eab00d2384c0538d4b02aa488c754846b081a11820c2c15d01863aac0c28e9703de18820c2c0c302c71484755415d9d5e03dc0618eab00e6029c03e8e9f05ae01a47098d4b002a058c750815d1d52010423d8155109e1fac3878095001a179c8918ead1232291412c84c706b63014753835f1d2e14f4104415d82c63a8404d8eaf01ee030c7558073014e01f474f82d700d2384c6a58065081a05748d080951d5a131c60280e11d4e0bd475981850bce0e1c3f5846b091d061603e8e9f0bd61c720aec1631d42026c75780c31d5601cc053815d030a118c60280e108c23a9c17a8386830b01a47098065014e352c03e8e9f05ae))) (q (ReplayFast.packedGroup 6 0xbd207ec6ed0cfa12ac07e81fc8b3b0e344cd459387362b7a2c7c69b09e613d47d180c28b171a3c34c860283fb12ac0fe84a68b07098c1464573887a10cc002456f8af62ce22b5c57b13b500ae01581468243058409045678476091c01b449597da184c5f4446197de15ec533415782ae28ea152cf670bae3de2114cdcd2041081634786950d3645120cacdc9153d04ee34c868f0a9214cc232813b04523ad20c8c3c719b906361e390aa827704ec2998549091e152c2a2832702da11140ca8205092a1a94275818d0aee30e42c690950a2630bc6bc87d6831b04ec2bb813b0a8a1524299854b00e6118406c812d02da065424a8205099a037c2478327088a063484a861d12c5063627586a50b1a144c3eb87050fb6203c41884dd0c4618942b290170af2067c1528191040e063224ac48f0aee304c30e909518c908162328e950aee30cc30f861d197215ac65641959d0e123c23084cd15720c9c222819509d615dc10082050d56144c3eb90951af232c20cac57718d504ee24a85330a92118424784cd1572037c2328e950a9604ec6158567184e19dc34c868f0c060c5c13c82a5032915ae34c868f0ad5159e55c8c290c324254611413b8a661524230848f099a2ae42328e950a96151409d8c891572159c30f8c868acf1a64347861d0c06159c33b413b8a6615242478461099a2ae4039854b1d2a0364096849508ca15bc09d869b212a06a4839861d17b6316c5c683c7103104ee55c869b0ae606a465080df01b241cc09d82ab17c62e541e390490c4e40422b9c0d90d3606a4839813b17c62e541e3904a8adf32a42b7861f194d15be34c868f0c3a32542b5ccc51bc6180a24ac5330a92118424784cd0929159e64082731989158e69f8ca88277037c06c907307ad04b6096813b006d125655c854b0a6615242a29095092a158c2b38c610c3a316a2b3c587192a187465445639902187410041b1849a06c22afc6ab15e514f624e91768a73078437a44c38d2e130a29bc4bb1aa50d1631e8344842f1bbc10b41858d760612005c19300150a7618c829c844b08942ed417f863605fa294c03b1ebd149635d87e0896b1b0c25a45238d121a441608607099e1b2c8478e1d0085139e036913489cb0cfc84844c78c363e72261c4fd1e69130636890d889731aac80044b7803a1dd225ac6a10d5d12b619e8e58882f103420b4495982230b42c38c20890b21bc147448380b642b2231d151238633e4406445187b60f9c36c42ed85ca0bb2227cd512069112e0a0813109a910fe31b9066860718e421e90f51a9a1a5c2e58507158e373a075c43d227d038e07580e301d62d4c2a383031641038e0718b5488572e8c864441b89de14aa207c3b9063e082c201440982a20e3a1f9c2211e9d0fb60de82bc87a313a46be8102872b0ee43778fd2871f0f1c1968d2284730ee411c40eb8dde03ac59d857b071e0ee4525438f81d62cec2bb8b31070f18d47e94383872a03ca1bdc32d1a3503ae075854316a903ae07580e381c62d4a1b8c4d10cc10da60918f9a86cf0e4407943578b8e2e4a1a2c4351a9d0c8e135876886231ad42e38d711dc23ad2181c6151f2e2d32071ceed01c618647488b4481d71504590854316aa03ac84c861d168903ae18183070dda18d407583ef0cf903ae52586cb01d62c4c0d28b30861313cc0ac8fa4860f1bb42dc43038dda18d4339854316aa15fc31f85b316ad0c0621e83f285fb18ec1db83131ba90bee17d8cdf0c8e339217dc6430c8a336a17acce319d6190467441739f7e3e0c0b98e7a85e718e424e842f09590bc6047806501ca3582176c4c30be21d7a132c26510da3aea16fc15104110b7617b827085b70cb440742d98d42358a16ac23505a734c485742b590761fea158c0390c050a8e85186ef00190a7e17d829f07ad0a8630d861918ad0a7e158829f0eda0ee40ee811123c602642688569056a168c37882a30db21af4150869d06ce0b2e18f8402856b1db41dc81dd02224324158829f23c60264268882105f61bbc7ed86d906ce199415088a685630ee40ee82fb09a219841588635193d0ac6039807105f613441eb839312f2438c86042a389a24302150c4d51042013c3388104853f14dc3e1429b82b21744850801f028d09f637583b51fed09be21a8ff482bb13240ae426d80e6425a132c09f10da3d8c15a8f6c84c3027c158884884bb1fdc23042598c863e1a11cc39319f9089e14c8ef4843f0e5c13383d5141d08763158d110755085e1db86371fa506ee08881ba8413049c0bb874121490816661854b1449080669f8cc2800b001437d82010c3a185c66342018df6334c2e986fb201d07c631a8b8083cb13bc27990f8838744a47108ac508563c420dbc6ef02c506c63e290cc835310fc28341a1876a2f820cbc3b51286016c45e418d877e075a0c4c459030f09ac30241858b9a1174300416b866e0e3c8344163862e18dc33e415d881e4b5a0acc0330042051a0abcaaf024e2d620aac6d30dae0fea0a9c10322c9053e334866b2045047e2198554823b0ee40ee4119886612ba08bd0850b45040e346869b070503de14c8447200d03ce37883b915ed038e5a6861316a5035e194912081971a0c2dd843d17260d1428340c9824642ea061c3bd06ad03061e3832d015f054438540aba3fe0f1c0cf8b67104d029e14c8ff080fb) (q (ReplayFast.packedGroup 6 0x1e740558c228dfb15144fd80c10a5a305237dc52d183d1be614c82588deb0c4c4bf8d808de70c4c36ec6f1041e0032368c39b07751b1e11989548d6b1bc444046af90561ca234fcdd1184501c60388b768543310c1508c548d0f08bc154413d876a07c209dc13d027519ee27785288ce7279c8988afe8ce315e4614466f8af630da331ca6f0af630ba32fca510af62dd2328ca5f0af62f02326ca510af22dca324ca5f0af22efa312c0d305f2022c14541dba192076a311cac700ed18865af8ac31bde2c322ffcdcb0f3d16962d28b2480e70efc03945fb851a175c14445db851a0a2402985d78202022a068c0d1179516b60a1859c83cb1a5c0f245a5846a2b5a1f5c31f07d5163e2bd8a74803300642ed41cb8032072a2b3c0190bad120e00c84828a7700642c745358032159a096c0190259112e00c844a8607006418144d580321352294c0191fb1139e00c88ce8547006415144d980322f72220c0191145104e00c841280ef006403b4423803242da203c0191589083600c820c87d7006437c43a180323cca1aec0191dd5070e00c81c28663006486b432f803241d216fc01920e509fe00c8fa2844b006422041f580321eaa0d0c0190f8505ee00c90a281c300640704037803200da0a6c01920a904be403853482571e7442381d681bb0ee457840db862619b2036c39b076a0c4c122806c81a32f0c30c8bc880e718f405b82ce80e32dec30c8b7c80df02dc0ed406d87760a44841840280c70064801403b8746028a014c019027e04ba013c10f02c900963a48164803300641d28027004a0064298872c804f009400c8625003214ec3f889331aea0e8449c860d1261009628480190a86217a00cc0250032009c01486550bfd00a6012839b0bfd009e219802580320ee401480250de2083c36c80270076050c2d286548077009c00c8025041e37140958649113d009e1cd8d6502560e444618dc50bf60c4c443802900320ee401286f1004e1b62012cdc50bf60c4c014802507360e441f5812b110e359446180279bde19ea012cdc50bf60c840d0802510a6187c4224025825617ec00c802900e201b401283e508a234f40a18d17051900966e2801900e201bc036837f11861a9c0128f771fd239bc2d6835d02e2050c85c8d64804b01bc03885fb06422474464807300da00947bd8f691c563dfc17180f109b23492012c1a1119201bc038837f1186155428488350bf60c8448e807300da018c536814d06be394c7f780f109b241b41e188e28033006429688c90a5e197a00cc02701a201bc13f80710bf6006401281a10076051c16f8d3d07ca0dfc311817b064207d446b4027834200ec13f8019004a051c03685fb00e20c4c01386970a0e0894146402781a200ec2ff80270d1a17ec19080dd01b601cc03886610c16187c3098916804f00ec037827f00e217ec00c80250342051c16f8d3d07ca0dfc014832101ba036c03980270cc20d0434e86050d810b7e0d0803b05be05ea13fc1a1007605ec13f82df8a823c0213fc0d10722188c095803b02f607d42a088c283eb04ac19880d70bfe3592068c019004a068401d81470bf60c4c037885710f224f445b812701a207d41c88dc504de236c449866283eb068442b85fb00e201bc69e81f307ca0dfc16f88da81a317ec014827f1a2e0fbc69e403b8bf60c840398071073600ec3cd8a390d7203442fd839b076a00ec1ac807100e628e435c84e680770e6c2fd803b1256250c68384e70bf60c84068c9b70cde263201dc1a100320e6c06885fb062602e4039806f00da04ac0fa8857127a236c6e281511ef638ac75f803b0a521c4432684331ef2101c21141f58c4604ac3628815103a1e4438481f51186188443241f5834207d441c86211e0107d6095812307360ed4338832f03ea0cc62a0886a865f04ac0f9817702a2150448641f58de204ac09180631a160ff42a08505078220d448686511a3605442038331065e05dc0bc81f511dd19c64648505036215ec2fd832110ee186443844e7849a0c8427386730ce2139e307861913310686273813d034119ce190824d131117ee33985fb00e201b4145828f04660e4482846738bfe17ee038806d07360a3a0d0c1a1049a17ea101c6f1077226a20ffc1430ce5042e31a810a817b080c05e81fe8d0702540488f508cf718e4489467381861a6c28346718c262612337c60d133d19b61df80b70c7a0b42332c3bf0c7636ea2ffc52f0bfd197e2bd8d2c8c931924091812b0a5a24342a988e28cab050c1de86538a0e1a6c1aa465180de01b4431464980de01b40ce88b31e0118962a6853b02f518862a08e8a8bff15040bd45fb8276139e2a2853302f504ee1d188af034217ec34d86950d1e1a6419d85490a9617fc7d184e7027601c431046238d4a1a9c4624621851e181c300c321000917fe457869b1f4917f661b861b197d17ee1da813d073a42d443a45f98c7236c22fbc48b1c0917d601980250b3a1eac45841c1838220da2f9cd9b059117c6605861b1795127e61e8ccf1b8e33920e5c09901c1070624f81cb03823b22157c2af1dc5176e82a85068baf13fc27e80368b6f32bc636858719a916c62d881e703c207b47ca45b18b62077c0f48f568b6334a47a445ad91ee39ba1ddc3bb1015169625281dc884b10948798380834701b4027914e8007068c00142f585f6) (ReplayFast.packedGroup 6 0x83c09b83fd08062fdc1e083d5063e0cac070807d192213ac2c686a90b7643e422d90e283eb09ac30f80590d8603341dc83910de2083c1fe840307820f5418f80e1026e0a8460a807d1846163441341378772083c1c886f107fa0f5409b840282bf150402c4137863e038422b90fb0342061a03ec4c322e1016602c84f90a5e016403e8caf0c2632ac0418b3709f23e8435e826b019a3194352839119662f9c195905921720b4c40a81230466223c1468c81010a0b7c6a1405980b216b403e40838d7a04dc1de8337019a16742fa838d116209ac0fa83850a4a059202cc083168e01643398083198e1a8c36180050a9228a436288150faa31b45fb90bb02460e4466a85b710320eb41e085e907a2146428381710902121c739405984d6020c5a3807d072233545fb832b00b23b9c15882d3024631b411984ef0a5e176c2834059877209ac10384e7027207940eb81dd0a0e01642518f73019a06cc55c84d51156438a041c07d0b5a184c3618083000a1c345a18ccb06563b9c2bb8123111e3232041c3910106187c361826b02be062406882a1163a0cac77382d30aee048c1198c230bb6130c283418984d6149435e80cd0b2611640c486910d32173c01c8f091c3a363483e8085051a1364244415f84d60e44041861f00fa1b0c0af82a1056230520afc26b0722057c6388b2917a61a8485d82d30aee048c1198c5b051a13c434fc4870a0d057e7d080cd02be2cbc36584330d3d0ac635e82b082bf09ac35e839102be2fec158c5870b66209c31f83c105611a7e27884ad0a0e19465638131006d057e19586a51f4209ac35e83b9019a0e4436290b9102e048c3c389b504663d1c146808505be0e041c283e514aa075a041c07d0d86194410383930106057a2ecc6cb1c161dfa273c26b0d7a0ee4103839301121ac4146831309ce1a5c34885cf0efe2fcc09a81dc89cf0e4c04486b1061e09ac2ec415f8c3e1a7c2a48b1c810709ac35e80cd02be139c09a808303391a7e13586bd0d861ad4119828d01120a8434f8c148d6b1ad463882d317a51ad613586bd20b2205c3c389b517f61a7e40c83ad078218fc2c58aba8ce71b0c29780048ca31524002464d8906141a324c57b153d01f63248a9f0c262a6c135861f14de2a7454883911546190c1d68a7d0b2601f401c46498c9215ec657861319551926324857b09f119261c8826b0d7a03347d086210af62f9c6598b370656152450e81271dcd188619b8007070e043c1c245d98d7a180c87184570cc116d627290c48b2709ac78c44f9985e187c65743ad8b0e16ca1c3c27f12850d8627c85288597084c165413d85fe04f2149c57b186105fe1d186b4827b0f0436e412b8a76141a038c07101562df40958a750cde29d45e5832d18ae0f1c3568c410af230ac2a282170a5a280c56b8c1d02a204f459287711bd104f653a857918561b2c09e412b80e21bbc05583b9025630dc2bb8387185504ae03886ef01562df45e58c57078e31042c98b25189e0c8436e812b15ae37a414c8db8825718dc83380b70631030e8698214815702ac0388293018642bc40b88150f3a0d842da83c7130e0eb42bf84b9034a1a7c0bf813b13f20304608852d0af604aa2dacbc30ca219243658217027a18821b0d0af102a297c4c38361097229aa1b0c545138e03042968a6881870a4c03880ab14ee030c1b083c114ee1bbc2a2852d140a307c0a8832105b62c9c10481f307fe1b5c33e4361979a29dc19685450a5a281460f8d1b0f261e1c3ce8851075a2c9c0cf81a5185a135c2da900885b70ed48a9403b842200ea149c0ab0cbe01c40558b7f215e205c3c38a5116be1bbc32685450ce618d4456412b833e069426b8c20818715ec61c40ab80e204ac1dc8293215e205482d86fb0d8e0f1c05585d91bea030c25c817f878e42bc40b879d16320b4c6f787bf046605fc56740c3878e42bc40a905b1bea0cb43c886a106c2095c7a58817097218fc3f686a1184e16fc32382db018630922ecc32d215e20543c886a1078e0d8412b8f4b0c7e205c3f68c330b7e191c16d8c3101861bfc58d40c382861764119858b01851b1e1498bc317821b1c31082170aee2efa363c3b9178e42bc40b87ed028615dc5df84f10a0e10843638c968df71bbc1c3883e85272f346218b7f1872314435385bf0d8a205c3f682db05262c9c6f78ad90aee085c61642938772050c36385d881570f1c055412b80e21c2c1498545179a1c1c1e083b9140a083c2c98b270df60cb40a88d1b19fe1e4c091812a8e1701c45bf82938e0e0f04413857f21f505fe149817e8e0f0c8436e46ff8f0e1e746f489b51fe22b4411982930c6e0efc6ee45a5877e2012038c07118ae2df45e585a514ea15e4615857b186e15142968a03183a1bf60a8832d078e1bfc68d45a580e22f2c5be8c4118ae1c1c59285a500e22f2c5be832d0dfa315a383c3b91246050c29d839b1472141c1ac833b0672017c03b45a5985612e43c289b50466036c2d244b9878e416c6fb84b921551c160a88d228dff1e4c383879d097315fc25c83ac8dfb0f1c2bb8c370a5a151460e8a0302a2163438344b9833e135a1bdc3c709721e5c1bd407181a20a8403886fd0c321bfc61a90af130e15dc40b857f18521e748aa84d68dff151450080c10a5a306a37ec3c70dfa02ae6178819182a13bc85788170aee))))) (q (q (q (ReplayFast.packedGroup 6 0x187466a861f0c3a00ec5d29057102a2fdc82d83c71bea12e464843279752028a11fcfb50c3e187466a861d0c3e00ec5d286a70d8a205c3ce823e839f073c6b6432394ae15ec5cc42d9833e027c3b6423f8c3e187401d86c3093e2e9457380a717ed079613b82830709058e12485e480bf172402f40c98c12280202fc42f181100ee01d800b82c603240058437036214bc1f1805f0c26150459c857b0386292202fc03b001610dc0d881630192017c0e18a4c80bf15042bd8b3c801703240b1803b0d8624ac0c486bd04d63b4402f81e521fe260c218845b001615c470e87cf064506260c486131ddd06265918617169d03260b1803b047e03241f184b50759032601d843d047e032430f86130312305c25a8c4b0cba16cc2c68c2517ca048c85d8bc4831300ec11f80c90c3e058c1358ed103ca06242918ac10a0e08cc19381231dce358c3528c1e8017033435e85c704d63b440f290f90312260c2918821095a00cc010845b01c20064177922b00161ac211fc0c90c3e184c0b1803b00be14bc625843d0076368c7fa812304660b62064c03b047e058c0649047075b09bc2fc82331c1d08fe11f843d007508fe0648163047e185c6268c1b18aa191c85785b3102e15fc2c687f918522ae42458dde847f058c0649047047e13ac01d83ad154e116631c85f91fea04c422c40c98a5e00ec06486170d4610f40b184ef0a0e048c85d8bc8819300ec21e816309d6338435084ef01910eb6093824f9ac608cc7fa423f89d6058c2a7823f0a9228f451a8a2f1416191c1d685411441070e06686390bf204c40e1423f89d6153c0b18513007610f40b19047007603342a98233049e08fc6b18123003115c62a28e5e8aa703342f086970b92172c09685068a9f14bc0b185330a2728bc30b8a0089d7058c01d85c700be0f8c0f2904721f2062421882331c1e141a273c29922b6230431643e39da21af41358983099e387429180cd1a022aec1f144dd8de241921cbc3910626080a02fc6bf019a171c1358ed10b26260c292852308be41bc1cb84c300be1982261c24f047e00da02fc2ef1e46017c31243978d7e09ac4c1845f1da20e5c70e8a0e88af15fc67a43e38b8e1af44c1860308ae0f8a240c5c90b9605221f1c6bd1c3a00948af41898b8e1af406685df1e461b3c22184311d9a06221ecc3d907c5116687a80cd0bba1a5c348868b0c99058e0b183d18dda242a0fac1f50085058e0b183d1007510d60508de087a310d43198e9104de43bc6a7845921320f4222cc633095d0f4605c82c521c1058e1e881630d8600ec84c8633019a155421e85f91fea1774889805b0ae2101c6c681610d7e44244d5892903410f4601d863306db033487a843d0bf217742e5812c82c70c0401d4113a142044a09bc6ed02c503f637681370c6a37fc07e43358c3a35a216ac57b14f90656190819480773ed401d42d38772380a158c17d06fd0a8637781550ce908a62788b9082bf057c1c2417b8dde03340bd865901c1087e36584f10d3907d66c1829c832b1b5c8884189829a108a0c3c3b7059d057e19b836d02ca043c1aa4149828a167209bc6ed058d034637688b480bf017c78940838272188a03ec4f10bb101662bd8a6880770164339803a80b300ec35f80590c3a1b0c066826b07221494310807d0542034411486a1010642bc1698817102a08cc2ea85db12d1020e13580cd043e3cbc2c586b908be2084070407d8722062201dc03b03ea01f201dc0590c3201f430e82b1007609ac35e80590c32187436180cd072204dc15082290c4205241e88c288077020c02c8619208e1874361803b026e280489280d0829313ac35e81490b1a1a640c3403b872201f404181bf04d61af402c86190c3a056c01d854f09ce130c33841378a8201f2041c26b0d7a01f402c86190d8603341c8815f010606545268fa10c41020e0668083026e08a20afc0590c3201f40af839100b2186430e86c3019a04dc10182a101a20c4c16a8ad48563150460d415f8a82065203ec0590c32183c03e8cb50af60164307861900fa2a9c02c860f0c3201f4639815f1969032628380c917fd057e02c815f0b5a40c20afc0590c1e18642bb8c990d4a1b0c00284f122d22ffa03ec6c300fa155402c86190c3a01f461a86c304d6306c1508397056101f602c86190a9201f435e80cd04d63e840af8c6914421a941c8862117da449459e415f8af601f602c861904d6152403e839102be2a5c1588a80830f1a8435e90e30c06111431f8513066a13720afc3910d7a09ac0af863f0a463d2c1e08039864600e4012415f84d61af406681870c061a5c22584810a0d01f602c86191562016430c8083198231f45ad8c0d0aa6048c4478f8e80b30164296807d02bd07d63618541000901f622c8cd508b231b40fa8a290d7a1a9403e8a9f00b203342a0826b07222fdc8928b47066e18840a483d11921167609980368987130c8b944e7891e36b4302445988b2057a01dc3d5061e00ea26cc21307220c7c05144598c3e016422c85411829116635286bd0c3e01f402c86c3019a09ac1c881f50a820a8453780d113f6449458e83370c420f440a48c2287a31b2c261887283eb151402c41498b1a13ac1c0838507820524370415b867e056a03ec07d02bf1b0c0af800480fb07d466a8c6d0d4a0164066826b01062d1c1dc83910de2) (ReplayFast.packedGroup 6 0x28cc0a88bae866b3de42378f7a866318545134323988e3152185cd4708da39c2181c5a301bf037c1eb423f847e151c5558541060508fe09d823e831f063c682423f847e10bc24f43038af632ea175ce81197508fe6a2823e85cb39dc23e902e847f14c42a18a8b05ca08fc2bd8a5b139629fc37e8aac85cb2a5450f8b9d197a2fac63385790dfa321216ac65b18a10b3e3658d488593101c16f88a880af36bc248843d0c723f5425780570032090405c80d525ae4252039c66d00e60ba48a242a59bbe115c700411f823e2f92151c5bb1b650a861e38cd084a336bc21e824104a20062036c06d06a90a4e0a08131080d09fe6ac83310081098600a82490c762384164423f94ca15ec5f5422585d609c20a5cb93092212046d7406d8d3601b209fc14b027d07fe02f822482770ed409d41eb829607fa0d6c1eb035907e617f826083ef0b94552413b87360f8c09d40798286052c1cd807882cf24940b3833b1471069e1cd83bb028a0c4c0d3405d816a017425741c385a20b3c18582aa834f09140d38d9b11ea0914143804d011621a4069820482ef285c2bb8a2082bb1b2c68184f70a51049619b86bd071a09ac1c281611f3e09fa07ec043211e057429540d7849601741ac40798a7601e2060c14904fe0d6203ccfa5005101b619c814903520cba031c1511e4e346a023c39b076a1a6c27a84f300c5005e06b803b00da01e430c8017008e2c142a0852f170a416440b8e230f0e13c4219850702462d92023c06d0a8201b403c8017019a10cc07e861900760c8a00bc1f90606035c03c861900da07dc2198017143a27742bb8d730a1e284a00bc06d00f2186430980d7060607dc06084330d4e1b1440e8709102a1f5482d846b038615dc11f8151002e048c6b9817701c616ac7728b4a802f05442bb86a70a0e2f942748b2f191e25344a5851515ba145c47e8d730b0a17142e1844d008e049400b423f96520a8c62d41c38d4e1b1440a8b3712ce25ac6568c65065223f46b98047024a070a0fbc06d0a5e01b4066813f060601e430c80d703ee1a9c01d9057102a416c11f8a91153a2a8c129c6430abd08fe2bd8cad19660d1c39441f785aa319203dc3b90746081c03d41c38f22054468d836504320b8c0fb875d0b22170c27685a88363173422a842709fa3daa06bc06d060606c40e180d683f31524036407980da15247da806d007608fc0fc8bb1174a16fc297829300f22c243628817102a10cc4b48b6a83f301b4297806d08661a9c7da83030d8a207438488150faa1e4440b87f90f0e01e411f81f91ae623f4666812315ba2f942ea8f73195d07e67da86a700da11ac07189e1167a2d1c59585770c1e16fc0a88b3317ca048c0bb817903f216ac28c85150d0a346c1b282e3154a1cfc25d862880f30334036813f00f108fe22c807883ff050c0ff850704a608fa03cc079066a06c6036843703610306297806c80f301b42a08fb50076030452e89cd05422a7c19a839b00da033454b85770a5e10cc5468a8117ca13c40a88145124a04cc03c82a4818301b42a08fb5007603042bd8b9e81830d147da806d0af614bc6608c6901822fb21a2cfb50af6288203cc27f09aa01e2150c2a10c263fe219ac0d70607150403640d780da035c21b852f1d2218e484a84af148a12241a291e485432a9c3078a9e82ff0edc189817e81af01b401d82a10c3210cc2978303166e2e645488b8301ae152450e43038aee15ec5438a470546295a150cfb500da10cc297803b05260a8217cc57b15010a867da803b0d8a205c3c382a105f22e7c65c8b3d065216fc7b842f98aee15ec5468a5d149a0a8e5f281231ae50a863248cae85271a943538b86851717cc145424f89721e1209fc39b027d06261908291051e0e6417c82f70541058e40d8b8f06a904fe0a183bd0caa0d54095c43908520cba07ec14302550326319801080530324125823d005103261de87ef06b204fc1974029877a00a41978354815f034c06a820b07ae0a8a036cfb500da1b0c002842f066a00ec361807108b20cd403680af075a062412186a700761b0c038863906da035c06440af80da02bc19a8b1f0c1e2c7484c80af066a01b458f860f163a290c2bd8513163502be07e80cd06060cd405740fd81fa058c07e833500da04dc331860f052629c207ec0fd096a1a8c12740fd896a183c19a806d01fa198a25ac03b00da0cd425a84f916f112d65698b791bde30ea19ac06d0c3a185c19a81891686426430b8a490c3a2d0c289856e866b185c30f861d00da0cd466384b508b310f422c44b5866a01b430f8617154e00ec5d586a70c3a331c31c836d01ae28ba19ac3d1096a033418186170c3a01b419a8577191a0e5631a8394896b12d409b806d09d6058e31b816289d7185c30e8a9b0af60cd225ac4b509d6144e3768633087a22d425782c51e3913ae25a806d09d613e6353824f887a17e4091824e89d7185c01d8a590af62e6a25ac06d0c3a185c54d857b01fa0cd21d6ca710c2629ca121c03b16f2184c5bd423f84860532036c88300da02be01d80ab8d8602aa036c23f002a08fc1d68fb50c3e187401d8ba517721bc418984b500da2d1c19480d7153e1b741e0852d18da02bc66a44b58a8a28a211fc883047d0eb644183ac885f03340d8879b219a10c419c814887c7093448243ad9f6a187427c8fb50c3e)) (q (ReplayFast.packedGroup 6 0xaae2788be51012013a149c6970526141a102cd9b040a0aac01887628593110c21882c883b700740a081da85ab1bc42dc852d1fc9059e0b380370d361174295421181460dfc10881b50b2a0592004c3130011040608082d085630fb43c5429d8de23f4a13ec411049909c6254849b01c1093683d87fc80af2f5c02b424b82ca295427f804e848b19ac15b423f948215ec571423d8ace127427181d1095508962a08e3e82930524667418f831e2aba100cd151a6906e621c8be4835b0bfc74241a7821a06b20d1c919157242f429389a0832f18d408c418f8af632fa0b9cc7f147e05445dd416b946e28ec3218a3e82c729042bc8ae082bf44b409d405380a6022a0a4cbf905322ba209fc7f720fa3d4a09dc291044a0a32099ca3b146218345154125824a0c2a095c15118f5049630f861d1451030e4e7857b1445030665d858718f1028617a9044808f04ec02380518a8200a2023c39b008e01441228029076a0d5400381b90d3604ac28340478286011a034c2b10145011e09980470052151c0348079807638fa034c8010a7a0e1a023cfb500f2011a027cf050ad9011e02781250052151c3608133076a21d4028823d07360304214804701420d3c1da80c30d9a1a7420e8068824b04cc1da887500a208f41cd80c100521fc400b81b11c7d035e658857b1541028603c805110ea08f4125839b076a052402880290a5e151c43a8047069e0a0416280a10736035a050c455148a106436080a10d39035e2148273061e0a0419186c102e61074062869c8173126420f406d9a7e08042b1858118fd0146014813f00a101662bb8c9a80a30e6c845868f1082250c43a8051076a0d6434a8699067209c40d1405187360a441cd8943061e08fc8458339067621d401483b5018204ac22a8488809f14bc014c04f034e00a2027c6950d9a01b41da839b211a0d54140908306a100a61cd806d00b20ed402880291286001c0cb828104ee420c1b6816b0116249c0678125000900a6028804f027621d4014802100da0ed40af808b01a60c7c1eb80a280a3402403683b52106057c0c78358809f014403683b510ea4334126879b0d1e1a6419c81a30326420c027808b08620c7c3d785e280a3014403683b5048a0c4c368908308061b4c168819300990146036816304ee0a0402881b923ca01641da80b906aa1a6c347832f0a4a09f419380d701be062c295853d0b4109f6036828100a20ed40af808b21a6028a05cc05904fa02e435d8004817301b40b180510372016411e834f076a052420888ed0171058e03683b506b2420c14e828902c6028a14ec06d076a0d6402781010326022a13ec6b7108101b603c806d034f14b402c40d79232035c254406d8736031403640a18086100414e8273014101b602c8531076a1f640d3806d076a249c00241a780da250c0038059024a02740b9c22904d9052e1b881728173129c25486d30c7a0be4906406d82960164277813b07360ed443a806d0a3e36a409981a70172120c1a787f6817304ec1cd83b521160ce405c830f047d069e22e81a682970e6c1da887500da052c126827c82970ed41cd887500da052c13ec1cf00e109c629e826d802e38fa134cf7f20520d7c7f7423fa1160a3419c8270834f0d1c374833b067203020b9c6bb09aa182a06bc0d704d9059e6c88361006d057e8b78352828b0b540b940dd8d12037202cc079073604ec1da805904fa0c7c07f816706da155205cc28f0606121416e86f1071901661da81a70172250c845835903720ce40a28149085a02e414680590172422c2a183b506b2051434c89430de2069c0af83fb02c70bdc1eb415f8bc208fc03840b982be0b6c190824b034e0ed402c816701720a740f8415f82be069c0b1415f80b2150c1268005076a08f402c8653028a057c43a81490a06069c134828f061e0c8c24782f884d31bc41da827304d20f5c1fd430b9476186c515415f80b209342a1813b02be09ac002415f82be001202cc13b0aaa01643f88334847f0c2c17c41a78276069a02cc13b0aaa1b0c02c823e871b0854051430b891e073a16ac30b05a905261978148870b0e142f585ed20710e167f585e91fe50db61da839f0dd6100a1a9d08306b10cd66a28188831f0e7437783b50502063c1fd90b521a219da10ac0d304290c8e2e686051b5a107a0afc3b5066e1af41c083370d7a057a185c65d06450c0e14782dd07f5030e20180c307f50be672284a885cb11241e9846d07f10b2e172847f08f239c213ecca3011605141ac41678de20b2a0b1c3b50a0a42d40dc806c81ef113c18584711ced01b6282842d00d901662a180f70a863e5c160813b1a8a058c32e816700b2304a0b3c39f02ce3e0c181827d210a045c17c43038606037c17cd04508ce05de288903882c730d462a8a0116f6306c2048bc881ef03dc7cb82c102760e7c6a281671f2e0ed40b1827d210a119c420868f06a60d548b785050669058e7cb86eb073e04ec1da816701be119c420868f06a60d541258505066a2ea468240f781ee0be463440f782761bac1cf83b501ee09f464183fa81ef04ec0d38f97073e351487983b502c604ec0b3830301be135c23380f702ed0d1e34c85cd0b9e05260a4835481ef03dc0a88f6f1ef6111c1a340f796d62eac07b8abc868f4614576434596f218345bb433590fe0cd4320864318ee) (q (ReplayFast.packedGroup 6 0x1a7a00cc4870031008600e839100421af413586b106c20c4c146839d04a900861c8802500420c4c00e8039006200f40138087009e0f941908d450722039a043c32f051900f61c8802706fd00c6189839100620ee408783e505b100c61898391010e0f6c1f2828d03fa00f41c681b500620702043cd4507220dfc1258078804b00940108263003a021c0a08505026200dc1f584530911021e1898d45064201e401d80d7010e059a030d16313a90096010801d1a8a0e4401283db07ca24bc0878060804b008413983211a8a0e4401280a10205043e0eb8e1f22c902861c681b3070d009600e80210142351408f8391004a00f2050c30f072242142c4815280430e44010828e80731a341cf402180420de41b98263003a028401c8141026204fc57541038076020201cc3910072028401082110f3224bc6a28b8f071a039e01d859f00da244409940a180420e4401c82110f3224bc6a288b3007604ca030c11f007b43c401e40398042098c1c883e907ba00e4830806081030b042cf806d014101861b68290807300841ee837906e6098c00e839100720204030814d00321a7421485d08103098c1c8829100fa043a01cd0851ea60a44244850108520932010c391051e007401c83b70722099c0aa80a3004202040ea820505990206842815901ce2baa010c3910042054a01cc3910042040c13181c1052100861c880a302ca046c0be9164803b0e44097826b0072020418f808b003a00840b2896d21f1020601c8391025e04540ca826b042637c41c88203203a0cfc04082df028e3f5a109c6f1072224d435e836102ca007412a8f4680730e4409786bd022a1bc40ca826b04260fac01c896d0b7206be26881ae807304bc109803902ca0074097826b072204543788195126a0f6c25b85fa84270e443584195825e09ac01c81150722084c1f2901c825f04546a2812f0c020e443788403032a0012097c03907ba04546a281f1000900e61c8812f0d7a09ac01c412f9a8a180409742d986fe0a340fec4b702c904be08a86f10722254407984d91a8a0554002812f03f900961be8024822b35142aa403d8b3e22cc08a8e791f7a3eac01e8f42847f13342dc40b988b602e211dc6bf0475074e31d824905fa366c37a4121867e04820e2c6f1077203cc6f5837482c709c43788deb0c7210f477c911300ae0bd416082a90a0607140b18330838b29d45558aa914ce2a0c11f8a4082c70b0417a8163165a2b6c63c8c7517aa0a642e0832b1a2638640e28fb282c715e417a82c122260b740b1829d1722122c70c81d305b231245778c0119b60a64237901285b30b642238b251796313c19582991c0a142c31841d39f9607140e98fae82c732840b18c9b185608fc5f1437585ea008c12d433198ae31fc6719087088e405216ecc5315f231ec66f8c0b19ca08fe223823e85b32b5c30a8aee807f330c63586ab197e2cfc5718cbb17de0cac01f8e91196d00fe32185c1044e344c3fd8703033e1cbc41784e91b4e2d9c01f42898aee0a2216ac43705aa15dc2bd82d904962f9419882dd009e2a0a198c04f15510b76027857b15660bac11485870bed0b6622c8a8e85ab1af46808db504d6171c367909c851304b4615405f80be172c829412d8c7210f477c828905b9017e02f812d0bf10af62e3805f21f10a2624e84a684e3171c768826b21c6133c1f5826b0b8e1af4768852309ca438c2678f31098610342ee8e1d02a908fe14c901483b70cc44fd41c184aa1b54703410f84aa2fcc0ed409b8d7a043a016c159082d000e04b801b013600b404c8ee9112e09540e08f291e1a000c1d483e51e5907f61cd81fd061236f211ec78b0f0a06f46fb82bd05b2248211dc33f2215009601290a102c9047608e852f023e092c02742118da61b5c201412f8de2254426c8047025e03841f58267042200c400e8255051104be2cb849b025d052e10982d4810f0bac1cc823e809f10cc29784f1047a098c1bf83d5009e0aac0e8808704e1047627886cb158e155435f8355023a02dc039843b104608ec16f80b0823b1afc1ca804700fa00141aa86bf09e22b1c1ca86cb04d612b4143804d1752022c3b6811d0146034c0d9844b06ea052a0dcc14103710e7e34b869b0b6908f65f284f1158e04c401b849d047a138c1a784a8873b09ac35e801d010a10e4862828d0d36381a0b3cb590c1a2d42082c3b9040e04120a5c03702ce11740a5439b8c6a038470681fc873316fc11a84f117221184245832b05320d2c6c2438d89e2013a060c0c119d10e1e5f28555087210a42438583006d0db602d8254821f37c408790c4824313ec09043698136025c16640b1962a366c1c040618162091c0428439028201821b0c031067a098c86243358f0e1e7419a435f8a0a07721acc4331ab10d562cd83ea86a743541fe4351a17e022a059c141016502b625481d50a0d021e04380ac869f12947124347877204e416981d7094a387c283433b893612a209ac6890db1041609a80b2815b02b418f81048673083c183863510860c845cb86dd034202b414f42db87720e8c16d433582520da4490432f80b61eb40a3432784d61742191c1a51a4d0b8e1af82e282171b2c08540638d66018a185c0470efd0b8e1718462834f13140d3430387723f4a167c3bf059d0be6365880109e2108a16ecbe5025a155216dc2070805) (ReplayFast.packedGroup 6 0x3b401881e303f608dc3a780010e4e0b9c03d4031804a022426683a300d600f48144025874639bc04484cd0746027403584d1014a03d40b681bf03c643dc3a780251cf639d401888e8814b0e8c73b403185ce00c2044c3a3026501ee8218e7b08ea40e203ac01705e901ae03a806b040e0e8c18783211c863eec044810f0cd20dc47df407580d60e8c03d8075017e39ca03ac07b00ea025410383a30642022413d8281021e02944a985e7018e02f481290351fd63f840f184b301ea1a02063c0f9053d02961d180a5017f133441e83ea817b133409940a5a06a19a481c407b80ea01ac1d1816d037e0c3c1908371014a347c03d87bb0f7a193c87e80bd21ee078c0f080bf1cdd029622280a504f60e12052c5e91cf501ee190830f074601d41b8840b00d605b40df8d1f0f761ef432790fd014a02f487b81e1017e01ec71540bf8112043c334818b1f0502f673b904304f60a047f7894f1fc502960b6835b014a43dc73b904304f60bb47f740a586b6031c0f0825f014a022413d810f1fe619a47f740a59c560ddc729407f8342025c14f407b8a3a01ea03ac06b013a0e8c0b681bf063e0c8403a8f7d1cea40ec0f0808904f603d40fd810f1fda1d44066866905c640fc0d0902680eb01ac04e83a3031639d2035c09d040e0e8c0b681bf063e0c3c03a806b027e488c38a864f00fe07ec0f181df014a3ea481380990fba0684266903f0a3a40cc0fb807b06ee3fb2052c16d0746081c09f92230e2a193c0df807f017a169c0fd81e30e1e1c94891911700d60c4c052882d0a12167c2ab8536814b169c03a83a30a3a01ec1ad85a3099a40941bb90f31fd615f4803407f8746081c04e8fb902da0e8c103813f24461c448e081bf014a01fc05f84d107d6025c76b40bf840e0e8c7df407f837e05b41d18207027e488c38891c1014a01fc7db8ed7099a025c1f5407f82da488c3879117029901ee3e9807a80d70274103831300d602fc07680e501e23f3476e809707d613342688fc91f9e102c08387b72532124c313904d1f6101ae10383a300ea067404e816d037e0c7c911870f0e22445c8e0806b02c601fc04c81d107d606840a984cd1f7202940a68ed880ff058c035816d24461c448e0870f013a081c0df8313061e01fc14f8167031205f40b24189814a3b1a0bec15300ca079c47482e1054e029476a4167840e0e8c7dc407f82c601ac0b692230e321bdc387807f040e02740df831f012e0fac0d084b1099a059c7e68f991eb6137c0f3879482cf0c4c1d1820702da488c38c86f70e1e1c9488b830f1f6e3efc2058d1f0926190431384e1054e3ec20b1c16d24461c5432783a3037e07ec29c81df1e9a05b491187150c9e06fc29c806b0e2247043879117040e0e8c03a819d013a0c7c04c81d107d606842668f7d014a3b140a68ec280d705b491187150c9e1c448e0870f222e0e8c03a8207033a02740df831f061e03cc10684cd09a201ac2d881d102c614e40f180a51d81058e0a9816303da05960528eb682c73f0c7e0814d8816041a035c3a3061e0c7c0798207041a134426684b102da488c38a864f0e2247043878725222e01d40ce8065013a06fc0fd806b03a2054c0a68fc31f8223a42058d1f0c96124a0a9c0a51dbd053603282e705e223a476d406b82da488c38a864f037e07ec1d1830f063e03cc103820d09a2133425887190dee2bec032809d029a01ac3418f5d07ea3d820a6cfc51f8e19a4270406ba4461c5432781fb0e1e01fc8978afb1f6e3ee47c9806b0aea0f0c0d5413f81da03c47dd409d813a13241f5413381e62262097c017176d047e2968020821f043c00b8c52822b0a646dc8128821f043c2a58a00821f043c5e48543186a0cac62a8d450a622dec07f83c70e09043e0238b2281ff043c011c0ff182a269c011409b878e0872011c09b183e305c60d8645023e008c5668c190b822ef41958299043a0f1c6a28b708047047c08a809b182e307c60d864501fe3054097866500460b045de83831be60f1c5b8412f823e1bac07f8c15022a0b3c60885771825047e60d8c1d0136184c60b411594d2026c60b8c1b022a184c60e41158a86045208dc2990f9204a208ac57b182503fe04d8c1701fe183c60e40ff8136305c07f860d183503fe07f8235022903fe08d8bbd065626d43c2879101fd04560db8acc81ff026c60f8551074a0c846f68f451bf204540c48b7101fe0f04861901c82372ef4195809b183e154460b85bd0dae0edc56682350c1a26d460d878520b637dc2d484e91bda2e5c5b8863f078e47fc372819f0ac215fc2b68c10822b3d140cc8188821f011c58b41038a960082073c0a7078e2b92050c23306ad026e7cb80171839021e51f83c713ed01ae035809509764682042c43703d5020605b82f309e20944120865080f31bc412d404f846a0cac2df819f1c3e456c1a5879e807f275414c89f6807b11d48124039847e0972018c47f08e639f2016cf251c9605c47ae4027805a1192012c06500d639ca010c01d004a150421b913f0041009601d801d134e0e4400e811503a609c40e2816280433ed401d8d4507220b5401f401d8032150400e4019803a00840428391004a3e8413582df01360062012cfb5004a0e4400e80211a8a0064013804f00760e440404025872200740108d4500322e3c1c680788033021400c82630072)))) (q (q (ReplayFast.packedGroup 6 0x3c01e8bec801f018c37386330a6243d4188800e80c72f9c0318bef0c3a2f02031cf970142003e0078be702ca2fa2007c531001e018a050cbe917da125430a816317dd018e2a589ec807b151c5e0861517d1003e5e88547178218cc3738ded21ea2d8c1888be9088e011c588800f0f0a214422c8a62801f011c5888bd116c61e443ea806307820e945e88b6302a205b401e81690dd602845318117024e3d541fe80a302ee0edc5c78e4d001d028601e859f16c62f440a8816d02d23ddc5f883cf079a1bac1dc83fd0556168c1c684cd0992054c7bf8f7b1efa04b424685e7030238aa01ec6eb17a22d8c0a8816d20ba1acc2a38bc1007a298c428812704121e143c6817703e61e4438489250a0a0d940bc8d5f04ae11ec134403d97e22f4401e8bd90b1a05a47c0403d8496135c55c8f771f02123c36d803d0772132c1fd83fd05de0282096c6eb13da2d8c5e88be902a223c40bb812714c60ee40b483fb07fa35541f7812d06ba3e0c5f8864502ce2fb2096cf7717d23e045f886db0b1a059c7c18bd9025a41aa0bbc9ed16c62f440a881691e05059e3198be7002e2fbc0b2c61102c7151c5e04153877207341a94023964a315c01181290d5636da0a6c14d13ca2a6a0a6c6110c2a2a7a09fcacb04ca04ce5ea89f702a22db2096c4cb1571047e119823504de324a088cb35151e21445ca41078a92151c00b81070a8215242a380170222288c08ec577072a2862088c111002e15242a38859086604745158293181104762a485470a5e15040888433023a005c5068a23146e16fc51d8a3f02d61aac12988891056122c3fc9141007e096208ec0170a92151c2978a0d0a82288c2c38a3e8223005c2a48547020f150406140d18af62722066c0cd13c203444eb810713be220c30d89dc820f03444eb80cd0c2a2782068c0cd13c2151c08389e2819b0344088854713ae047c06640d1938a03442b540cd88d603444ec8635022211644ee80cd15e21434349859f158e11a45d4804d0981034608e80d0823f047429889e2823b1b0c088c01713c5041e30f86130c32275c4ef8e9113b903e60238b2481eb14cc18440f191f60b32076c2151ff61212073c3c106cd039602a811103a2051a066c01713c6039406689da81cb03942a689d681cb186c1e889e081a3150c4f140cd8af60ee44e240c78b82191c04d40bf913a141a04dc299065a026a05ec047028d02a60c9912c814b0e4413840a18416072a04ec0a111f9022614c864307560874390867f10661ca2042c2b710761dca040c66d07e610ea03fc4a309c501ae348904e80cb02dc1df863b1a810166377843e809f3004032806b0c760edc027809d1551013e671806b2132013c5d683c700ca01ac31d89a305f60b046f984dd196e020402c406b999201ac66d85bf009e2eb41968ce305ea1ab41e386df10561e743fc880f203e13a4245855d19364554271406b80ca0c6c03580d1196d01ae032821700b101960328aa90112011c5a8806515522bbc0278bad19b630042a28a3110a21e146fb80a719c5019603f808515de01ac3c28df7010a2bbc66d8065180101ae0358cc9009e37a45d64085996e15dc64d839515de013c5d68cdb1802338c17a86ad01cd013e4d1804f010a1bbc3788cb70aee326c2a48533025a0012042c04f010a08e40548cb702720b4c0528058815302140278393040e0ee4201800121f5013e02780a9017a2bbc67180bf196e300404285ad16a204a43c58703077215dc64d86cb072a336c12d8cdf0df2332205fccb7180202142d68b5102521e146fb905b0f161c0c3778ce30aee326c66d82f50532139c2bf8994817b02a465b8085134615dc64d808107220472054c0850b5a2d4402786f1041e336c0548aef01630e4449a40a9810a300409490a700c9013e0278cb700b2048c5f28085072a15ca052cce307822f943658cb7010a30040038b510772268c25287b303ae067c0d9892122661c844198cdd18ea0b2466480b72059013e09180850772083c0eb90e7000e2d4460080b715de336c035804f199102160238084813f0b04806409d8af615e465b829d193502160428b5080d3366c19b80070716250c1108d7f01622c5435f8068810b2aa40428a310a8a02262bd8cb6810b2aa41a189a302da15ec2bc8cb719361b2c08f407f808e2d4203dd227105101ae0358b51010a00a2035c3b919b6300414c8639053a326c67180650f421c8438188330672337c17a8b070ab22652032c32b0532456c1d5819f07821b74079820f0772075c142812303b2027c17f86f10de62bbc0328cc9046a0ac41a6406584b6300414b911f07520f2201ed04502ee3e0a018cb3d0c1a2cda012c01f1ba500061d1820700d6000405f803d07720194012803107f90196032847708e6392a032cfc908fe3922018c6eb064201ac23580cd017e00f41408e6d006207fc002403d840e0c7c03f84d10111000641e800109a20faa000c321074601ac103846b000202fc736883d05020ee401881ff004a0ff43758004804b081c01280310772064c0ee83e7219615a41a79064806301ac23580bf1cda0c8401281b3006218e429f800480630e8c13d8025036600c407985330b3d00c61dc83e7026a056c8d14025840e0ee405440018746081c00080c5068e1142000c3a300d605b40df808909621334268802500ca) (q (ReplayFast.packedGroup 6 0x64449b402b8dd600aa039c095012600544c0897112e63444583406f8a9614c4365808d00410156365808d00aa26f44ba890100de23640238531020501be0488093065a0f1c1d9872110663374298893a80ab0e9402a405b8d96025404989c100b621ec02388b9135a241c4b987a10e062c1c47f89b90192263a033c0471171016e2bd897a8083023c04988a1087a263a015c84b0606010200dc01b005501661ea80e080ab1fc46f6916d06421bbc069867d1bf6055406f8412809718d433c40418af6218201ac00b164900ce1db803300de14146ac40338a6200cc0a1813102820264299852f002613bc02080350d76135402585d7018a1ba41a0822300e5012e1db8013006607440e68041014608440784035808200d401981410a66004c29783b70096175c13080048097010401a8033039a14cc00990db0a5e0154025804105950156160814500c5012e282803280830c4c21d8013006607443e38313028607340988099076e23ec1ff86d31b02007c29a8275050614942978013068201c486480af0a0a073a01ac0330262085c86440339fae00ca016c201005900ce18984ef158e02dc31e8099076e007c01b81b308763704020401fa2ce0b42009c52f0a66007c0758531002600cc01a8059000900d63668391016245bc0624033802614cc014852d00661b341c880b11ff60312019c533003e03ac02d86bf09de22a413e829b1b45004e00f824704d6016c00986bf0c7a00cc0b0823b07b20e22019c0130c7a016c6c3867a8027007c29984ef1c12004c01a802f0066012c0628275003e14cc00985250069012e13b83a0806b13bc02580550a5a00d202ac6cb0d221afc06a8ca3018a181c1b5836f01f9012e34886bf09de14b4283803501aa44b406282750c0d00d636586910d7e431c2d092a30835004e00986cb003e016c35f835b09de1424222845d08be423c86380350a5a141c2d091e30a421cc40f29147063a125c0628469052e0dac25e810d03ea0f146c182c307c236841e591b9060900d600f90c70d96423c222801300b61afc1ad85090a5a1684282852103ca0c7424b830d018a11a4084809506d607bc25e81f5078a360c1618da1079644ec182401f8a6614bc277801f0a0e00d413583910bb500d600f84ef035203ac29883b70169007e31e8035003e0edc02a81c2806b03ac02d86bf09de00d4454804b00ce08ac1934067817a1afc02d8389006a22a41ec896c809700d402d86bf11aa1414023914102b100d605e83b702021414296835b0a120e9c1e9831d0096019c07a8035080a070c9048731052e240c08687370b22086410d83c51b360f2207ac0c50d9613bc07a815d20ee0a54021415d818a1b2c35f84ef0a56226c847804323b60dac6c183ca81eb0c7406286cb0d7e0d6c28485e701ea14ac847804306d6478c1e28d83052e08641e582d7136103d636586910d7e146c83b804306d647b430540bd817a050428e80f502b902d605a800482bb0edc08080b70d7e0edc277818705a20ba4875914503b20fc406240f582820584075805b0d7e13bc365821f02ba134c26b8dd9119608bc0c340bd80ba058405e40b58c6e0c5c080828a80b70cdc19e833f01ea02d431e911b00b614cc6d18037028e10548a040b58a6603d405a833f067a0cdc34c863d2236016c6d18037028e2d842d2849d1b3103d607a85050c7a3f5c6c382de81eb0cf402d40b5867a03d402dc3b709de18f405a81a900b6070a07ac695076e03d48304171867a0cfc0c2803681eb1b4c1db80f505be0fdc1b440f5866e03d419e833f04fd0406026810101150496092806281a7034c06a832520e105b63068611021d059e12a839106c101fe278807f17c905967ac8e4702e23c7a08bc0c7022e27bc2a3806302ca27c430a89a713e9059608b888313dd045e063811700c618447cb89f0822f151c063c01713ed018e4ff816500c63e5c08b8d4513fa274c4f380c71409018e0b280a100c63e5c0db89fd0c1a043a031c9d3008e03340508a0502ce043c03189ea82cf28140b28f9713fa37b44f380c7818e27aa0b2c0171405058e09480cc82a73a4415e40b98b9a02e2074c49104a1017e248805e819f005c5ac40af8d96068a055c0cf015d002e05080ab1a8a002c01d80e908b229d2074c923068615e4615852d0a8a1b2c010400b8016313c5e58c57186e03a409181290f161e142bb870320b630ac44184f1054a013a074c00b124630dc2d7828881570284055810f08b2375c32f40ab81421164055866716fa220c12140ab8a86197a050c0ab16ee03a4050412d8a8a0072074c0ab1a8a2dda055c35b015631040748c4317860f1c1ad80ab188200a458e8329188614c407f87050a9627ea074c543185d028601d8c4080630e444a84015802a2cf40db80a0802b005c59f8031014200540748b38822f0c4c17e824911cd00c633380311f2e2ce2050c017167e3e5c59c80a1167a03a600b8b3f0c2a151c58d40a181422ce400b8f97167d028601e80e3002e2cfc55a8ded1606031c5a0409d878e0222024c2350b7e0cac14c89b513e61c7c3c58785009206f43818df711420adc315862f0f7e03a40e382e7097e07a48d940638df208d415a403d801e005c2a38bee801f003c5f78063178200f45b1809d0c2e2fa204ec047013a2c4201ec00f00762fba007c0631106) (ReplayFast.packedGroup 6 0x2a3c0238b3517c638fc6eb8c93046a26d43c58785037a37dc030402780ba38fc2a0800b0cce2584023800f1942190c01380a50115009e1c88667058214b46f385450041003e0078017004e08940054027804e005c007806f0117186c649406f804e005c0078047172a01bc00381110f0a416c441804f00ba0a845f1406f802e003c0378545191101be00b800f1c65009e0078027002e3292013c01707a238fc007c5430a9614c4013800f00b9009e0378c58801f011c0078027160203340a8838f161d009e007859f0116009c0938a5308122982013c5470b0e002c0238f97074a28542238027206d022e06885870d56151c005857b14a6054485287850faa1464223808a801f151c0238015150a2e2c508832910a21e143c8802b001d022e7cb8a8880f7185430f804e80e303bc03d8cf080c7303c6058643180d00ae35583c71021002e0058543005500d60238020805700ac0058f97006a30c45bc8c4b001601c407f854b00c610245e240718a62002a01ac035014201967da816c806b002c01a88850d16433a01acfb5021e002c7cb80350c7202843068c44806b00d403286390141019601585d300ca022c1a240658c7a0194333808b02da01c2045cf97001501c61968c4b013a2b4a032c00b1f2e3ed431c80a102da2f1201acfb5021d00ae6a2800a804725bc015400b802e2f2c014800b14ea15e42bd8c2b186e14b462b80ff0046174c2a280630dfa00d2011c00b14ea15e46158c5709e200a45928bcb0116043c0118ad7014208d439587fb0129008e5e5808b021e313c0148b2500ca30dc378800b14ea315c321809900e2004c018817f0782018c0938022813301940358c3680cb163c005cbcb0116043c0148b250656019456b80990ba6313c005809d18ad026656b808b021e028462b8235136a1e2c38180958df2313a032c095186e00a44918577185600cc365806512de0064038409580522c945e5820f0de2022c627809518ae02640588ad681330cac08780e7011102566278029164a2f2c107808b021e0ee45be8c570d5a0f1c19a86ae811702546159103011604dc56b408b808e0254615809906b6027c3778b25055a025461580a1046a15dc2bc8c3714ea151410783b90c6a02cc0f88135029614b40458167074d027e2e98034813301c46eb9102812b03e41ca8a75012a375c337409594ea01c41a186cb124615ec61b852d0259024e63d860d18dd016e424805b055e3bca048c28105060842047c3b908561db2046c57b0029011600082da801b0ee400683fd008a0faa043c0d90b4500be2e380a5005e43e203cc6391ff901ce459819d000d012e18381a1009501be2bd8a7880c3328414c915b03920aea02ec017195201742a38c2c80bb017400b8ca880bb3e5c7da8c9d0c2a329a02dc84903f20acc7ef4057825604ba015c047005501062bc8aaa807f1ab466c4007807e001c511811d008100fe01f8107024900fe0b58a3b147e28dc02380cd10b210f40208065052627545c98117007e43741958089010e27a44418391013d01060618007800e010451b8047019a215402b80db13aa0184515805b00b90186020805707721bc412d86911725017602380cd0082015c06d89d5146e01841a68117007e1e2c3c2832b037a37dc15b813d0755015e06389cf008228dc02380cd00ba275401f8a3f00ae1e2c3c281bd0e0637dc787915b009e07241ab88a11455015e02b804702c5017631e83b700ae273c02086f10a8241847e9910f14320694697829700ba040202bc9cf00821bc451b8047019a21540918057020e28ac08b804913aa0edc31e906320c23f4c0d48a1902020c8a033c0b721cd010602083d114750156122811a8083010433380548093001c024405b8092045a020c23300b6019c3c58785037a37dc0638041008e03341958a3713aa00fc15b915b21be0aec17f83c1038e1b744e740678466011c03380cc80b708cc02380cd1b3a016c035c3b700d601e202dc0c713aa1fec51b8dd71476089c02d4067936a045a02dc883009d01562a0812480a31b5c252835e8083048c0744007802e001a015c0130039001e015854300aa22544d6802b000e263c0378091012a023c04980511172241c8ad87a1037a1c0c02082bb054618ba02ac06f00aa21ec01583b7053a15e44af400780de26b447f87ff0e42016c44a8007120d016e02d806680df26b401586f10d9e1b5c02388b920c2096c44a805b131d001e1db805500561bc4048808f012625cc1d783b111720f0419688dd053a0e2c3f1800703760fec16282bf1d9501564d68047117201544c788ff0ffe1c844b9890680ab019444a89ad00aa0f040158095011e024c02388b900b6263c6eb89b900de1dbc15c82ff04060e4446e852d127e1acc6bb89c080df00ac02d898f1bae26e404a80930e022c1c4e0405b811e024c426405580561b741898895138200ac36e82ff012a023c049832113720ae43b78701160e26b2015c0550056011c2bb88a50122024c475897313e61e7c3d082330f121c0c09481231b5e255c47f894c80ab00ac4bd8047128e14c44968091012a005401e89730f461c4c2b289808057016c02380550056151c47286151f2e1c72015c05500de01cc01589730f421c8441987030f3e1e2404a80930a6213c404689b311fe18bc0658992811b02540498b0711a6))) (q (ReplayFast.packedGroup 6 0x15e00b8b6c8087005c4844041802e2aca010c0170086003c01080408087010c010c07f0041010e00b82eb004200c636581828043005c67489af15ea301c02380e30086000411a8021006226d43c28057001e1b2c29684b9025a2eca02bc01700420102018c01705d5008600b802119ca1bbc0188cbb0c6a0172018c01700620084672804701c62bd40218001046a301c4d7820f136a44cc11e819f05fe1b7410786ef213e012a018c017004233941dc83c11fa2015a010c017008e2bd40218001135e00c41e080570c1a013c35e839104d603cc1c0905f141232ec34a833d0aee01ac343800f158e020c010835500b500c600b8043000218340278017008e038c57a8043000208d460389af0062083c1038cbb00de2ecc899839104d601b42bb819f09de08ec0078ac709c6135424e82f88063005c1dc804701c62bd40218001046a301c4d78031197601bc5d986bd072209ac4da91330aee08f40cf800f05fe075c26b909f0146112c0d7805880df005c65d804701c62bd40218001046a301c6748577001e093c4da4031802e0ee40df804701c62bd40218001046a301c1958ce90b4e1bc419a89b522661e4c4158785047a37dc17f820305b60e440038bb30062156c855404388b2010a02ec30300b9010e02180170a8a0baa021c0171556301c02380e3065633a44d78007024e0d243c2857905d6003c29686cb097200845d9402b802e2be457a864315f9008e00b8b5d00de033a00fc4f1001d00260048022803b134c007401989ae003a004c0db0d9a1b3c1dc8019050209dc1b4828307f6103c00480bb0825006606286cb0032010c847800d0016007425182e4803b0c4c1dc80430d961b3c00f82cd1b8211046ac40198d960f8405b808e80032fe466b8001003201f45d383c7041e0ee4038832b066a1e4c2a28007005614b4637401980e20d0c00c8bf91542001c09381290f0a000466b89910af2003c365852d097200745d340198a8a000672780d7008e1b2c1dc87d919ae01fc0428149199e00640458ba70726081c5fc8b49065632c45748cd30c8602241e080a300020c3c826900b201a36b403c408b80fe2fe45a4832b15d20244377808a812301fc5fc8b4906562ba418186350117333c04e8cd2810b01fc57483b90d9601f466b8ba7008e2d2419481f119a6333c04e8bf880ff019c034c96f00d100665fc84f115d21b2c5a4899106560e545638cd3010a335c6678089078200641c886bf0b3601ac34383eb00b7016c05191fd01f601fa042c395174e334c5a4832b15d2335c04e8cce810300342aa407d872e1bc41dc807d09ba04d40a483910d2a10946df407d8d9e0ee403e81f119a501f60238ae91692333c5fc832b0722335c07983c1011101e62bf8587104a31ba038c047169101a6006806880af2ecc60383c719d100fe0a6800a80770184006c5470a82041c01d852f001a003c00b8577007a2e84635837b198500362a0843317ca14bc0068b8f071900362198d59002e024c0cf854100fa041c2198be5028601e47488123007614bc00680c1006e42a4040808b0c8600fa01bcceb010a303a006c43317ca050c2a0852f01261524072833b0b4607340cf807d020e20040dc8079036204c401b844b1d22048c01d8169001a468c1eb90d111f60bdc301868f023208c4048807100ae04cc0b9814f007e022a038ce351f163e140388f74801b024c219854917ca050c072833b039a369400640938a8214bc1c6408b957e2ecc5d38055161502165ae8cd715fa0154674408199d604bc65f840918f501f62a0843317ca14bc2a4819701020e3203cc43317ca15042978549008e022c03c84590a5e00ec3608107008e10cc5f281230a8215240b484f110021b2c0cb809500fa1a1c1c68da50952067c0e6849b07d600341e08017009e04fc04980850dfa22ec5ae409586b201e629784330a9200ec360804717ca009427886cb00f2044c14d83410d3901e629784330a92150403c804717ca022e072838c810b2edc3068ba68103011c072403b80761524040852f0a8e10cc88d854100db011c1c880210d96167c0368de48103011c04085490a5e1b3c400802080ab16fc094878b037a08d402a4081802e151c00780470a821b3c297857712fa1524010406b9c120c2a028c4dd041e0142034c0330aa9019e10786f100ce449c8f185a480bb15dc007c069001d009e07b800a801f009c0078459010a009c298854b00ba0204035800b098e009a042c0dd11090206640808117b62e34509840918b502066a2802680df190c071406b8a8e009a034c543004f005c01340318d5a0f1c0c6802b23fe1b7c0d38362804f003c0138ca500624264649403180ba2f8c0188b95004e329400786ef194216fc0348ae1013618fc1634069863602048a64031804e329431a800f07721bbc36c806915c202dc18d8319006101a60078027194a0ee465086ef0c6a1b645f1895d053201ac59a8069071636fa035c5bf0dde08d40248085035a046a013c027192610f400780271926258414980271812324a030c61b0015009e02e861b008e002c59a802715c2047c5f18ca1056a1be2013c61b00160d64007c061004e00ec00740619a8a003a013cfb51c7e009c0bf8ca51c7e1bc401383b7008e003c31e806b19261b64348860d00260c242a090f9009d009e0138ca515c2) (q (ReplayFast.packedGroup 6 0x3ed40008005087a152c2a38f97001228a40328a2e801301840ed40058002000c2a380290a9635141d28f97110a1a3434580050012002c10880a30bba141c869832f004a057a005c001110a1a342a3854b063e002c896850680170004442868d0a0e000400583db110a35140028689074a3e5c00185470052152c37580250276096c197400b8002002400288850d161a347cb83a51a8a000c2a380290a961bac1fe86d70a0e1774012832f0275002600080030a96150c64180010a96000c2a18215110a1a347cb83a51a8a151c18a8484800b00047cb83a51a8a000c2a585430dd60c4c0768934800700041d280011a8a000c1dc85470a96001c37586c90fe21a34283814100460d4c0568a45004d000e00083a50002151c3f8854b0dd6103c0298007205600140078002800b003c739400380fe40d2000c00300023ed42bb8071002e0052000c00d0062007c0038e5f0842011c00480051f6a10f40008021002e01bc02c807d025e02bc005400980d200c2002c0090c7a3ed40028089002500167da8009001a001c002801b00020e44367802b006a011c00c803d0022008200cc007007600bc2bf805b003a006400f84a1017d00be3698031008a4102015c0070116219c04780870076410200dce91005d00260028fb51b0e02946c3801b001200c200dcd8700270e44002826b0d7a001c0098031077201b408282070272056c7eb81d700ee0b7c70f90cb20f63842002cfb50006006c2a4805f0009006e0038080802b15e40414011802a024403c804900a9003e03d809f1ced001e0158531003600340278007001e18d400880ab0cae05ea015c531003600ac2778001001a018402380af019e1cac3cf807d000e04bc037809b014e0082015c52d0a62006c000800d013a018401980b480071514001401b88b2003a003c531000d004e212822d0551001e0098007028200c2003c013000e110c6d14013800e16bc00981310061004e2998007008e11640a340078a620e44018801b0a5e0ee400381410a66008c06287d90025008e05483510da6103a009c031004617bc00d852f000e1afc00984ef018a01ac02784ef028204c4062802a804700c429784ef000e004c0a086bf17520e44062806b0a5e05045d480228057112c294826b084605c414380b9231d008e146826b009d006e28280078a623ed4003400f8a6200c2003c007000214bc03040078a5a13bc0448071000e048429780310aee2b1c03b800f095a013a003c19f002601f400084ef008e033c057872b0f3e01648ad80208007025487d8039072215fc00180470a86001c37880950772019c36e802107820a543ec825b000200dc00d802b00460454031401b80423e4437180b110561e1c00d40398006150c10180308037015c1a4400380821bc401c83e507be000c42183eb0b72010c8d184c904d610d401a400380720c3c1eb803907be0f9402080470a8609ac001823b036a010c04b80930036207a021c6f107d616642dc400380821af4135803907ca0c4c2a18047000e1bc40a9800307d616e401a8691035d000e02180930036000a01cc543007201042a1804b07d61344266803101e609e4302404b908600c2020c0410a860c8416080750c72150c02584dd0061012e348819b1bcd01062a1805c807343ec018402d805a3cec8158f3d013e3d02016c0411e81002e2ff80a6800f001c09180950de2083c2a0800b10860c841c886dd0156012a003c1230a86001c2a080310017150c29690e7041e0ee42a2804d03ae2954039400781420e8c2968007072205a2003c6f102460e8c2a180070a8214b402885070d1a1a4c34d8039013200b40598165010a002c72440b382ea05bc716800b1c5d02662a0812300a2141c34b83a30a86011c141804d21ce02642f080610001014609183a30a861504028804d21ce00c2028c3a30a86001c04a8051066605bc18e40a1841e02562a1803080bb0034027c04f00ca000202dc09500b6160402e401d803e0072005c46d0015027e239800a810b11ec005407f88fe002a03dc4770015010623c800a8077136c005400f8d96003a00bc00d002e002a018c0310142010401d8000808300c40208dd700fd00c601880b300820f442bc800f10021b2c04f800700f600ec02c808500de1bf401a812e813f1514020407f813e01fa059c883000101ee296804080630034005804f0062184400040318062013c0208dd7013e10f403e805900fe15e40078be500ea008409185c1008e046c06740318062003c2bc807b01433ed403f407b801a01ec00540318062010204fc00d013e002a020c00d001602dc02080b3013f220c03d4041816e09b401084f1179e048c0208301013e08a4027848b1bbe1fec3c4810b0252028205bc00100763ed405940b58af601fa02bc32b0652015a020c05b0af6010200bc61b08b2000600b8000806f005c01b406d802e01b2031c01700c501ce00b8072800f005c00340b3802e063a027c017009d02c600b8ab68007005c00140af802e3ffa050c017149d027e00b8460813b005c2fe409b802e17c204cc01702ad025600b8e408127005c43e4091802e25da047c01712f9022e00b89408113005c4dd4085802e31ea041c017153101fe00b8aae80fb005c57c4079802e2b8a038c017197d01be00b8cea80bb005c63f405b802e330a02cc0171815) (ReplayFast.packedGroup 1 0x41d28005087a00240008fb50a8e00a47cb80050a0a000c2a18007005a00fc093808c8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41095 : (runProg 6 (evenMask 217) (s41095,get4 s41095 0) p41095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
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
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h96 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s41095 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,Z7636,(R u1 Z4 1)⟩,⟨(R Z783 u32 32),Z4846,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1657 96),(R Z5579 u93 93),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2660 u116 116),(R Z6636 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u84 Z179 84),Z4192,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z5026,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1846 108),Z5817,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2945 57),(R Z6851 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4411 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5319,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5996,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3326,Z7041,Z3326,Z3326⟩⟩,⟨⟨Z575,(R Z4671 u127 127),Z575,Z575⟩,⟨Z1389,Z5473,Z1389,Z1389⟩,⟨Z2402,Z6300,Z2402,Z2402⟩,⟨Z3550,(R Z7254 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7713 u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4886,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6741,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z259,Z4267,Z259,Z259⟩,⟨Z1049,Z5045,Z1049,Z1049⟩,⟨(R u102 Z1956 102),(R Z5833 u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4506,Z436,Z436⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5359 u117 117),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u108 Z2224 108),Z6068,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3378,Z7075,Z3378,Z3378⟩⟩,⟨⟨Z602,Z4703,Z602,Z602⟩,⟨(R u84 Z1435 84),Z5492,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6380,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3594,Z7332,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3992,(R (R Z7760 u28 28) u104 104),(R u1 Z39 1)⟩,⟨Z897,Z4935,Z897,Z897⟩,⟨(R u102 Z1757 102),Z5696,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2826,Z6781,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z309 7),(R Z4316 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R Z5221 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5851 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),Z6908,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z484 106),Z4616,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1282 u93 93),(R Z5402 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6148,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3433,(R (R Z7132 u28 28) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z653,(R Z4731 u127 127),Z653,Z653⟩,⟨Z1553,(R Z5525 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7454,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,Z4059,Z87,Z87⟩,⟨Z943,(R Z4971 u93 93),Z943,Z943⟩,⟨Z1813,Z5794,Z1813,Z1813⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6819 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4366 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1145 7),Z5290,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u38 38),(R Z5867 u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6947,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4644,Z535,Z535⟩,⟨(R Z1363 u28 28),(R Z5423 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6224,Z2308,Z2308⟩,⟨Z3503,Z7201,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),Z4796,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1638 96),(R Z5563 u93 93),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6548 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3752,(R Z7524 u28 28),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R Z7646 u28 28),(R u1 Z10 1)⟩,⟨Z797,Z4869,Z797,Z797⟩,⟨(R u1 Z1666 1),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),Z6664,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u84 Z187 84),Z4220,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5031,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5821,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2954 121),Z6863,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5324,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2189,(R Z6012 u104 104),Z2189,Z2189⟩,⟨Z3337,Z7050,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z579 108),Z4682,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1393,(R Z5480 u127 127),Z1393,Z1393⟩,⟨Z2408,Z6316,Z2408,Z2408⟩,⟨Z3566,Z7275,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R (R Z7736 u28 28) u104 104),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4891,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1740 106),Z5684,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6752,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z271 u38 38),Z4288,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5049,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5837 u127 127),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z461,Z4592,Z461,Z461⟩,⟨(R u57 Z1239 57),Z5384,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6092,Z2233,Z2233⟩,⟨Z3385,Z7083,Z3385,Z3385⟩⟩,⟨⟨Z618,(R Z4709 u117 117),Z618,Z618⟩,⟨Z1461,(R Z5499 u117 117),Z1461,Z1461⟩,⟨(R u46 Z2456 46),Z6404,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3610,(R Z7356 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,Z7784,(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z4947,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1779,Z5700,Z1779,Z1779⟩,⟨Z2837,Z6786,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1124,(R (R Z5231 u93 93) u117 117),Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z5855,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6918,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z493,Z4624,Z493,Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5406,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6172,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3445,Z7173,Z3445,Z3445⟩⟩,⟨⟨(R u46 Z661 46),Z4743,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1568,(R Z5529 u93 93),Z1568,Z1568⟩,⟨(R u121 Z2541 121),(R Z6476 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,(R Z7469 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z4993,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1817,Z5799,Z1817,Z1817⟩,⟨(R u52 Z2884 52),Z6826,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4390 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z5871 u117 117) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3302 126),(R Z6972 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4650,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1369,(R (R Z5427 u93 93) u117 117),Z1369,Z1369⟩,⟨Z2334,Z6244,Z2334,Z2334⟩,⟨Z3519,(R Z7217 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z4811,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1642 96),(R Z5567 u93 93),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u52 Z2619 52),Z6572,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3762,(R Z7588 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7657,(R u1 Z15 1)⟩,⟨(R u96 Z803 96),Z4876,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1694 65),Z5672,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2669 52),Z6708,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5036,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1893 u38 38),Z5825,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2958 121),(R Z6869 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4486,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),(R Z5333 u93 93),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2207,Z6036,Z2207,Z2207⟩,⟨Z3352,Z7057,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z585 108),Z4688,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5484 u117 117),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2425,Z6340,Z2425,Z2425⟩,⟨Z3572,Z7296,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7747 u28 28),(R u65 Z31 65)⟩,⟨Z859,Z4896,Z859,Z859⟩,⟨(R u106 Z1746 106),Z5688,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2745 u61 61),Z6758,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z290,(R Z4298 u117 117),Z290,Z290⟩,⟨Z1079,(R Z5055 u127 127),Z1079,Z1079⟩,⟨Z1977,Z5841,Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z6898,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4598,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1251 57),(R Z5393 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6112,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3412,Z7104,Z3412,Z3412⟩⟩,⟨⟨Z625,(R (R Z4718 u117 117) u127 127),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5503 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6420,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3632,(R Z7429 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4036 u117 117),Z7831,(R u65 Z64 65)⟩,⟨Z909,Z4954,Z909,Z909⟩,⟨Z1791,(R (R Z5704 u117 117) u127 127),Z1791,Z1791⟩,⟨Z2848,Z6806,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),Z4352,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1128,Z5251,Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R (R Z5859 u117 117) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3199 126),Z6925,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z503,Z4630,Z503,Z503⟩,⟨Z1328,Z5410,Z1328,Z1328⟩,⟨(R u108 Z2287 108),Z6188,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3471,Z7182,Z3471,Z3471⟩⟩,⟨⟨Z683,(R Z4770 u93 93),Z683,Z683⟩,⟨(R Z1574 u32 32),(R Z5552 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,Z7489,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z4997,Z969,Z969⟩,⟨Z1822,(R Z5806 u127 127),Z1822,Z1822⟩,⟨Z2908,(R Z6840 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z341 7),(R Z4396 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5306 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5964,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6981,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z548,(R Z4659 u117 117),Z548,Z548⟩,⟨Z1376,Z5445,Z1376,Z1376⟩,⟨(R Z2345 u110 110),Z6260,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3528,Z7232,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),(R Z4821 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1649 96),(R (R Z5571 u93 93) u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2632,Z6592,Z2632,Z2632⟩,⟨Z3783,(R Z7594 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,Z7677,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5676 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 Z2677 52),Z6724,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4254,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨(R u102 Z1898 102),Z5829,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4495,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1222 96),Z5355,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2214 u44 44),Z6052,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z590 108),Z4698,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1429 84),Z5488,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2432,Z6360,Z2432,Z2432⟩,⟨Z3579,Z7301,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3974,(R Z7753 u28 28),Z35⟩,⟨(R Z887 u20 20),(R (R Z4900 u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5692 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6767,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z294,Z4307,Z294,Z294⟩,⟨(R (R Z1100 u30 30) u54 54),Z5214,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R Z5847 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z6903,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 Z479 106),Z4610,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1270 121),Z5398,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2275 108),Z6128,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3425,(R Z7128 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4723,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5507 u127 127),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6440,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3645,(R Z7447 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4961,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1799,Z5789,Z1799,Z1799⟩,⟨Z2858,(R Z6813 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),Z4359,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5257 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,(R Z5863 u117 117),Z2038,Z2038⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6939,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z519,(R Z4636 u117 117),Z519,Z519⟩,⟨(R Z1340 u122 122),Z5415,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u46 Z2297 46),Z6204,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3491,Z7194,Z3491,Z3491⟩⟩,⟨⟨(R Z702 u110 110),Z4790,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u96 Z1633 96),(R Z5559 u93 93),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6524,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3722,Z7505,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4114,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z5021,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u52 Z1830 52),(R Z5812 u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2928 u104 104),(R Z6845 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4405 u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5980,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R Z6998 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4666,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1385,Z5449,Z1385,Z1385⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6276 u104 104),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3545,(R Z7249 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z776,Z4841,Z776,Z776⟩,⟨(R u96 Z1653 96),(R Z5575 u93 93),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2656,(R Z6612 u104 104),Z2656,Z2656⟩,⟨Z3803,Z7615,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,Z7637,(R u1 Z5 1)⟩,⟨(R Z784 u32 32),Z4847,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1658 96),(R (R Z5580 u93 93) u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2661 u116 116),Z6644,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u84 Z181 84),Z4196,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1010 84),Z5027,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1848,Z5818,Z1848,Z1848⟩,⟨(R u57 Z2946 57),Z6855,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4412 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1205 u20 20),Z5320,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6000,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3327,(R Z7043 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z576 108),(R Z4672 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2404,Z6304,Z2404,Z2404⟩,⟨Z3551,(R Z7256 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R Z7724 u104 104),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5681,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2731,(R Z6743 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z268,Z4278,Z268,Z268⟩,⟨(R Z1070 u93 93),(R Z5046 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1957 102),(R (R Z5834 u117 117) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨(R u84 Z1227 84),Z5360,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2226,Z6076,Z2226,Z2226⟩,⟨Z3380,Z7076,Z3380,Z3380⟩⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5495 u117 117),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6384 u104 104),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3595,(R Z7333 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3996 u93 93),(R (R Z7762 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z899,Z4940,Z899,Z899⟩,⟨(R u106 Z1758 106),(R Z5697 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2827,(R Z6783 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z310 7),Z4322,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R Z5223 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5852 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6910,Z3071,Z3071⟩⟩,⟨⟨(R u106 Z485 106),(R Z4618 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1288,Z5403,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6152 u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3437,(R Z7134 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z654,(R Z4732 u127 127),Z654,Z654⟩,⟨Z1564,(R Z5526 u93 93),Z1564,Z1564⟩,⟨(R u57 Z2524 57),Z6464,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,Z7455,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,Z4060,Z88,Z88⟩,⟨(R u84 Z945 84),(R Z4972 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1814,(R Z5795 u127 127),Z1814,Z1814⟩,⟨(R Z2876 u127 127),Z6820,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z334,(R Z4374 u93 93),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5296,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2054 u38 38),(R Z5868 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6949 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4646 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1364 u28 28),(R Z5424 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6232,Z2310,Z2310⟩,⟨Z3505,Z7203,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z4797,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1639 96),(R Z5564 u93 93),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2611 u122 122),(R (R Z6552 u28 28) u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3754,(R (R Z7526 u28 28) u104 104),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7649 u28 28),(R u1 Z12 1)⟩,⟨(R u96 Z798 96),Z4873,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u1 Z1672 1),(R Z5584 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,Z6672,Z2665,Z2665⟩⟩,⟨⟨Z189,Z4224,Z189,Z189⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5032 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1871,(R Z5822 u127 127),Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6864 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5325,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2200,Z6020,Z2200,Z2200⟩,⟨Z3339,Z7053,Z3339,Z3339⟩⟩,⟨⟨(R u108 Z581 108),Z4684,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u96 Z1421 96),Z5481,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2411,Z6324,Z2411,Z2411⟩,⟨Z3568,Z7291,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R Z7738 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4892,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z272 u38 38),Z4291,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5052 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5838,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4594,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1242 57),Z5387,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6100,Z2241,Z2241⟩,⟨Z3386,Z7084,Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4714 u117 117),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5500,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2458 46),Z6408,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3611,(R Z7359 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4022,Z7795,(R u1 Z45 1)⟩,⟨(R u84 Z904 84),(R Z4948 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1787,(R Z5701 u127 127),Z1787,Z1787⟩,⟨Z2838,(R Z6788 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),Z4344,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1125,(R Z5233 u93 93),Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z5856 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6920,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z496,Z4625,Z496,Z496⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5407 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6176,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z4747 u117 117),Z663,Z663⟩,⟨Z1569,(R Z5530 u93 93),Z1569,Z1569⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z7473,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4074,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z4994,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨(R u52 Z2885 52),Z6828,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4391 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5303 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5872 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6973,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4651,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1372,(R Z5428 u93 93),Z1372,Z1372⟩,⟨Z2336,Z6248,Z2336,Z2336⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4814 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1643 96),(R (R Z5568 u93 93) u117 117),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u52 Z2620 52),Z6576,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3763,(R Z7590 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,Z7666,(R u1 Z16 1)⟩,⟨(R u96 Z804 96),Z4877,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1695 65),Z5673,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2671 52),Z6713,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨(R Z1894 u38 38),Z5826,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2959 121),Z6871,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4490,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z5336 u93 93) u117 117),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2210 u44 44),Z6040,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,(R Z7058 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u108 Z587 108),(R Z4691 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u96 Z1426 96),Z5485,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2427,Z6348,Z2427,Z2427⟩,⟨Z3574,(R Z7297 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7748 u28 28),(R u65 Z32 65)⟩,⟨Z864,(R Z4897 u127 127),Z864,Z864⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5689 u117 117),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 Z2809 126),(R Z6759 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4300 u117 117),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1082,(R Z5056 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R Z5842 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z6900,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4602,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1253 57),Z5394,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6116,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3413,Z7107,Z3413,Z3413⟩⟩,⟨⟨Z632,(R (R Z4719 u117 117) u127 127),Z632,Z632⟩,⟨(R Z1473 u61 61),(R Z5504 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2486 108),Z6424,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3633,Z7433,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,Z4958,Z910,Z910⟩,⟨Z1792,Z5705,Z1792,Z1792⟩,⟨Z2849,(R Z6808 u28 28),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z321 71),(R Z4355 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5253,Z1129,Z1129⟩,⟨(R Z2024 u104 104),Z5860,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3201 126),Z6932,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z514,Z4631,Z514,Z514⟩,⟨(R Z1336 u122 122),(R Z5412 u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2288 108),Z6192,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3472,Z7190,Z3472,Z3472⟩⟩,⟨⟨Z684,Z4772,Z684,Z684⟩,⟨Z1579,(R Z5553 u93 93),Z1579,Z1579⟩,⟨Z2560,Z6508,Z2560,Z2560⟩,⟨Z3696,Z7501,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4103,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z4999,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1824 52),Z5808,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6841 u28 28),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4400 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5307 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5968,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3317,(R Z6982 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z551,Z4662,Z551,Z551⟩,⟨Z1378,Z5446,Z1378,Z1378⟩,⟨(R Z2346 u110 110),Z6264,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3530,Z7235,Z3530,Z3530⟩⟩,⟨⟨Z758,(R (R Z4822 u93 93) u117 117),Z758,Z758⟩,⟨(R u96 Z1650 96),(R Z5572 u93 93),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2651,Z6600,Z2651,Z2651⟩,⟨Z3799,(R Z7596 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7690 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4882 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5677,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2678 52),Z6731,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4256,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5042,Z1038,Z1038⟩,⟨(R u102 Z1899 102),Z5830,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4496,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1223 96),Z5356,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u108 Z2220 108),Z6056,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,Z7071,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z591 108),Z4699,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5489,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2438,(R Z6364 u28 28),Z2438,Z2438⟩,⟨Z3589,Z7308,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3976,(R (R Z7754 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4901,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,Z5693,Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z6772,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4308,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5218 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z5848 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),Z6905,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z481 106),Z4611,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1271 121),(R Z5399 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2276 108),(R Z6132 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3427,(R Z7129 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z650 u93 93),Z4724,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1544 126),(R Z5508 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2507,Z6448,Z2507,Z2507⟩,⟨Z3647,(R (R Z7448 u28 28) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4046 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4962 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1803,Z5790,Z1803,Z1803⟩,⟨(R (R Z2872 u117 117) u127 127),Z6815,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4362,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5283,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z5864 u117 117),Z2047,Z2047⟩,⟨Z3231,Z6940,Z3231,Z3231⟩⟩,⟨⟨Z522,Z4640,Z522,Z522⟩,⟨Z1341,(R Z5416 u127 127),Z1341,Z1341⟩,⟨(R u46 Z2299 46),Z6208,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3498,Z7196,Z3498,Z3498⟩⟩,⟨⟨(R Z703 u110 110),Z4792,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u96 Z1634 96),(R Z5560 u93 93),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,⟨Z3735,Z7506,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,Z4115,Z163,Z163⟩,⟨(R u84 Z1002 84),Z5022,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1831,Z5814,Z1831,Z1831⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6847 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4406 u93 93) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5311 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5984,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z7037,Z3322,Z3322⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4667,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1386,Z5451,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6284,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3546,(R Z7250 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z779 u32 32),Z4843,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1654 96),(R (R Z5576 u93 93) u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2657,Z6620,Z2657,Z2657⟩,⟨Z3805,Z7622,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7642,(R u1 Z6 1)⟩,⟨Z795,(R Z4848 u127 127),Z795,Z795⟩,⟨Z1659,(R (R Z5581 u93 93) u117 117),Z1659,Z1659⟩,⟨(R Z2662 u116 116),Z6652,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4200 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),Z5029,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1853 108),(R Z5819 u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2947 57),Z6856,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4414 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1206 u32 32),Z5321,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6004,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3328,Z7044,Z3328,Z3328⟩⟩,⟨⟨Z577,Z4674,Z577,Z577⟩,⟨Z1391,Z5475,Z1391,Z1391⟩,⟨Z2406,Z6308,Z2406,Z2406⟩,⟨Z3563,Z7269,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4888 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1735 u38 38),Z5682,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2732,Z6745,Z2732,Z2732⟩⟩,⟨⟨(R Z269 u38 38),Z4283,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1072 u117 117),(R Z5047 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z1969 102),Z5835,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z443,(R Z4510 u127 127),Z443,Z443⟩,⟨(R u96 Z1228 96),Z5361,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨Z3382,(R Z7077 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z4707 u127 127),Z609,Z609⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5496,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6392,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3596,Z7334,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,(R Z7767 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z4945,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R Z5698 u117 117),Z1765,Z1765⟩,⟨Z2830,Z6784,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z311 7),Z4334,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1114,(R Z5227 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5853 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6916,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4620 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5404 u117 117),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6160,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3441,(R Z7153 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u46 Z656 46),Z4735,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1565,(R Z5527 u93 93),Z1565,Z1565⟩,⟨(R u57 Z2525 57),Z6468,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3665,(R Z7456 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z4975 u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1815,Z5796,Z1815,Z1815⟩,⟨(R (R Z2877 u117 117) u127 127),Z6822,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4375 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5299 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5869 u117 117),Z2055,Z2055⟩,⟨(R Z3237 u61 61),Z6959,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4648 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1365 u28 28),(R Z5425 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2321 u61 61),Z6236,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3506,Z7204,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R Z4798 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1640 96),(R (R Z5565 u93 93) u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6560 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3756,Z7567,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7651 u28 28),(R u1 Z13 1)⟩,⟨Z799,Z4874,Z799,Z799⟩,⟨(R u65 Z1689 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2667 52),(R Z6680 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z194,Z4228,Z194,Z194⟩,⟨(R (R u84 Z1020 84) u116 116),Z5033,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1885,Z5823,Z1885,Z1885⟩,⟨(R u121 Z2956 121),Z6866,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4478,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5328 u93 93),Z1212,Z1212⟩,⟨Z2202,Z6028,Z2202,Z2202⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨(R u108 Z582 108),Z4686,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1422 84),Z5482,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,Z6328,Z2413,Z2413⟩,⟨Z3569,Z7293,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4893 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5686 u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6756,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z288 102),Z4294,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1076,(R (R Z5053 u117 117) u127 127),Z1076,Z1076⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5839 u117 117),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u106 Z470 106),Z4595,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6104,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3388,Z7086,Z3388,Z3388⟩⟩,⟨⟨Z621,(R Z4715 u117 117),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5501,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z6412 u28 28),Z2463,Z2463⟩,⟨Z3613,(R Z7378 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R Z7798 u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z4949,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1788,(R Z5702 u117 117),Z1788,Z1788⟩,⟨Z2839,Z6790,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),Z4350,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,Z5249,Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z5857 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3195 126),Z6921,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z499,Z4627,Z499,Z499⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5408 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2285 108),Z6180,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3447,(R Z7178 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z679,Z4748,Z679,Z679⟩,⟨Z1571,(R (R Z5531 u93 93) u127 127),Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R Z7474 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4995,Z958,Z958⟩,⟨Z1819,Z5804,Z1819,Z1819⟩,⟨Z2888,Z6832,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),(R Z4392 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5304,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z5956,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3304 126),Z6975,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z546,Z4654,Z546,Z546⟩,⟨Z1373,(R Z5429 u93 93),Z1373,Z1373⟩,⟨(R Z2342 u110 110),Z6252,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3522,Z7227,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z4819 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1644 96),(R Z5569 u93 93),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u52 Z2623 52),Z6580,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3776,(R Z7591 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z7672,(R u1 Z17 1)⟩,⟨(R Z806 u79 79),Z4878,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1698 65),Z5674,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2672 52),Z6714,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z5038 u117 117),Z1025,Z1025⟩,⟨(R Z1895 u38 38),(R Z5827 u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2960 121),(R Z6875 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4492,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R Z5338 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2212 u44 44),Z6044,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,Z7061,Z3355,Z3355⟩⟩,⟨⟨(R u108 Z588 108),(R Z4695 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u96 Z1427 96),Z5486,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2428,Z6352,Z2428,Z2428⟩,⟨Z3575,Z7298,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3927,(R (R Z7749 u28 28) u104 104),(R u65 Z33 65)⟩,⟨Z882,(R Z4898 u117 117),Z882,Z882⟩,⟨(R u102 Z1750 102),Z5690,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6761,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u102 Z292 102),Z4303,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1088,Z5201,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5844,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6901,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z477,Z4603,Z477,Z477⟩,⟨(R u57 Z1254 57),Z5395,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2273 108),Z6120,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3422,Z7109,Z3422,Z3422⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4720 u117 117) u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5505 u117 117) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u108 Z2487 108),Z6428,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3642,(R Z7445 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4041,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,Z4959,Z915,Z915⟩,⟨Z1794,(R Z5706 u127 127),Z1794,Z1794⟩,⟨Z2850,Z6811,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z322 71),(R Z4356 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5255,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,(R Z5861 u127 127),Z2035,Z2035⟩,⟨(R u126 Z3203 126),Z6934,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z515,Z4632,Z515,Z515⟩,⟨(R Z1337 u122 122),(R Z5413 u117 117),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2293 108),(R Z6196 u28 28),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3488,(R Z7192 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z689,Z4782,Z689,Z689⟩,⟨(R u96 Z1584 96),(R Z5557 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u52 Z2564 52),Z6512,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3716,(R Z7502 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u117 117),Z141,Z141⟩,⟨(R u84 Z998 84),Z5000,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1825,Z5809,Z1825,Z1825⟩,⟨(R Z2926 u116 116),(R Z6842 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4403 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5308 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5972,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3318,Z6983,Z3318,Z3318⟩⟩,⟨⟨Z557,Z4663,Z557,Z557⟩,⟨Z1379,Z5447,Z1379,Z1379⟩,⟨Z2347,Z6268,Z2347,Z2347⟩,⟨Z3531,Z7245,Z3531,Z3531⟩⟩,⟨⟨Z769,(R Z4823 u93 93),Z769,Z769⟩,⟨(R u96 Z1651 96),(R (R Z5573 u93 93) u117 117),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2652,Z6604,Z2652,Z2652⟩,⟨Z3800,Z7612,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7694 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),Z5678,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2680 52),Z6732,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4260 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5043 u117 117),Z1044,Z1044⟩,⟨(R u102 Z1902 102),(R Z5831 u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6887,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4502,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,Z5357,Z1224,Z1224⟩,⟨(R u108 Z2222 108),Z6060,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,(R Z7072 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z593,Z4700,Z593,Z593⟩,⟨(R u96 Z1432 96),(R Z5490 u117 117),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2449 u79 79),Z6368,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3591,Z7309,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3984,(R Z7756 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R Z4902 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5694 u117 117),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6776,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4310 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5219,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R Z5849 u117 117) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z6906,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4614,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1276 121),Z5400,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2277 108),Z6136,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3428,(R Z7130 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4727 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R Z5523 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2509 57),Z6452,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7450 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z4963,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1805,Z5791,Z1805,Z1805⟩,⟨(R (R Z2873 u117 117) u127 127),Z6817,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4363,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R Z5284 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,(R (R Z5865 u117 117) u127 127),Z2048,Z2048⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6941 u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4641,Z523,Z523⟩,⟨Z1355,(R Z5417 u127 127),Z1355,Z1355⟩,⟨(R u46 Z2300 46),Z6212,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3500,(R Z7197 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z704 u110 110),Z4793,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u96 Z1635 96),(R Z5561 u93 93),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6536 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3739,Z7511,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4116,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1004 84),Z5023,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u52 Z1834 52),(R Z5815 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6849,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4407 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,(R Z5312 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z5988,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨Z573,Z4668,Z573,Z573⟩,⟨Z1387,Z5452,Z1387,Z1387⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6292,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3547,(R Z7251 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z780,Z4844,Z780,Z780⟩,⟨(R u96 Z1655 96),(R (R Z5577 u93 93) u117 117),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2658,Z6628,Z2658,Z2658⟩,⟨Z3806,(R Z7633 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R Z7645 u28 28),(R u1 Z7 1)⟩,⟨(R u96 Z796 96),Z4868,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u1 Z1663 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R Z6656 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u84 Z186 84),Z4206,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),Z5030,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1859 108),Z5820,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6858 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,(R Z4415 u93 93),Z387,Z387⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5323 u117 117),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6008,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3333,(R Z7048 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z578,Z4675,Z578,Z578⟩,⟨Z1392,Z5478,Z1392,Z1392⟩,⟨Z2407,(R Z6312 u28 28),Z2407,Z2407⟩,⟨Z3564,(R Z7273 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7735 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4889,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1739 102),(R Z5683 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2735,Z6748,Z2735,Z2735⟩⟩,⟨⟨(R Z270 u38 38),Z4284,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5048,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5836 u127 127),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,Z4590,Z452,Z452⟩,⟨Z1235,(R Z5362 u127 127),Z1235,Z1235⟩,⟨Z2232,(R Z6084 u104 104),Z2232,Z2232⟩,⟨Z3384,Z7079,Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4708 u127 127),Z615,Z615⟩,⟨Z1458,Z5497,Z1458,Z1458⟩,⟨Z2454,Z6400,Z2454,Z2454⟩,⟨Z3609,(R Z7355 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R Z7777 u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),Z4946,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,Z5699,Z1773,Z1773⟩,⟨Z2836,Z6785,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),Z4340,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1123,(R Z5230 u93 93),Z1123,Z1123⟩,⟨(R u71 Z2016 71),Z5854,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u108 Z3116 108),Z6917,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z487,Z4623,Z487,Z487⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5405,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6168,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3443,Z7155,Z3443,Z3443⟩⟩,⟨⟨Z657,Z4739,Z657,Z657⟩,⟨Z1566,(R (R Z5528 u93 93) u117 117),Z1566,Z1566⟩,⟨(R u121 Z2535 121),Z6472,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,Z7460,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),(R Z4977 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1816,(R Z5798 u117 117),Z1816,Z1816⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R Z4386 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5300,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2056 u38 38),(R (R Z5870 u117 117) u127 127),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u126 Z3301 126),Z6971,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z543,Z4649,Z543,Z543⟩,⟨Z1368,(R Z5426 u93 93),Z1368,Z1368⟩,⟨Z2332,Z6240,Z2332,Z2332⟩,⟨Z3517,(R Z7205 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z4801,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1641 96),(R Z5566 u93 93),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2613,(R Z6568 u28 28),Z2613,Z2613⟩,⟨Z3757,Z7577,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,Z7654,(R u1 Z14 1)⟩,⟨(R u96 Z800 96),(R Z4875 u127 127),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u65 Z1692 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2668 52),(R Z6688 u104 104),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4235,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5034,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1888,(R Z5824 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6868,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4484,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5332 u93 93),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨Z3351,Z7056,Z3351,Z3351⟩⟩,⟨⟨Z583,Z4687,Z583,Z583⟩,⟨Z1423,Z5483,Z1423,Z1423⟩,⟨Z2423,(R Z6332 u104 104),Z2423,Z2423⟩,⟨Z3570,Z7295,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R (R Z7743 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z4895,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1744 102),Z5687,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6757,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),Z4295,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1077,Z5054,Z1077,Z1077⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5840,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3032 57),(R Z6896 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,Z4596,Z472,Z472⟩,⟨(R u57 Z1250 57),Z5391,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6108,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3390,Z7095,Z3390,Z3390⟩⟩,⟨⟨Z623,(R Z4716 u117 117),Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z6416,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3620,Z7382,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,Z7822,(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4950,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1790,(R Z5703 u117 117),Z1790,Z1790⟩,⟨Z2842,Z6794,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),Z4351,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1127,Z5250,Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R Z5858 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3197 126),(R Z6922 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z500,Z4628,Z500,Z500⟩,⟨Z1322,Z5409,Z1322,Z1322⟩,⟨(R u108 Z2286 108),Z6184,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3469,Z7179,Z3469,Z3469⟩⟩,⟨⟨Z680,Z4749,Z680,Z680⟩,⟨Z1572,(R Z5551 u93 93),Z1572,Z1572⟩,⟨(R u121 Z2548 121),(R Z6496 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7482 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z4996,Z961,Z961⟩,⟨(R u52 Z1821 52),Z5805,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2897 52),(R Z6839 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4394 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5305,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5960,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6976,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z547,Z4655,Z547,Z547⟩,⟨Z1375,(R (R Z5430 u93 93) u127 127),Z1375,Z1375⟩,⟨(R Z2344 u110 110),(R Z6256 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3527,(R Z7228 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z723 7),(R Z4820 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1646 96),(R Z5570 u93 93),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2625,(R Z6584 u104 104),Z2625,Z2625⟩,⟨Z3778,(R (R Z7592 u28 28) u104 104),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,Z7675,(R u1 Z18 1)⟩,⟨Z811,Z4880,Z811,Z811⟩,⟨(R u65 Z1700 65),Z5675,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2674 52),Z6719,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z5039,Z1027,Z1027⟩,⟨Z1897,(R Z5828 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),Z5354,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2213 u44 44),Z6048,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,Z7068,Z3357,Z3357⟩⟩,⟨⟨Z589,(R Z4696 u117 117),Z589,Z589⟩,⟨(R u84 Z1428 84),(R Z5487 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2429,Z6356,Z2429,Z2429⟩,⟨Z3578,Z7300,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,(R Z7751 u28 28),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R Z4899 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1752 106),Z5691,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2813 126),Z6766,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z293 102),Z4306,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5206,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5845,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),Z6902,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z478,(R Z4607 u117 117),Z478,Z478⟩,⟨(R u121 Z1265 121),Z5397,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2274 108),Z6124,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3424,Z7119,Z3424,Z3424⟩⟩,⟨⟨(R Z647 u79 79),Z4722,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5506,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u108 Z2499 108),(R Z6432 u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3644,(R Z7446 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4042,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z4960,Z917,Z917⟩,⟨Z1797,(R Z5707 u127 127),Z1797,Z1797⟩,⟨Z2857,Z6812,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z325 71),Z4358,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5256,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R Z5862 u127 127),Z2036,Z2036⟩,⟨(R u126 Z3208 126),(R Z6936 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z517,(R Z4635 u117 117),Z517,Z517⟩,⟨(R Z1339 u122 122),(R (R Z5414 u117 117) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3489,Z7193,Z3489,Z3489⟩⟩,⟨⟨(R Z701 u110 110),Z4787,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5558 u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2576 52),(R Z6516 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3718,Z7503,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z156,Z4110,Z156,Z156⟩,⟨(R u84 Z999 84),(R Z5001 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u52 Z1828 52),(R Z5810 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z6843 u28 28) u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4404 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z5309 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z6994 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4665,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6272,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3534,(R Z7248 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z771,(R Z4824 u93 93),Z771,Z771⟩,⟨(R u96 Z1652 96),(R Z5574 u93 93),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2655,Z6608,Z2655,Z2655⟩,⟨Z3801,(R Z7613 u104 104),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,Z7698,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4885 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5679 u127 127),Z1706,Z1706⟩,⟨(R u52 Z2683 52),(R Z6738 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z247,Z4266,Z247,Z247⟩,⟨Z1046,Z5044,Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z5832 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4504,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5358,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u108 Z2223 108),(R Z6064 u28 28),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3375,Z7074,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u96 Z1433 96),Z5491,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6376,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3593,Z7320,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,(R Z7758 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4903 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5695,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2825,Z6780,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R Z4313 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5220,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z5850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z6907 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,Z4615,Z483,Z483⟩,⟨(R u121 Z1277 121),Z5401,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2278 108),Z6144,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3430,(R Z7131 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z652,(R Z4730 u127 127),Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5524 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7452 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z4967 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1808,(R Z5792 u117 117),Z1808,Z1808⟩,⟨(R Z2874 u117 117),Z6818,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5287,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u38 38),Z5866,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6945,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4643,Z529,Z529⟩,⟨Z1358,(R Z5419 u93 93),Z1358,Z1358⟩,⟨(R u46 Z2304 46),(R Z6216 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3501,Z7199,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),Z4794,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1637 96),(R (R Z5562 u93 93) u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6544 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3742,(R Z7512 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4120 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5025 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u52 Z1837 52),(R Z5816 u127 127),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2939 57),Z6850,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4408 u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5315,Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z5992 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z7039,Z3324,Z3324⟩⟩,⟨⟨Z574,(R Z4670 u127 127),Z574,Z574⟩,⟨Z1388,(R Z5453 u127 127),Z1388,Z1388⟩,⟨Z2401,Z6296,Z2401,Z2401⟩,⟨Z3548,(R (R Z7252 u28 28) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R Z781 u32 32),(R Z4845 u117 117),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u96 Z1656 96),(R Z5578 u93 93),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2659,Z6632,Z2659,Z2659⟩,⟨Z3809,Z7634,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41095 ok41095)
