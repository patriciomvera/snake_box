import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
private def s19729 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15302344804) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 7969714097152671875092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912791167120) (lf 3244315)) (node (node (lf 9887797105876965343236) (lf 1035940071326973992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 417827) (lf 828759099465662500) (lf 417827) (lf 417827)) (lf 119311307448473) (lf 3359083)) (node (node (lf 1677893651) (lf 109959216758856) (lf 1677893651) (lf 1677893651)) (node (lf 1450145) (lf 1044953874765119568) (lf 1450145) (lf 1450145)) (lf 131407277777123) (lf 1032203)) (node (node (lf 7969822190145161560200) (lf 828747002958528520) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 119311039013001) (lf 2023603) (lf 8412616101106624823320))) (node (node (node (lf 1335443) (lf 119860458373196) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 936830091722784788) (lf 102816082665643) (lf 102816082665643)) (lf 46734814781461) (lf 3309873)) (node (node (lf 1695889) (lf 12483657854) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503578646) (lf 972878685722574886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 745559) (lf 3473785)) (node (node (lf 84023517546408279848181766) (lf 116556689178708) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 55531042021443) (lf 9076870067985174806694) (lf 100064014286859)) (node (node (lf 4228128799) (lf 1044926382142177288) (lf 4228128799) (lf 4228128799)) (lf 120410416439491) (lf 16577781943) (lf 963853891597418520))) (node (node (node (lf 10000375941) (lf 126458199326806) (lf 10000375941) (lf 10000375941)) (node (lf 96768634470540) (lf 127555698081814) (lf 96768634470540) (lf 96768634470540)) (lf 5839052823) (lf 3162439)) (node (node (lf 2214731785) (lf 8633995060882726027318) (lf 2214731785) (lf 2214731785)) (node (lf 12416639129) (lf 1071957878195994672) (lf 12416639129) (lf 12416639129)) (lf 6913040483) (lf 900803497418096664)) (node (node (lf 48929945346069) (lf 119855224127578) (lf 48929945346069) (lf 48929945346069)) (lf 98531217821735768226848774) (lf 129207784521898) (lf 1053962166686400523)) (node (node (lf 2214846489) (lf 936823494653018120) (lf 2214846489) (lf 2214846489)) (lf 13758972044) (lf 3514795) (lf 15704342568))) (node (node (node (lf 79791760605864921497911300) (lf 128658296356966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 7305703374689027883040) (lf 11745452199) (lf 11745452199)) (lf 5973401673) (lf 3490133)) (node (node (lf 1204243) (lf 128655343681642) (lf 1204243) (lf 1204243)) (node (lf 12819325111) (lf 127556906319946) (lf 12819325111) (lf 12819325111)) (lf 8634112179769926238370) (lf 13690830859)) (node (node (lf 119307280507017) (lf 6124985639985762959368) (lf 119307280507017) (lf 119307280507017)) (lf 40136939708425) (lf 1076488969238724782) (lf 128653061865496)) (node (node (lf 12013854883) (lf 101164465553420) (lf 12013854883) (lf 12013854883)) (lf 16040714443) (lf 3211535) (lf 1409150)))) (node (node (node (node (lf 548883) (lf 1523832) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 6494001592850987663380) (lf 127005875364007) (lf 127005875364007)) (lf 6107603027) (lf 3211553)) (node (node (lf 112711552835717) (lf 1053958868151468072) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 127555698196516) (lf 12550824099) (lf 12550824099)) (lf 119311374549144) (lf 3285391)) (node (node (lf 10182981044251920580612) (lf 1026932873683042380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 5033730115) (lf 131407277777095) (lf 116553870016519)) (node (node (lf 10404368998033136959498) (lf 7305631303900850290696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1044949476249747592) (lf 135255098540210) (lf 7896125281440327368728))) (node (node (node (lf 1089541) (lf 13691125836) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 7969930269934786052116) (lf 129205167038635) (lf 129205167038635)) (lf 1531270608053633044) (lf 3359031)) (node (node (lf 1302663) (lf 981896880496263244) (lf 1302663) (lf 1302663)) (node (lf 105015777091751) (lf 7674737338654227218470) (lf 105015777091751) (lf 105015777091751)) (lf 1040463) (lf 3219847)) (node (node (lf 100615985504407) (lf 981902374027870294) (lf 100615985504407) (lf 100615985504407)) (lf 55531042086981) (lf 15638249672) (lf 12483280907)) (node (node (lf 253979) (lf 7674638242969750470664) (lf 253979) (lf 253979)) (lf 8634004080183119200394) (lf 25233924214) (lf 1053925884144992280))) (node (node (node (lf 73735) (lf 14362329174) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 7674737329858134196246) (lf 3288719403) (lf 3288719403)) (lf 119311441649815) (lf 3293511)) (node (node (lf 5436219409) (lf 954863185017077814) (lf 5436219409) (lf 5436219409)) (node (lf 102816351084699) (lf 8781623053369664536624) (lf 102816351084699) (lf 102816351084699)) (lf 7181492323) (lf 1035911486239457304)) (node (node (lf 18143619751945) (lf 126451891175526) (lf 18143619751945) (lf 18143619751945)) (lf 127008023060679) (lf 69826572574827) (lf 126452897874022)) (node (node (lf 10805780625) (lf 7969885227341442498568) (lf 10805780625) (lf 10805780625)) (lf 5436465223) (lf 3211529) (lf 12215222326))) (node (node (node (lf 900803497552822404) (lf 15704391786) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040452263) (lf 127555698163744) (lf 16040452263) (lf 16040452263)) (lf 8120901717) (lf 3277151)) (node (node (lf 5570224147) (lf 918844283200045128) (lf 5570224147) (lf 5570224147)) (node (lf 12819292319) (lf 130857454469230) (lf 12819292319) (lf 12819292319)) (lf 195719848542244) (lf 15301640199)) (node (node (lf 119307817394325) (lf 7305577260705321746440) (lf 119307817394325) (lf 119307817394325)) (lf 48933703852101) (lf 62129856716849) (lf 963853888912687128)) (node (node (lf 8338730055520019054755) (lf 1071984264059142156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7583965263) (lf 3326223) (lf 119858981978166)))) (node (node (node (node (lf 1138821) (lf 119860189937736) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 7969786154746709934100) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14295916739) (lf 3309863)) (node (node (lf 918828891447050372) (lf 126451354222632) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417813) (lf 828759099599880230) (lf 417813) (lf 417813)) (lf 6107521051) (lf 3457393)) (node (node (lf 954846693886673028) (lf 1026937270790029396) (lf 954846693886673028) (lf 954846693886673028)) (lf 13624729795) (lf 127008828350631) (lf 12483657867)) (node (node (lf 120409073868947) (lf 828752500516749320) (lf 120409073868947) (lf 120409073868947)) (lf 58829979623499) (lf 8121147479) (lf 954846691940007960))) (node (node (node (lf 4630585349) (lf 125358553464916) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 828750302432985110) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 118761551708308) (lf 3211583)) (node (node (lf 1695903) (lf 1026938374328189014) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 101166478819370) (lf 105015642841239) (lf 105015642841239)) (lf 8523538511) (lf 3441023)) (node (node (lf 118209782210711) (lf 1035945570495938646) (lf 118209782210711) (lf 118209782210711)) (lf 97926681079912863791333380) (lf 1630363545429098570) (lf 109960223391816)) (node (node (lf 10805829787) (lf 891813890416492552) (lf 10805829787) (lf 10805829787)) (lf 42336231399437) (lf 1720444884563640382) (lf 1523752))) (node (node (node (lf 1122439) (lf 14630649946) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 828753601236353050) (lf 4228243499) (lf 4228243499)) (lf 972895731106496662) (lf 3195211)) (node (node (lf 14026940557) (lf 1053942375879884854) (lf 14026940557) (lf 14026940557)) (node (lf 102816283967642) (lf 114361557975108) (lf 102816283967642) (lf 102816283967642)) (lf 15772459235) (lf 1409159)) (node (node (lf 10330573015638421438472) (lf 8456700016) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 7896134315035445444742) (lf 62129856897071) (lf 11543969816)) (node (node (lf 2885984291) (lf 8781587002582412951560) (lf 2885984291) (lf 2885984291)) (lf 647243) (lf 3326217) (lf 14228488276))) (node (node (node (lf 221195) (lf 1032304) (lf 221195) (lf 221195)) (node (lf 62125695639569) (lf 7453376406470775062560) (lf 62125695639569) (lf 62125695639569)) (lf 8120901705) (lf 3514795)) (node (node (lf 14161191059) (lf 954873080621727816) (lf 14161191059) (lf 14161191059)) (node (lf 12819308721) (lf 127556636950596) (lf 12819308721) (lf 12819308721)) (lf 127558718603428) (lf 15704580202)) (node (node (lf 101715631349897) (lf 5903633718300100444168) (lf 101715631349897) (lf 101715631349897)) (lf 12101460473106039095304) (lf 974947) (lf 8043600154838469885976)) (node (node (lf 125905692565667) (lf 7305586274501646270484) (lf 125905692565667) (lf 125905692565667)) (lf 7583965257) (lf 3211543) (lf 12214730806)))) (node (node (node (node (lf 1204359) (lf 13422690376) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1071957876316946452) (lf 26940786647049) (lf 26940786647049)) (lf 14430134419) (lf 3309867)) (node (node (lf 1187979) (lf 116560716202068) (lf 1187979) (lf 1187979)) (node (lf 30239992635415) (lf 101166210383910) (lf 30239992635415) (lf 30239992635415)) (lf 14698561690) (lf 3375481)) (node (node (lf 116558434312324) (lf 1035944470984310868) (lf 116558434312324) (lf 116558434312324)) (lf 15235375299) (lf 9076870068535266394278) (lf 128654404042763)) (node (node (lf 8043618172539877081226) (lf 747672309497905160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 129206509478091) (lf 8523800631) (lf 8486466127796380549144))) (node (node (node (lf 4630683653) (lf 14228062292) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1044923084546768918) (lf 97318390292621) (lf 97318390292621)) (lf 1761367) (lf 3178821)) (node (node (lf 1140957193) (lf 126455380951142) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 101166881472560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 663585) (lf 100064618266635)) (node (node (lf 7896026205551489900678) (lf 1026940570264436826) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 47834058006599) (lf 131407411765419) (lf 116557293224020)) (node (node (lf 12819095707) (lf 1071957875511640072) (lf 12819095707) (lf 12819095707)) (lf 114912724082829) (lf 3260675) (lf 14362001448))) (node (node (node (lf 1122313) (lf 128658162139236) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 7305649331493499338784) (lf 7449600047) (lf 7449600047)) (lf 1108003719927611542) (lf 3211601)) (node (node (lf 11879587985) (lf 1053958873520357460) (lf 11879587985) (lf 11879587985)) (node (lf 1432179319744348190) (lf 936857586492899398) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 15504007363) (lf 1523723)) (node (node (lf 119307280507029) (lf 7674476113383164837896) (lf 119307280507029) (lf 119307280507029)) (lf 8486466157489704943750) (lf 131407411994831) (lf 116558433779736)) (node (node (lf 11476967587) (lf 7305631306099873546252) (lf 11476967587) (lf 11476967587)) (lf 14027448523) (lf 3260685) (lf 15436447846))) (node (node (node (lf 1269899) (lf 11543642152) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 1071984265401319456) (lf 11879686289) (lf 11879686289)) (lf 103972048106303450790821912) (lf 3457381)) (node (node (lf 12013756563) (lf 1035937872975020104) (lf 12013756563) (lf 12013756563)) (node (lf 1564833) (lf 130857453862980) (lf 1564833) (lf 1564833)) (lf 1892455) (lf 1138800)) (node (node (lf 6789122479188201341064) (lf 7305586267904576503816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 128107668906183) (lf 679987) (lf 102264782962712)) (node (node (lf 125355399856260) (lf 6493974571253223391252) (lf 125355399856260) (lf 125355399856260)) (lf 114912724066449) (lf 3326231) (lf 13691732044))))) (node (node (node (node (node (lf 286725) (lf 15436562534) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1044923084412551188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 114912656949392) (lf 3277083)) (node (node (lf 9887797105876965343236) (lf 1053954470104891432) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550856883) (lf 7969786163542802956324) (lf 12550856883) (lf 12550856883)) (lf 119311374647496) (lf 3391851)) (node (node (lf 5704425491) (lf 109959619412040) (lf 5704425491) (lf 5704425491)) (node (lf 104465954111648) (lf 1071984268622544976) (lf 104465954111648) (lf 104465954111648)) (lf 128108608643271) (lf 1138814)) (node (node (lf 1269787) (lf 6493974564656153624584) (lf 1269787) (lf 1269787)) (lf 128107132035209) (lf 1859795) (lf 900803495874592792))) (node (node (node (lf 1597587) (lf 125358016593996) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 7674737328758622568468) (lf 129204361732267) (lf 129204361732267)) (lf 48933972254741) (lf 3391797)) (node (node (lf 1302667) (lf 954873083708735560) (lf 1302667) (lf 1302667)) (node (lf 11437512780695877238806) (lf 127555698212902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1040475) (lf 3506553)) (node (node (lf 84023517546408279781031942) (lf 116556689244244) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 46734412161093) (lf 128108608659657) (lf 117660227125259)) (node (node (lf 270367) (lf 828755799051681800) (lf 270367) (lf 270367)) (lf 129207314800843) (lf 16577650871) (lf 981868290106933272))) (node (node (node (lf 11074117765) (lf 128657222615126) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 1071957876451164182) (lf 95119165653132) (lf 95119165653132)) (lf 119311441748167) (lf 3211591)) (node (node (lf 3288473609) (lf 8486457137089800208438) (lf 3288473609) (lf 3288473609)) (node (lf 12416630936) (lf 936845484885573680) (lf 12416630936) (lf 12416630936)) (lf 7181475939) (lf 963853888912556039)) (node (node (lf 18143619768329) (lf 1035953267077333092) (lf 18143619768329) (lf 18143619768329)) (lf 98531217821735768159698950) (lf 1071985919098699946) (lf 1053967664244621323)) (node (node (lf 2214797329) (lf 972852292208853000) (lf 2214797329) (lf 2214797329)) (lf 13960323212) (lf 3547567) (lf 917544))) (node (node (node (lf 684626317392527492) (lf 15435956326) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226795) (lf 101165807730720) (lf 12819226795) (lf 12819226795)) (lf 8120901719) (lf 3178841)) (node (node (lf 1543675923) (lf 12483231856) (lf 1543675923) (lf 1543675923)) (node (lf 12819325103) (lf 972891881070067792) (lf 12819325103) (lf 12819325103)) (lf 1876069) (lf 14228185172)) (node (node (lf 119309428007063) (lf 6493920521460625080328) (lf 119309428007063) (lf 119309428007063)) (lf 48933703852103) (lf 131407344681134) (lf 10201464856)) (node (node (lf 15235080355) (lf 891813890684928012) (lf 15235080355) (lf 15235080355)) (lf 16040714439) (lf 3244303) (lf 112162400469046)))) (node (node (node (node (lf 548899) (lf 1523838) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 828753600833699860) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107619411) (lf 3244321)) (node (node (lf 774698310208405636) (lf 116556286296104) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 1044949473765752868) (lf 12550824083) (lf 12550824083)) (lf 119311240331416) (lf 3375473)) (node (node (lf 117108257235091) (lf 1035940072937799756) (lf 117108257235091) (lf 117108257235091)) (lf 5033746499) (lf 131407277777063) (lf 117656804573224)) (node (node (lf 102815008776339) (lf 7674566185375712411656) (lf 102815008776339) (lf 102815008776339)) (lf 1044953874296258696) (lf 2023543) (lf 918817894384107544))) (node (node (node (lf 872488965) (lf 13691191372) (lf 872488965) (lf 872488965)) (node (lf 129204361715875) (lf 1044953870738587668) (lf 129204361715875) (lf 129204361715875)) (lf 1531272257522401300) (lf 3424567)) (node (node (lf 1433735) (lf 112161729790028) (lf 1433735) (lf 1433735)) (node (lf 105015777091735) (lf 7969885243834116915238) (lf 105015777091735) (lf 105015777091735)) (lf 1040415) (lf 3416479)) (node (node (lf 118208171548823) (lf 981902374564741206) (lf 118208171548823) (lf 118208171548823)) (lf 55531042021381) (lf 15638233288) (lf 918844284475113544)) (node (node (lf 4228112407) (lf 7969786148149640167432) (lf 4228112407) (lf 4228112407)) (lf 8634058124478159274122) (lf 206716307161176) (lf 83571340410904))) (node (node (node (lf 188423) (lf 125358956118106) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1044953870872805398) (lf 3288719399) (lf 3288719399)) (lf 135804250415255) (lf 3342663)) (node (node (lf 9731940489) (lf 963870384271835190) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454634) (lf 127556101013566) (lf 104466155454634) (lf 104466155454634)) (lf 6913024067) (lf 83571339624455)) (node (node (lf 48930482233365) (lf 126452293894246) (lf 48930482233365) (lf 48930482233365)) (lf 118211393151171) (lf 62129856929871) (lf 126453166358630)) (node (node (lf 88521290481808) (lf 1044943974328483848) (lf 88521290481808) (lf 88521290481808)) (lf 663631) (lf 3227913) (lf 1523884))) (node (node (node (lf 900803498022609030) (lf 15704457322) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040583343) (lf 1071957877122252832) (lf 16040583343) (lf 16040583343)) (lf 5973385241) (lf 3318163)) (node (node (lf 10134659219) (lf 7896161336625625464904) (lf 10134659219) (lf 10134659219)) (node (lf 105015911309487) (lf 8781623061066245931070) (lf 105015911309487) (lf 105015911309487)) (lf 195719848296484) (lf 15301640203)) (node (node (lf 101715094446217) (lf 7674512142180183867400) (lf 101715094446217) (lf 101715094446217)) (lf 44535120437257) (lf 202317723713616) (lf 83571339755544)) (node (node (lf 1351717) (lf 5903633724897170210836) (lf 1351717) (lf 1351717)) (lf 5436448841) (lf 3195157) (lf 125356540198966)))) (node (node (node (node (lf 1204357) (lf 125357748158536) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 936849887495585812) (lf 26940786663461) (lf 26940786663461)) (lf 14295916691) (lf 3457321)) (node (node (lf 253969) (lf 128650377510952) (lf 253969) (lf 253969)) (node (lf 303125) (lf 7969786164642314584102) (lf 303125) (lf 303125)) (lf 1558295504352788506) (lf 3482023)) (node (node (lf 116558434312338) (lf 1026937271729553492) (lf 116558434312338) (lf 116558434312338)) (lf 14161600707) (lf 131407143297191) (lf 112161729380363)) (node (node (lf 837756402512576650) (lf 7969732104954111623176) (lf 837756402512576650) (lf 837756402512576650)) (lf 99739700883462732043010058) (lf 8121147447) (lf 954846692342661144))) (node (node (node (lf 1409392645) (lf 126458065109076) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 7305631311597431685142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 118761551708308) (lf 3277119)) (node (node (lf 1695919) (lf 117659287928918) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 891813892698193962) (lf 100617327796375) (lf 100617327796375)) (lf 12913288354633530064926) (lf 3473791)) (node (node (lf 6715326495144419672198) (lf 1053959969005453398) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97926681115941660810297348) (lf 1630363545429098538) (lf 109960223457352)) (node (node (lf 10805829783) (lf 936849886690279432) (lf 10805829783) (lf 10805829783)) (lf 44535388872717) (lf 3162371) (lf 13422362664))) (node (node (node (lf 1237127) (lf 14630715482) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 101165405077530) (lf 7449468971) (lf 7449468971)) (lf 1108004270019068054) (lf 3342667)) (node (node (lf 10805715081) (lf 1053942376819408950) (lf 10805715081) (lf 10805715081)) (node (lf 855786745484361882) (lf 118759604551748) (lf 855786745484361882) (lf 855786745484361882)) (lf 15369789635) (lf 1409035)) (node (node (lf 88520954929301) (lf 828739306377019400) (lf 88520954929301) (lf 88520954929301)) (lf 8486430125394151096454) (lf 69826572574767) (lf 100065759117336)) (node (node (lf 2886000675) (lf 1044953869933281288) (lf 2886000675) (lf 2886000675)) (lf 647239) (lf 3178765) (lf 14362706006))) (node (node (node (lf 352267) (lf 1032312) (lf 352267) (lf 352267)) (node (lf 1369121227842846736) (lf 7674737335355692335136) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 5973286937) (lf 3375461)) (node (node (lf 10403111059) (lf 963880279473832008) (lf 10403111059) (lf 10403111059)) (node (lf 12819308705) (lf 972891874627551300) (lf 12819308705) (lf 12819308705)) (lf 127558718603428) (lf 15704342539)) (node (node (lf 119307817394313) (lf 6493929528659879837704) (lf 119307817394313) (lf 119307817394313)) (lf 119311039013063) (lf 974931) (lf 8486322012608304431128)) (node (node (lf 125905692565637) (lf 7674521155976508391444) (lf 125905692565637) (lf 125905692565637)) (lf 7583965201) (lf 3227927) (lf 12214796342)))) (node (node (node (node (lf 1204363) (lf 13422755912) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 7969849205141493235732) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14698569923) (lf 3178801)) (node (node (lf 1187975) (lf 125356809224292) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 891813892429758502) (lf 34638307581975) (lf 34638307581975)) (lf 14698496154) (lf 3408249)) (node (node (lf 47832447000599) (lf 1053958868554301524) (lf 47832447000599) (lf 47832447000599)) (lf 1017928978064261315) (lf 8781695141208057757862) (lf 11543756811)) (node (node (lf 1302559) (lf 7305658325498614562824) (lf 1302559) (lf 1302559)) (lf 120410282221763) (lf 7986798679) (lf 8634040080386325397528))) (node (node (node (lf 9463472261) (lf 14228111444) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 828753600967917590) (lf 95119232770189) (lf 95119232770189)) (lf 5973401671) (lf 3195205)) (node (node (lf 2214731789) (lf 128654404092010) (lf 2214731789) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 891813893100847152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 5973352481) (lf 112159246352395)) (node (node (lf 1253401) (lf 1035947769519194202) (lf 1253401) (lf 1253401)) (lf 98530627489893313900199942) (lf 130857656139978) (lf 116556688949259)) (node (node (lf 12819095703) (lf 7674701293364533772296) (lf 12819095703) (lf 12819095703)) (lf 13960323274) (lf 3318163) (lf 14630469672))) (node (node (node (lf 40134925950981) (lf 15301738596) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879702699) (lf 828753601639006240) (lf 11879702699) (lf 11879702699)) (lf 1777753) (lf 3342673)) (node (node (lf 14027071633) (lf 1026938375267713110) (lf 14027071633) (lf 14027071633)) (node (lf 1432213954964602910) (lf 972886383511928902) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 15504007331) (lf 13422878792)) (node (node (lf 88520954929289) (lf 5534689829625983565832) (lf 88520954929289) (lf 88520954929289)) (lf 1646665) (lf 131407411994799) (lf 117657945423896)) (node (node (lf 12013838499) (lf 828753600296828940) (lf 12013838499) (lf 12013838499)) (lf 14027448519) (lf 3293453) (lf 15704883306))) (node (node (node (lf 1400971) (lf 11543756840) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 828753601907441700) (lf 97318457409680) (lf 97318457409680)) (lf 119311441764553) (lf 3359079)) (node (node (lf 14161240211) (lf 1035937873914544200) (lf 14161240211) (lf 14161240211)) (node (lf 12416589985) (lf 7969930297422576746566) (lf 12416589985) (lf 12416589985)) (lf 61029808136231) (lf 983051)) (node (node (lf 7969822190145161576596) (lf 7674521149379438624776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 119310502125705) (lf 1666396739890462770) (lf 7527172385566955733016)) (node (node (lf 125355869642884) (lf 828750302298767380) (lf 125355869642884) (lf 125355869642884)) (lf 114912791199944) (lf 3490073) (lf 14228602964))))) (node (node (node (node (node (lf 548869) (lf 15704997994) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 6125057704176870785044) (lf 100617059360931) (lf 100617059360931)) (lf 1728595) (lf 3326235)) (node (node (lf 112709673787525) (lf 112157702848552) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388643) (lf 1044931881579446308) (lf 12282388643) (lf 12282388643)) (lf 977398781112287384) (lf 3441003)) (node (node (lf 5704458261) (lf 109959619477576) (lf 5704458261) (lf 5704458261)) (node (lf 1597507) (lf 1071984269159415896) (lf 1597507) (lf 1597507)) (lf 128108608643239) (lf 112155286634503)) (node (node (lf 1270031589404983306) (lf 828750301493461000) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 128107668906121) (lf 1859763) (lf 900803496411463704))) (node (node (node (lf 1597603) (lf 126457528238156) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 7969885233938512265236) (lf 102815948431523) (lf 102815948431523)) (lf 1531272257522516036) (lf 3473717)) (node (node (lf 1433739) (lf 109962706485320) (lf 1433739) (lf 1433739)) (node (lf 101717107957927) (lf 1071957877524906022) (lf 101717107957927) (lf 101717107957927)) (lf 1040471) (lf 3539321)) (node (node (lf 100615582834835) (lf 8412697199984778100822) (lf 100615582834835) (lf 100615582834835)) (lf 55530505183301) (lf 128108541542600) (lf 125356808634375)) (node (node (lf 2080595991) (lf 828759097586614280) (lf 2080595991) (lf 2080595991)) (lf 129207314768067) (lf 135805122822326) (lf 1026904286380720152))) (node (node (node (lf 11074183301) (lf 14362214486) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 891795194289618966) (lf 96768634421388) (lf 96768634421388)) (lf 119311441748119) (lf 3227975)) (node (node (lf 5435957257) (lf 8634031089679745056822) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276715) (lf 7674737344151785357360) (lf 105015911276715) (lf 105015911276715)) (lf 6778806339) (lf 963853892201398296)) (node (node (lf 48930482233367) (lf 125352782200932) (lf 48930482233367) (lf 48930482233367)) (lf 113812943986883) (lf 1957999) (lf 125352782102535)) (node (node (lf 1297054836638023696) (lf 127552476184584) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 1695823) (lf 3383707) (lf 983080))) (node (node (node (lf 7379382255801213173892) (lf 15436021862) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452267) (lf 891813892027105312) (lf 16040452267) (lf 16040452267)) (lf 5973401625) (lf 3342681)) (node (node (lf 1812111379) (lf 12483281016) (lf 1812111379) (lf 1812111379)) (node (lf 12819325087) (lf 127557308973136) (lf 12819325087) (lf 12819325087)) (lf 55531981545509) (lf 14362402902)) (node (node (lf 88520954912905) (lf 828743704423596040) (lf 88520954912905) (lf 88520954912905)) (lf 44535120453641) (lf 131407076245678) (lf 10201530392)) (node (node (lf 12013887651) (lf 127555697999884) (lf 12013887651) (lf 12013887651)) (lf 1712209) (lf 3260687) (lf 116560447045686)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163608428616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 7969741118750436147220) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14430150867) (lf 3293473)) (node (node (lf 918813498284261508) (lf 1053959967663112232) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837769598262853778) (lf 1071984265669754916) (lf 837769598262853778) (lf 837769598262853778)) (lf 1794139) (lf 3408241)) (node (node (lf 117108257235077) (lf 112158240014412) (lf 117108257235077) (lf 117108257235077)) (lf 5570617411) (lf 135805324288199) (lf 128649974317063)) (node (node (lf 120407194820755) (lf 7969714090555602108424) (lf 120407194820755) (lf 120407194820755)) (lf 1044953874766045320) (lf 8523817079) (lf 918817895323631640))) (node (node (node (lf 1409359877) (lf 13691240524) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 8781623037976501747732) (lf 129205167055019) (lf 129205167055019)) (lf 119311307530389) (lf 3522871)) (node (node (lf 1695879) (lf 116559776251988) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8781623047872106397734) (lf 101717107859607) (lf 101717107859607)) (lf 6107619407) (lf 3359103)) (node (node (lf 118209782161559) (lf 1026938370301657174) (lf 118209782161559) (lf 118209782161559)) (lf 97926681115943860034904130) (lf 1925227) (lf 963880280480464968)) (node (node (lf 253975) (lf 1044931879700398088) (lf 253975) (lf 253975)) (lf 1679437) (lf 25233924184) (lf 1409064))) (node (node (node (lf 319495) (lf 126458467762266) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 8781623039076013375510) (lf 4228259887) (lf 4228259887)) (lf 118211661586583) (lf 3457353)) (node (node (lf 10805715085) (lf 1026920779055136822) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454618) (lf 1071961177267748926) (lf 104466155454618) (lf 104466155454618)) (lf 6913024035) (lf 83571339624459)) (node (node (lf 48929945329673) (lf 128650914431082) (lf 48929945329673) (lf 48929945329673)) (lf 127008023044291) (lf 62129856929839) (lf 128651317035019)) (node (node (lf 1335331) (lf 7969930263337716285448) (lf 1335331) (lf 1335331)) (lf 7449747535) (lf 3260681) (lf 13423181896))) (node (node (node (lf 1138699) (lf 15704506474) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 891800691847757856) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 3440993)) (node (node (lf 10403094675) (lf 8634031099575349706824) (lf 10403094675) (lf 10403094675)) (node (lf 105015911309471) (lf 936857579513495620) (lf 105015911309471) (lf 105015911309471)) (lf 128108474425509) (lf 15435874315)) (node (node (lf 119307280490633) (lf 7969660047360073564168) (lf 119307280490633) (lf 119307280490633)) (lf 48933166948361) (lf 202317723713584) (lf 94568201568280)) (node (node (lf 6778298403) (lf 6493929535256949604372) (lf 6778298403) (lf 6778298403)) (lf 62127843418185) (lf 3227925) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 126457259802696) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 972878684514615316) (lf 22542605918217) (lf 22542605918217)) (lf 14698602707) (lf 3195179)) (node (node (lf 385041) (lf 8456634408) (lf 385041) (lf 385041)) (node (lf 169328146415636) (lf 1044931881713664038) (lf 169328146415636) (lf 169328146415636)) (lf 120410684874907) (lf 3359091)) (node (node (lf 954846693886673028) (lf 8634112170965712289876) (lf 954846693886673028) (lf 954846693886673028)) (lf 15235342531) (lf 135805189808295) (lf 119858310889483)) (node (node (lf 981871590588432522) (lf 1044925282630533128) (lf 981871590588432522) (lf 981871590588432522)) (lf 99740291179273090748661770) (lf 8523800679) (lf 8043744270026546003992))) (node (node (node (lf 2483134469) (lf 128657088397396) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 7674566193072293806102) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14295908500) (lf 3309887)) (node (node (lf 7600842271574581133446) (lf 119858311184474) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 127555698245674) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 729169) (lf 83571943604235)) (node (node (lf 7895918115861830975622) (lf 117656200806486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97926681115943860034904068) (lf 1630363545428901930) (lf 109960223506504)) (node (node (lf 12819112095) (lf 972878683709308936) (lf 12819112095) (lf 12819112095)) (lf 1495239061920104460) (lf 3195139) (lf 13690830888))) (node (node (node (lf 1368199) (lf 14630764634) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 891813891624452122) (lf 4228243495) (lf 4228243495)) (lf 9076770979996205891734) (lf 3391821)) (node (node (lf 11879456905) (lf 1026932877709574220) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 15570763844) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 1523719)) (node (node (lf 84122774184073) (lf 630578719186059272) (lf 84122774184073) (lf 84122774184073)) (lf 8486466154191170060422) (lf 69826438324327) (lf 12483493912)) (node (node (lf 3422904355) (lf 8781623031379431981064) (lf 3422904355) (lf 3422904355)) (lf 7449731143) (lf 3195149) (lf 14631141466))) (node (node (node (lf 614411) (lf 12483657768) (lf 614411) (lf 614411)) (node (lf 11216124826914795094032) (lf 1044953871543894048) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 8120901657) (lf 3391845)) (node (node (lf 12013723795) (lf 981894678385999944) (lf 12013723795) (lf 12013723795)) (node (lf 1564857) (lf 127557308121156) (lf 1564857) (lf 1564857)) (lf 15369781412) (lf 15704612970)) (node (node (lf 119309428072601) (lf 828744803935240200) (lf 119309428072601) (lf 119309428072601)) (lf 128107132035271) (lf 811091) (lf 8633895965198249279512)) (node (node (lf 94569074278532) (lf 7969669061156398088212) (lf 94569074278532) (lf 94569074278532)) (lf 101553901283135817486237712) (lf 3277079) (lf 12214845494)))) (node (node (node (node (lf 1335435) (lf 13422805064) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8781505944386189901844) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 3211569)) (node (node (lf 1302673) (lf 128655344107626) (lf 1302673) (lf 1302673)) (node (lf 65424633159703) (lf 909828290939273254) (lf 65424633159703) (lf 65424633159703)) (lf 120410617757850) (lf 3424633)) (node (node (lf 84022336846697872777953286) (lf 1053958869493825620) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 46734143692867) (lf 9076843046387410583718) (lf 1053942375476805639)) (node (node (lf 2214846491) (lf 7674593206973476683784) (lf 2214846491) (lf 2214846491)) (lf 129206375243971) (lf 7986798647) (lf 963853890657894424))) (node (node (node (lf 10000343173) (lf 119861129461846) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 101165136642070) (lf 97318390243469) (lf 97318390243469)) (lf 5973401623) (lf 3227973)) (node (node (lf 3288473613) (lf 128654404206698) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 972878686393663536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 193519952724000) (lf 126452897726475)) (node (node (lf 18143619768341) (lf 1053962168028708954) (lf 18143619768341) (lf 18143619768341)) (lf 98531217785703672605851654) (lf 130857656139946) (lf 117656804851798)) (node (node (lf 855771900802187414) (lf 7969849198544423469064) (lf 855771900802187414) (lf 855771900802187414)) (lf 114362968260748) (lf 3350935) (lf 15301640232))) (node (node (node (lf 79790579942186610048679940) (lf 15301804132) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 7305658338692754096160) (lf 11879702695) (lf 11879702695)) (lf 5973401685) (lf 3391829)) (node (node (lf 14027202705) (lf 125356808732772) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 127556637884486) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15772442819) (lf 13422362635)) (node (node (lf 119307817394327) (lf 5903624711100845686792) (lf 119307817394327) (lf 119307817394327)) (lf 44535120453701) (lf 131407344877774) (lf 125354526933016)) (node (node (lf 15235063971) (lf 7674593209172499939340) (lf 15235063971) (lf 15235063971)) (lf 16040730831) (lf 3326221) (lf 1409136))) (node (node (node (lf 1663115) (lf 117660227125288) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 7969741127546529169444) (lf 1466419) (lf 1466419)) (lf 119311441764505) (lf 3424615)) (node (node (lf 7748434236364146507923) (lf 1053952271484534856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515697) (lf 1044949476047454278) (lf 1515697) (lf 1515697)) (lf 13208400242012121219142) (lf 1138808)) (node (node (lf 7969822186296669536392) (lf 7969669054559328321544) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 128106595147913) (lf 2023651) (lf 7822320290746845429784)) (node (node (lf 56628540153895) (lf 7305631310497920057364) (lf 56628540153895) (lf 56628540153895)) (lf 941365585509941392) (lf 3162395) (lf 14362820694))))) (node (node (node (node (node (lf 286739) (lf 1523824) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 6493992585651732906004) (lf 127005875298467) (lf 127005875298467)) (lf 5839167571) (lf 3178785)) (node (node (lf 112711552868493) (lf 112158239719464) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 972878685588357156) (lf 12282388627) (lf 12282388627)) (lf 119311374647448) (lf 3457387)) (node (node (lf 5704425477) (lf 8412679180088710447180) (lf 5704425477) (lf 5704425477)) (lf 4765294659) (lf 135805726957799) (lf 112155286634507)) (node (node (lf 1270064574955216906) (lf 720650711733633032) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 972891882211819656) (lf 1728691) (lf 900803496814116888))) (node (node (node (lf 7158066364012550996100) (lf 128656551526476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 7969903248337021779988) (lf 129204227498147) (lf 129204227498147)) (lf 1531272257522515988) (lf 3506485)) (node (node (lf 1695883) (lf 109962706534472) (lf 1695883) (lf 1695883)) (node (lf 101717107957911) (lf 936839987327434790) (lf 101717107957911) (lf 101717107957911)) (lf 712735) (lf 3187075)) (node (node (lf 118207768879251) (lf 8486484176279750525014) (lf 118207768879251) (lf 118207768879251)) (lf 55531042054213) (lf 15638249700) (lf 125356808634379)) (node (node (lf 4228112411) (lf 792708305771692040) (lf 4228112411) (lf 4228112411)) (lf 8043708269824413548682) (lf 206716307161176) (lf 1035911485635477528))) (node (node (node (lf 1105927) (lf 14362280022) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 936831191234412566) (lf 1433647) (lf 1433647)) (lf 135804250415303) (lf 3260743)) (node (node (lf 3288604689) (lf 954863184077553718) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 8781541988576371720240) (lf 105015911211163) (lf 105015911211163)) (lf 6778806307) (lf 963853888912556043)) (node (node (lf 48929945346057) (lf 1053968764695822438) (lf 48929945346057) (lf 48929945346057)) (lf 127007083520195) (lf 62129856929895) (lf 125352782102539)) (node (node (lf 10805829785) (lf 7674737322161552801800) (lf 10805829785) (lf 10805829785)) (lf 5436465227) (lf 3178761) (lf 1032232))) (node (node (node (lf 900799099506311300) (lf 15436071014) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 936849888300892192) (lf 12819226791) (lf 12819226791)) (lf 5973385289) (lf 3391835)) (node (node (lf 1812127763) (lf 7822338331533634011208) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 127557845844056) (lf 12819292335) (lf 12819292335)) (lf 195719848542276) (lf 14630871130)) (node (node (lf 101715631349909) (lf 666607516205088776) (lf 101715631349909) (lf 101715631349909)) (lf 48933166964745) (lf 1076488969238724782) (lf 10201579544)) (node (node (lf 15235113123) (lf 1044953870201716748) (lf 15235113123) (lf 15235113123)) (lf 62127843434569) (lf 3293455) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 8781397857995132813332) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698586323) (lf 3227943)) (node (node (lf 7527046280383705464964) (lf 1053968763756265512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417829) (lf 828755801064947750) (lf 417829) (lf 417829)) (lf 6107586635) (lf 3441009)) (node (node (lf 83572884127876) (lf 963886876543598676) (lf 83572884127876) (lf 83572884127876)) (lf 6644359235) (lf 128108608413863) (lf 8456044555)) (node (node (lf 120409073901723) (lf 1044923083607244808) (lf 120409073901723) (lf 120409073901723)) (lf 1663051) (lf 8121147495) (lf 7896161310237346398232))) (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 6493974572352735019030) (lf 129205167022243) (lf 129205167022243)) (lf 14497259730) (lf 3162431)) (node (node (lf 1433759) (lf 116559776301140) (lf 1433759) (lf 1433759)) (node (lf 135802102669463) (lf 7305703380186586021930) (lf 135802102669463) (lf 135802102669463)) (lf 8523571287) (lf 3383707)) (node (node (lf 118209782145171) (lf 1026938371241181270) (lf 118209782145171) (lf 118209782145171)) (lf 97926090784102505085681668) (lf 61030076604459) (lf 1035937874518523976)) (node (node (lf 516127) (lf 101164197117960) (lf 516127) (lf 516127)) (lf 44535388921925) (lf 8523735103) (lf 12214255656))) (node (node (node (lf 581639) (lf 128657491050586) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1071984264730230806) (lf 7449485359) (lf 7449485359)) (lf 1108004270019068102) (lf 3162443)) (node (node (lf 11879456909) (lf 1035927978309894198) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 108863999754308) (lf 104466155389082) (lf 104466155389082)) (lf 15504023779) (lf 327687)) (node (node (lf 48930482233353) (lf 128651317149802) (lf 48930482233353) (lf 48930482233353)) (lf 127008023109831) (lf 69826572574823) (lf 10200875032)) (node (node (lf 2617548835) (lf 1044949471886704648) (lf 2617548835) (lf 2617548835)) (lf 5302214727) (lf 3293449) (lf 13691617356))) (node (node (node (lf 106507) (lf 983152) (lf 106507) (lf 106507)) (node (lf 62125695688745) (lf 936836688792551456) (lf 62125695688745) (lf 62125695688745)) (lf 66526426865689) (lf 3490145)) (node (node (lf 12013707411) (lf 954873080219074632) (lf 12013707411) (lf 12013707411)) (node (lf 860289795624386718) (lf 972886377069330500) (lf 860289795624386718) (lf 860289795624386718)) (lf 15571132642) (lf 15704342535)) (node (node (lf 119309428007061) (lf 1044916486537379848) (lf 119309428007061) (lf 119309428007061)) (lf 48933703852041) (lf 202317723467824) (lf 7527091320773662916632)) (node (node (lf 6778331173) (lf 828744804740546580) (lf 6778331173) (lf 6778331173)) (lf 7583965261) (lf 3162391) (lf 128655075131446)))) (node (node (node (node (lf 1597573) (lf 128656283091016) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 127555698065428) (lf 26940786663433) (lf 26940786663433)) (lf 14430134467) (lf 3260715)) (node (node (lf 81605370723245044590002182) (lf 100067101884470) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 855785095410728998) (lf 1499191) (lf 1499191)) (lf 14698561738) (lf 3252619)) (node (node (lf 116558232961156) (lf 1035944470044786772) (lf 116558232961156) (lf 116558232961156)) (lf 14161633475) (lf 9076870068535266394310) (lf 125355869110283)) (node (node (lf 981886983952621706) (lf 828753600028393480) (lf 981886983952621706) (lf 981886983952621706)) (lf 120410416455883) (lf 8523800663) (lf 8412679151501408124952))) (node (node (node (lf 4630618117) (lf 14227996756) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 7969714098252183502870) (lf 97318390292645) (lf 97318390292645)) (lf 14497259668) (lf 3350935)) (node (node (lf 1187857) (lf 125355869323364) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 8781541985277836836906) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 729121) (lf 9060024331)) (node (node (lf 7896026202252887867526) (lf 117656200872022) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1630279) (lf 1630361895557480490) (lf 1053954470104891403)) (node (node (lf 10671579287) (lf 127555697967112) (lf 10671579287) (lf 10671579287)) (lf 1495239061920055308) (lf 3227907) (lf 14227767336))) (node (node (node (lf 1630343) (lf 126459138850916) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 127555698114586) (lf 7449468967) (lf 7449468967)) (lf 1108004270018969750) (lf 3178833)) (node (node (lf 14026940553) (lf 1026937275756085332) (lf 14026940553) (lf 14026940553)) (node (lf 69823216672815) (lf 130854232637508) (lf 69823216672815) (lf 69823216672815)) (lf 15772475619) (lf 1523847)) (node (node (lf 101715094462613) (lf 7305541231908302716936) (lf 101715094462613) (lf 101715094462613)) (lf 8486466157489772093574) (lf 61030076833839) (lf 109961363914776)) (node (node (lf 11208532131) (lf 1071984263790706696) (lf 11208532131) (lf 11208532131)) (lf 909391) (lf 3244301) (lf 15302230116))) (node (node (node (lf 1155211) (lf 128654404042792) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 8781623044573571514400) (lf 11879702701) (lf 11879702701)) (lf 66526426767385) (lf 3424613)) (node (node (lf 14161207443) (lf 8634112164368642523208) (lf 14161207443) (lf 14161207443)) (node (lf 1564849) (lf 127557845057604) (lf 1564849) (lf 1564849)) (lf 15571132580) (lf 917515)) (node (node (lf 119309428007049) (lf 675614715459846152) (lf 119309428007049) (lf 119309428007049)) (lf 114912455614601) (lf 811059) (lf 819738702581776408)) (node (node (lf 125355869642914) (lf 1044917586854330388) (lf 125355869642914) (lf 125355869642914)) (lf 114912858317001) (lf 3293463) (lf 13423296584)))) (node (node (node (node (lf 1597579) (lf 116561923440716) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 891794094777991188) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 1744981) (lf 3244337)) (node (node (lf 1433745) (lf 12483657840) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578662) (lf 936849888703545382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 120410617757850) (lf 3449251)) (node (node (lf 84023517438318590189256710) (lf 116556286525524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 55530236715075) (lf 9076870068535266164902) (lf 100064014286855)) (node (node (lf 2214846487) (lf 7969741112153366380552) (lf 2214846487) (lf 2214846487)) (lf 129207314784459) (lf 16577781975) (lf 963853891194765336))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (node (lf 96768634470564) (lf 936849887629803542) (lf 96768634470564) (lf 96768634470564)) (lf 48934106488855) (lf 3342661)) (node (node (lf 5435957261) (lf 900819989488533558) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 127555698294832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1859683) (lf 10201653272)) (node (node (lf 13745439023113) (lf 119855224062042) (lf 13745439023113) (lf 13745439023113)) (lf 98531217821732469624815622) (lf 130857655943338) (lf 1035947770391609434)) (node (node (lf 1318945) (lf 891787497708224520) (lf 1318945) (lf 1318945)) (lf 114362968260748) (lf 3482023) (lf 15435874344))) (node (node (node (lf 79791760533807327459983364) (lf 15301853284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468655) (lf 7305676353091263610912) (lf 16040468655) (lf 16040468655)) (lf 48934106603593) (lf 3424597)) (node (node (lf 7674638256168252833928) (lf 125356808847460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11732696719070564040734) (lf 1071965575314260038) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 15772442787) (lf 13422911560)) (node (node (lf 101715094462601) (lf 6051198663690790535176) (lf 101715094462601) (lf 101715094462601)) (lf 48933166964805) (lf 131407344877742) (lf 126454038577176)) (node (node (lf 11476983971) (lf 7674638245168773726220) (lf 11476983971) (lf 11476983971)) (lf 13893198023) (lf 3162383) (lf 1409144))) (node (node (node (lf 1206973497100812292) (lf 128655343566888) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 450611) (lf 1044926384021225508) (lf 450611) (lf 450611)) (lf 119311441666201) (lf 3457383)) (node (node (lf 1220629) (lf 1053952272424058952) (lf 1220629) (lf 1220629)) (node (lf 1515681) (lf 1071984267951456326) (lf 1515681) (lf 1515681)) (lf 13208400242012121219110) (lf 1106046)) (node (node (lf 7969822190145161576584) (lf 1044917586049024008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 128107668971721) (lf 2023635) (lf 7896107267041817853976)) (node (node (lf 88858040197222780681601030) (lf 7674566191972782178324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 114912791199888) (lf 3195163) (lf 14631256154))))))
set_option maxRecDepth 524288 in
private def p19729 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fc01b8b7a832f064c0cb80fb092d2ed601f838500cd2ece1c0806a8c3b137c30e4bb189c2162218ac315062616225d7c3db06a52eb61bd80649757014c0dd80b4975300ac1b583b3174f017c5d2cb790101055e02280eb02ae043a5d1c4d109dd2e8612f827a973f094c2f14b9d85060b425cdc2e501692e662b28563172f135c2a04b9588f62e4e206842e97230c1c19d4b8b8376014c5c54b8f826a008c1a846098baa18225c3c4d10a812dee1d9808096bf0f6c1a84b538a120d62006c11f0bea00321fec3db07f92cd606684008caf177c32b4b2d88460422357c30706791aae1ed83588d5306ec353c0eb0265059606981650d3f00f45ab463381b60ff215ec1350b460ada15ac2b50b020af230bc6170c660b62041c06f01051a5e02b8b2c8d2b01bc5bd4693808a2cd2344c057170d1a1e0cf8b52800f067c003468180de2d7a33ec04503e90186024806080bb012402e405f8092017a0c4c07103110cfe027833e867b013c19e407f80de01fa1cac07507290cee027833a8687013c1a14341809e0d020c3c071030d080e026820284030134100411f8096047a090c04b02410476025811c872701d41c9408180de0202031c05300c519de34f867c8c571a7c31546718d3e19da32ac6ab0ca916de34b85b68bdb1a5c2f645df8d4e177a2d9c6a70b65193e353864e8cdf19c433746618ce2198233fc6930d0d19ee349867e8c9b1a4c32646798d2619e22bdc6af0af519a635786808ccb1abc33d46378c6e199232dc6370cb518fe31b863e8c771a2433445b58d5216d22dcc6a90c7515ee34a857a801b16e400645b78b6e00322dac5b5001916ce2d9800c830b06740c24b8d819600ec5ab4b7580aa2dd259fc07b167d2d0603d8b409677011459d4b1b80ae2c6a1d3c07d074d024603b8090811f01dc047420b80aa082a1d4c07d0751083e02a820e841b0154106421180aa084211ac07b046908c603d8230846701ec1194b1980f62c621a9c05706a504ce02981328273014c09c406580a20192035c05100d5023603b808c811701dc045413780a604da09ac0530269019e0288066961b01e4586419580f206520c9c07903250d5602b835486af015c1ab435180ae0d42594c31116512c7e01f8b1e971709ac5b64b6f80a600ec5b74b6789a60c6a0c2c07101ca061230ec4dd004d18560618b66895b187430a41ff895e12b40ff82de86b3015c1ac466b882a127231ac66b0c69194e31b865280c700f403145fd8ba61a9c2fe4b8983de2c5a2f2c051007e019a04bc5e5012d2e1e06e83db0169020e5b2808280c705540314b858c82171a5c1cb390a412d6632186518d52194244ac07b04b602d2449c09716b2047a1d5c07d0755224644888930aaa22525afc02b0105195e32b83f48bd317a404b4b538092050c08f461181d6045a2efc5df012d07fe5c18096800f050c0608217049601245af866b0c2207fc003800316a52d7e02485cf0bee2d7a16ec5af05b92e0e2f286338d1218ca5aac00d012e2d542da46198cd6186231ec6970c79192e31b864a96cb2d9404b4b81808608ec5bfc1d903e917862f0809696fb2dac0e24b7b809202e403f805f16f3172c2eb4b778812109210fc073043d176e30c866b0bb51d863b0810510692dd612e820a8c271a4c3094b738b1a16a2333c6ab0ccd1a7634f869c8bcf179c04b465d8d5619725b8c1b905dd2dbe069815b00c52db61ee80b496c7032c5b142ab80a606ec15581328c1f1a5c3074b6b8c16172e34b85ca96cf013410b8b6696d3050c0e241238096025c5ac812296cf00b402e45d58d5217525a8c4e90af62d443394b658bbe1a9c2e94b6380ee00ec0454b618a92219a2dec64b012e16f42f445e38bc6025a322c6970c892d7e02e800102391876354861c96bb01f45adc3d90169188631080968be71a5c2f94b598be61a5c2f146218bca17d408e45bb8b7618822f7c6a70bdd180e344860296af014403145ff8d5217fa320c6a70c812d5635485e0969b031c0e28097169a181a0cbc079032d2d4e08e805d0bde1a9c2e345eb8d5217aa5a8c6af0d291a0e2dd861083f71aac34141f783ee00540fd419980f203cc0cc4b4f84e6186e04b861b169b1a9c2ef4691813a027c177406980a201a22dfc5bf0d2117162c685c50b612c4600b802503e91ab61f283ba8c5b163458845c38b8618b20f0c1e103c616222e2c5c50d592d2e09682ba96931a6c311c6ab0c4517162e286990b552d1e2c685aa968b077401346298d5e18a232fc409084d17ee34f865e8b8317042fd4b438042008c2704b4184c608c259fc261046519b61cf83ba88071a7434f866c87f70fec050840288bf117c2038424967b076c0ec82d0967703bc08744578622115a59cc07d07be0c441d54b3781d6043a59ac10f004207e2317c6a70c5d2cce05080b103952cc602b83530b3e0d42597c6470beb1a242fa4b2d86a6140e281850d0b112cae05380ad004d07760ed81dd0b112ca602b83df06a12c9e0ba848a964b15f42c184529647034c0d9815b03952c860b4848a963f014406a8066963b097c2b2445780fa0f7c1d3445188ae15fc2284b1b87b60ddc1a84b1983be08c258bc5a909d22c5634d86758d5619d2589c39109252c462d485b10d322c3e35786ac961b03ec0ca4b0b88e216b2584c5930b552c1e2088413004d) (ReplayFast.packedGroup 6 0x2c9c244842d15e526a61ae899c934f269c1ae89a8943f014c028897712f70d744bd429980a20a62187cc210ad5045665f8a1f06d60c3c0b3835b00ae2b64511811515f9001e14d8006822b05bc02b80530032003c08a842d091214a42cf8458943f0c3c0b38057159e287c65f805715da05bc53784b9155529be054809b0395266e26784ee8d8b1a842d6430f861e0d941b0835b00a6330c36281431946291a362cca305fe29ba187c36506b602b404d8057198a0d6c0b3836106ca0c3c0b78cc6861f0d6c1b08365015a026c2008a2106c20d94056809b06b6059c653844108022bd4362830f00ae014c2cf8459085a266a653c0ad0136014c2008a4695e711642d182c295c7014c02881a3035a25c24b4c54f09f91c2e2c3858108b11b0636089b106da2b3a360c36706be26ba14ec5910b55059e0288ca7197e2b8c4b4829d0e16059c4e6835d1385059e3858c1f06b601441b186c102ce32ba385c05700a2271c25a89c8853b307c02b805314520a74579836f14922b1421e870a95e7015c57d836b15dd28a61b08367135b0d94579470b842e1c2a4b4c05712d226b4512836f144526b61b38365145125a602b8051135a25a2657c4b71315329e1ad80ad01360bf42008ae380ae329c657836706ca2b8a657cadb06de2b62653c05700a226c44da836313652aae536836514dd266e0b78ca6861f0d6c294430d995a32f214ec05700aa2aac4cd8aa8853332bc4b5412389f6095c2f1864506860024187830d02460a7414c85a70af61a624d6c96d06c625aa4d0c9ad1341332629585290a3f133c27a451b8a3e15f428d4cc799462882662c40115b22b461b08ad099870d6c65e836119832b4465fc35b194532f602b8ca315b127f602b8053146604fc4fe4cbb881a10d265cc39f0a7532de1858392986b069461a4cb5995a26c2659c03100be0cc42dc85c8995f015c6578cb186ca0dac50f4caf80ae01444b3c96906ba259a4b2c05300a22592656c36506d62b3a655cbcf01012f161838bc49337015c02a805106c60dbc4cd472d842608544d546c18d821194239872c8d831b0423086c49463015c029840d08a927be2dc832e92cb27bc518896500a6014409e89749463014c4f78051130927be5188143029227ba518c9fb027e28c2654c97b027a25aa653c019001e04524d6c213135927ce0a1814913e51b8e37186be9503085c10a8a80994b133c28e4ca3815a026c2004ca1870a01aa002c5cd0c8e0d9419d800500bd2f2e0d08bca993f08d4647c28305992dee0db844902c204d22fec0bf035212445bd85fd191d3276183835f0675326e231883e9933095c1004c97885e045264ac03b01960192649cb2b06a532461f18352991f03940c44c8d849e02f42f14c8b83c2082a16ec1af04b20b72644c3190b11321e00a810e990b054c09a4c83872e2efa640c0cb00cd31fe02284f48ebb1d7408288308dc704143714c7d8d3619d42734c7b8b1e169a63cc40d0d57168c2c4438b87161aac1c64c77807a01a263ac577052931ce1938c718986139a637c32509cd2d265a482948c4f07bc14a86250c4e19e433084e90aea109a636c327084931ae1cf83c098b7133c62d4c698b46113a633c4c30ce619a42984c658a8e13242984b9780fa01ec5cb4c6384da15b256fcad713720d8456f4c61932e2a641b08a9a98bf2a3c54e852f1549317607f829498b7148c2774c5987da15aa62bc07d00f2126a62ac5450b61314e03b801100f600740fc824298a301dc03d8240989f164c2d44c4d898613a2625c07d00f2103c24e4c4980ee01ec1214c47802200740fa4c4580560172280c5010b11310e2df856a9883004400e81f88b87170c2d446a58b260a842d585c38b861a925d3c02b174d16f62de833a987f09840ef820c987b097461c41e583ca079c2c44c3b80e609242f34c3983ae083261bc04d039e16ca61ac0e7112530ce60283aa986301d41e885de811f033c11c808e985f16542d84c2d95a60dac5714c2b87c60d5a614c1d90461309e4f28033142d307e0298c1e984b2f642994c238ada30862df86a08bf717ec3424bc397860cea60fc05708a1307624883929837180c2ec8080965b00e45964b398a7a2ce2449c04b11253066069817300c9305e26c8c158b421622609c0a1013e158a608c279010e0902256c24904e612b410f42758ad209d25fec3df17f9303e2998c0d85aa08741654c0b85c20a0c1654c09898213a2603c6650ce52d462608b50980b105424c411981da064a089c1190026044a601c5490b613006207842e97ff03441ff4bfd86220d4a5fdc6710d092fe62c284f48863103c21844258cba19d427385750849101e203865d08492fde207843497eb04b45f9c5a308b12fc62d182b897df10342184bed8b4604b415c4beb84520b4229ac5490a692fa6268853a97cf0e7c24b4be589aa134c0134be3881e125a5f0c2290a792f7e11482ca97bb01d403783b497b701d40398bd697b31a7434243b587de0ed25ebc4c30a6d2dc613182c716e12f5603b80cd01692f4e00981f48c130714304807e97a301140fc4bcf8baa190a5e6c5ef0ba52f2e12682d89793135c29d4bc7849a179c31a82d8978b00c41b0833d17872e1402f4bc1807602325dfc415092d2ef60db80f303252eee2228496823b06ac14d811c977303b40d88192976f)) (q (ReplayFast.packedGroup 6 0x1e4e23a8792853f166414f4aa78f0a119c3c848eb954e23ac6904d239a2e0b2a690c90f08c223ba467c58d0b26163c4674d1f8992151c2994d1d859a0b3c03d8d169a3701e403d82ce9a3311d423184710efd345e144828b004d333666683c09a2b03442004d1384b608ca683c28909aa1622617c54907de341a187c30f168d303e2648555181e30ba688c5490ad5343e240843699270b8414182bf13b20b0409a469d89aa133c649468f8d1e1a742d44d0d98462dca685c54f0ad534261f88d07861e2dca682c1dd03e9340e1bf840099d3302c1708ce891a716342c988d29a03010404549258946249267fc5a109b6162267ec2d1059a098c1194cfb850631e267cc0b1032933de2c282ca99eb167c2c44cf3881e33c60228434884b0ca4212487b83de21ea332c6650d3133be260858f162d33b62d082ba99d712542c44ce98c422762673c59f0692113a644c3171911339614182e10599338e021808c99c309b412043198632138266fc1ef181133762cf851699b70c441ef83a899b30b4466bc2cb0372065266ac0890481334e1ec842f0822103c1d54cd187b21002667cb07085d33361d583d907851e0623884750f012496252892498e31a143388c70999703b40874733822a1cca663ccc909ed331621784350902043a661c27f052933061fc80b4997f105c0134cbd825a26f24d4c58f13523192657c5830afa113a2e2c54f0b89329e15c8ca3836e03cc0ca4ca18af2109a64cc0db0801158e1f08562991b1a6c2d645fb8bf6109a642c1fb19031a342b54c7d87e215aa61dc4c313a1245648a891a986f0bb415c49158a9e245247cc5490aaa23e25ecc5490aaa245a5e5c1050ecd23ae231847111d52f06013828b175310642c44b7b883204bc5f94b3f884a1a6a32bc0c90cad2c662618b8895e730b44da4af1802e07e2215c469085523f62a3891888bf0c9c22f48f791ee23f2571c5490b892b3e1fc83c2958b07cc27a4ac38a9e30ba4fdca13097227ea55acbd90a692aa60ef826104692a9e233846908ba23ca3c7c4630f1d29c6132856294df045436d4a6d818e01fa4b4c59512d10016062800494c301bc6464275819209d216fc25105bd16d61f285b48d9303943644a5f806601fa52ec0bf17511ad6128821e8d2b00ac34a43c7878e1ad23a4c0330e9129660d98c84946703cc5bd468181721a022fbc5050bed28a601d8c80943f098458c49fd83ae082a4ecc283056d27460f784e8937b11fc22849bb84ba08424d7c021002607e24d5c1d7041d26a65ec85aa934f15bc61085ac9333161c15d433f860e0cfa2b0c3e104ca14e42b0452f95c22ba42978ab48b2f166c2c88597129516d61b285b491f723dc47d854711fd23de2a7854911ed1cf60b083811929032e0658bc08e731f3c3eb83290fa11ae620784988d6f136c01346b586120ebc1c942ef85a20bba315c509192118860ef8b3e8abf1eb40f787d68abb1574059855e8c2b08a411f429f8a9e16c4358862b0cee0a7c2bb84fe8bef15f42c181e104ba083219cc369076600dc1e4830708ca327432185b908d60cba186c0d519410bce03580690142005c1a841678b1e130463e85a8823b13ec64c4115822a059c65f8053143e0d841b28a46822b0474179811506b6122424580ff19750bee30f8272853711642414175833e031c449411d997e059c17d80510c2a269c179830d02ea2b3c08a84b9067205d4567813b01c6188408e829b0bee18d45e5462180a20bd44dd4619843e186461d46098176182230ac2fd06190ce602a80511352266217dccbf02ce0d941b0811505e60c340ba813b00aa0bec553819f01820d841b280e3008e0bf45618615042e092c2e385cb0d6e178c2f783390d0d0bee1b0805715550bce1ad80ad013610041798a2902cd0bce0b3811501fe0bcc21f82fb08e21cf217dcbef08ce1ce2179c2f306b6328c028898d09722732179c30d02ce32fc08a80e3135e01444e683c900aa01444cf804705f60bcc4d589bd0496032414d81ab0c421ad416086b8935f014408a813d131a0bfc18649898afe161c15f430d80a20c3465f89b302ce1aee1ae89ae863b06b4220811e861b059c1b083651981059e0b3831d00ae0d6c186431d85fe0c722dacaf106d62bf218ec0571312299418e82fd14c10c7608a898902ce015c0298a3301c603fc4fe805514ba18542e385c90bd61754061802d008e04244e88a7314da0c8c18e80810b6a276452f8b8114b230dc03a86bb077229c24e8c05707ca0dac5554989997e26240b3811502920d6c02b805500a612e45548a49158a038c30a85c70bde1a1c2308afb01c6052401685c70b9217bc2f58687021210e420f8482933b173c2dd827293130bf465f805709722b620b3c05100ae26c417f898906b6328c0b345b580e6074c2da47498176020239cc4710e711b2601981088d7b17b430045fd807217f214cc4ef0387160c21a411586b602b404d84010229048e2458cbb0911045608a805700a2048c4d889af06ba26ca091c11500ae01445378acf0246059e25c89c68247045414c816702de0d6c02b80530912122c21684590b3e2bcc5378acf08722b8c22d83d3143e12e402a8051008e26744e884fb0d921d2435e81c302452bce05680ab0ac92b3e02b8051130f261c4c5835d131129be02981150532059c0b7835b00ae) (ReplayFast.packedGroup 6 0x3741e14db99b7208946914db9804e064468e4db789a2008c114828b17c22e1c16883e103220e9a6dac07b00fa2e1a6d9c2290c2a033e12180cf011936c626a81f109e936be5bc86809b5b038c0d6811e9ab7217c6a1c1ef0f8d30960f787c4970b2e143784bd18452302a100c24b04012a563208638835706ac51b4005818a0012542c10510711e563ca8d5a84eb032413a4a7f8b420afa4d0c4d70a7916762ce8d42933b13242a38c248cf309b433c48ad915a009a18bc415062d26564ce89a1132926764ce8217042a2a124ceca7f04322a5244dc1d717a100be01782191339115620685a3025a115243ac89b03de21d2299c5490a6536ae67582d09b53011459d810f03220b3217dc60f05f5369e07680f1093136961cd831a9b4702e40304da184ca08d26cfc3db06ad36765448abf04262a8a347cb5f002e019a02ec68f0add00be017805c9b372f4c0874d998042043a073c0e7023d365e5cd810e9af70794118419783720b1c0cb4d73891a06526a7c1e51681017610c805c92e709542ef477f8056017a368c43f0efd186e368897312c509d6127861b04e9327631f85dc9767035c5d94811903a128c4084c8583be09841054c8181e635ca59bc03d166d30f61ef831106b117de2fb8c3d09e90a8e025804d054531961cf849c84d303ac09b421184d208425ffc12d02fd2dae2a48c81189912c6258809696b70f2c0d78d4e8c2f071c174830289fb10545f3421f874a125a0e9c5490b1a13245b9862d0d361a840d781fb0cf616fc27e804f03a507560ea8617043d19e626186790cfe31942744531990a14c2538c3b917fd27b62488a5092cb13ec56e47358cea1974275829308511cce0d8807901b62d6a107c1e1041d1cc601680e5018206246bd805e8e5f06b421e8a368dff0f4c64e46f1879e0c2c19d46e581ca06740c446db8a7229c236bc0d107b20ee40468017074d1b460a4814313d91afe268853c8d07135c5f042038d06080a023c0470b8b1b9425286fe822b03040e28b6b00bd02b61b08af48157120421740478156011c5ca8732808f02ac2cf8115008e2e543974047815615fc05681150e6a10bc0238730815b11ec60f40ab983e168c00c800f022e0454054809b0db611fc0e586bf05862592023c59f015a02ac2b2858b08b616ac35085bf0cf61a6c0fd857d008e17140d781d30de21b5c5f086d0946311ec5184d9588822a6a6c9c4811801263e09f813d131d36462c2857d057531966a381eb043a08fa203c4070d35070e0e184f4978f2f841148cf683a7153c2c78c65099214cc6858d0d07a213fc0e980c90c3129b60198a6c84eb093c13a42df834e0b7a5e1c13d1785297e05d8a5e94b303ac52c41a183422f1a5e1c19f146d00161b5803100bd000e02e8003040100060a1800506ca17d4343800900022f0a6c7c03f1689363613c82770169362e01e80649b1319d42754d878a8a15aa476c46908e223b26c2c245048609dc11a4d838a7a287c2904d8180ee01f41e0493d97fa2ebc1dd48ad914a22b2499c933094224f26bfc4d309dd25ce0a4813d12e535f62c2857d057135ee2ff85c89af313540f884f09257128c4954d3b882e0c6a4a0c5a31a75165e2cb89409aef104421a4ba98b3e2ea26bac07900f60b42634c8a50d5710543554bf597ea31a212dc25b04be14f26b9c1b7026935c60db80f302652f4e0108bd29adf134c27a497d92fa28044b6814313e928de071811e92fb26344be8149146d263609e813f131935b61318234862f0c5c1d34ab385760adc0dd81349563160c27a49a39562268c1b08ab29ad726d455e8217154135a6133820c986b110461a4d6787360eea15ec2bd0569356627d8bc4950300b402f49919ab226445408a7a9ac70aec45ac0f70b1122b62d18ba8914711a445148a5850a359a233c8a508ce22b2459c8b3116935666b18d589acf0a1c0134d6584d20832690c46908ea1df2553c3eb097924ae252892a91df34844778aa69ac7086410989969ac326dc55f8d5f842e2a8a482c5a308320a1c2c448f1920a11a447841bd825606f25a5c5a31695357609682b497eb122c5fa8482920b241423389229ab71e8c25087a09ab32a4454089a49aa704c45f94b9b81de03c42c44a4781ea11524a0c58f126124d649584a5128124a6494893485c70b8c5cd4a459aa6300a4bbca4712ee0d945224d578afe10ba6aac4c30a61354e6068d469aa315246118b46990319d464048b1916e129445846b78b3e162426c86b69167128445946c58d8a13a26a7c24d01922d3a6a6c47b17dd352e20b84d919e912b606484ac9a93193c2e946c58cf21b12638cc711a8d24fe49f85ac8c33092430c4b158b4e24fe58a8c4c8ed7130c4e8876a9253128c2528928926b24fc25089348f2b128c25287949a8f130c2994d45899216742a38d4383fa13fa644c3e119120eaa660c3f7198135061348c8a9a7f0fc44d348ef88e623ba69ec0f7026d1ab61c786ac9a77105c2c44d398a92343269bc38f077534d62f586429a6707ec5878c0e9217151c4854d318c4234be15482ca9a5b0b5456144f38a4613ca610cd0b184231ea66eccdd1a5709a410543b78c120eda694c1d91a25349e2d9863906612c4e1608bec854309fc150440988122c4a692c3ef1a2130562678c149a4311ac5534c25984a16a2478c47111e1))) (q (q (ReplayFast.packedGroup 6 0xafa14fc1fd053d258e17a82bf0b0e2fca10aca0912c608545034a7386c229ca4e4c58f0a8e2722049c09300bd267e02b805500a625245f944cd8b062f9a265c4cb099916d610c899e8a3b08bc16840ad8b6a273c0568afc8a2f16142c085870a3a350428b49cb8a7615041328d7a84c7098c6c745b58b6a371c4e543e78a960f9c2b54d079a0e2f02720c4d503ae13c2576c03d00cd0f361ed840084eb0f3413a4ac787be0c5c594465987ea19642ea8080956f0ecc01b835d060e1abc54a8330955f2adc5638253155d2ade124824f156d232e2c888ca921f2c1c21a48ad928222b222ec90f08b918c60388aec85bf358c21941a7834e0b7c31885ff030d2c562c88b149c7f162420ec41d0836009a71ec075034138ee2688dbd1bc115ce32e8572933b163c4ce4e399bf20f845f04dcf808607e24a2c26d1b9d24b649684a5128938de26f82270a7938961148240995f160c7128cae979f27345e78bb69473068c0d68a3893e31054229496595d22594551494b93e21d8a2b4c3cd0ad1248e23589228f0b10fc3784465887234642328784928f251c4a54b59996e2d643784e3584521afa479cd190f3e11cc4794e339c321482718c413021d2ac6558842e9c5f089c26f81e89c5b0fbc2b74e2b881a11f42174e2988d2197a711c0d30bc93826452802709be31e255eca87157a084c5504e01899216724adc3e1074d05160a2895a97972f2c41d4de38036043a07ec12f01f936f62ad8bc8988b02e46224a85950a1d926d1c54f1c05280e501898f1471095612a8251151d2ef65de8c049b1f16042c386569197164c2c688ca9ac7042c08680269a4f0a1c7004731833a1cc2090c19f024133fe1cd8dbc96d3067c5b44cb7879e32da319c3730c6532d62408e22986b03746d049cd879227325d6c16d17592cde0d98de282ab055459b477f81721dfa5a2c02b1b45115623e845494e30f6453846db87c21b6a397c1410e5d1bfe21d86fe8c2f0b0430b4aef870238220ccc1b7033101460288d8e95db0f4c61a4acf850e358a0d0c0c7034126360a0898c8b2f16342cb469d89a61a724e3c28519fd27060428ace8c670f6c31948f5894a23d2046c0cd011926fe0228b4481cf069407349ad838e0c0a4ccc37307f925262bf899886c725244d6836706c60d7c4e04949929226fc1b68369138d26fe576836f137d25264a48aee95b332d456c4b3f967e16b2266c4c1099a349a66ac2c919aa345a713cdf109e918ae1bc862a9c4b336c24b4e23821a10ca710c2830b11308e0e0808295f7081c0f44a4399460b324e4cc230b5125462a7862c929f1034227494d898216724a4c9c915f5251e4a389490aaa25324a3c5490a9e251a4a5c94b12a2151c4a742fb94d6290c0a189b8857b084c05e82fa82670af40994e1f81ea0a326f0c54119eb14ec13285648577133c67a426785720aec1338de09c3b296c51d8143132d2fb6170828317d92d060ec8b409c370f241fa4c55806e0cbc64e80808ae312fc2b88c550a792c562318b14853b118c14e4df586fe0fea000c3c900011cc60a48730990f284c2708b43190d28362078be693eb13446fb8ddd047731ac0ec8043047637d2108c50b042125b650d8a1113ea25b450080071419386618a83509c2f15246a34e1587a611041a14e1387b20e9a60ec3d1183932fe0788cbe99b308a46db8cd89c2313bc5d184d31999383e07681b1032938360668e0b8082023260dc4df1bed062601b80bb18360622704c16d1b95381e01f80689c0b08a41214e0387de15aa63ac6750c4631d42744e0199ca302c17080f3187e0afa61bc129050630da6ffc32909cd13ce26784f298870fb462145738ae6109a652c349194928fe3108a7e9427008c00b810e93e3041441b490f88ea243a493c04b009e27c2487c46508d6243a3c8ca3f142604fc4d9478f894a249a22ec78f0f2211743cf4261857209840ef85a104191e3e234878e9acb359429e49c9935a0dac4e44dfd88fa2fba6fdc5470ad5318e4d0823f0a8a318a6fcc2290a8137de1cf85409beb022c04f80d10cda08ca6f9c3bb078203440454df18b0a15f415b4def879606bc2ef4ded81da06526efc0c71bbd2eb601e8bac9bd715742b283e10a8128564778a149bd30e645e44de789f20d026f2c3ad07f9378e0ae81349bc307841064ddf849e178a357c3c906ba1aba6eec4d109e936861ee84009a07036c1ee8d029863068c618425f81ba097a29cc5391b41376e24c83aa8a2b0b3411a45118a2214542c44b6d81ba10021eac3d509f60cf212fc25f16d93486060814f00bd27361ae8b90938702c404e84008caf079411a435987c60d622b4c5690cad22d607a88b4823b0c4458d400b89f60f54322860f067a002c08e45018a0e14024d6c9cd135a270a4e6c35d06c22732477c8ef08e234826ecc75908d21d924f5c147029a053c4f54b6981822da2095c12b02f9375e3a881050fa104860a18120974f02e45d341178082045a19dc009067537565448aa3042a26da0dcc2d103720b2a6e9c75f020a20ca6e8cdcd1329373e0f586149b9b05dc5d94dcb81ae362a6e4c42306be1df26e3c36506ba27126e2c40d19e9370e1f784bc9b8301f403b83bc8a2f16042c285168e972e6429f473f8e96128c39f4b9d80f601e45ce4dbf80fa01ec2a04dbd8836125a6ddc087048a) (ReplayFast.packedGroup 6 0x9a4a1c0b11bc1150e1ef8542927735ec1814935873a1502491c54712851eae49187aa926326dc534814314811e3e3c7893b094224c2495c92b126a128449b497b88a60de422c48cf919e16a24bcc39d170d25ae5cb896a92ef280c0a4814313ed25ae26b862d975218b40134967996228841b08a2292c3259c4b5495f89ae3712481c95f042625821b7c90306de0db41b489ce86df27141b78af4815b0eec5fe80ac92072bdc580836b13a523a648083ef11d11e0e4c7897e8ef71e0c1f7877a91f3320415a479f965230ac5f4436586ca265a230c9770f3e25ec4bc405788c2015a47bc8f911ed1e2e1f583f10f15118668c8460828f2a840a38a3a8d831b04481499395ca2b541d989e486cb2a6c1b28a9e8e5b37ac29e4265965214245f4423184ca08c2054c53d0a7e01f405445b58b6a1cb44c98217150516d654985b514f9187e55d8ab906c22692307c09f015e072a001c0c3049609cc30f85cb0c1e000a4d9c2371a5125661ed8b6c862b0c545958e1892af13ec55b495598ce313247dc95512b20d744ab48f991f623e23cfc36b06c2292235dcae5136e0dac56a447395b21aec56889b288c311cc230879e995b0fec1b14adb936e2b941b28adc95a7161418d490395b62b4a47cc8f9120524361f5890c96c3151c5b046bb995a1aea729c07d07792b6e4da836115b523fe5998c9891ef23dc47f4e519782229463c43ab838636046bb8ccd0086003c6d8808b8116028406883ab077534de0fd8d371aa9393e67f88a4880711c455384031615393661e83ba9c97120c5504e49890213d42c18432916b22d439a4b4d87de380c6e1856f07ae093c0d18b4c9c8f070c6d881f3001d167651489968aab13242aa859c9ba335d46e88c1e9a2f36046d88d169c8b30f41c34e43852631326e8c289044a0b4616881b91bd91d6e231875a9b3b133c6e24ca58a463292571c5491aa22b8c5adcb5b0ad5346e6e58bd586c226da0c5c01b031510962348424800303040004263858a098a15ec24b057915a6127856884a337446ce402f818600ba0eac25103a9119e451846695fb346c5ea44e79a362bf218fc31f098a139a71fcad515ba0d7457248a388e2228a417c46908c620ba487c57f121d38ce00b8d1c9c130d3469d4ddf97c60ea405881190d71373e5b986790d41371e0d18dde912b22541654da5894a217a673c4d9068e106c6d24a47948e162266ec3c307760224043839719b919ae20a866a99bb0b8c5ea466b8692167c3358ce708b211fc6b849438a92250a652c3491af2133c66e8ca49b73011421b40ab92c602ac087800e9b4336a45fb449b831e126a0c5c02300262bf44de8221031602d23c7c4a30f1d24662348918929f167c1a4847b129d32962cf8ca49b1b363411f4ca1819a090249cc4a11271063620e818d0939097661f825c877f021c1df4941804e2f044a045ab8b561a6c32e862319420a52440c3ef1101363e5bf8c0a84bb09741064c1398263682482c4d11209359661f8d6485d32f04277425d84ba08fa094c2c105d204a415a4d8d99c609026c3c12504cd2e6e6bf829909de135460f4b4396862e6a6c1c40d08b135ee52c82b49aa710546a94a3f85060b846728c0b194628fa6b1c40f0b11351e5c683c29a83063c1664d23856e057c15f42ed80820912175c2eb05da02d268ec0891999345e2178411183e10da042c3bf092e021420e48f3850623ca683c23f1b9e090267bc46308ea1e82653c3db1c312e6614182e1194e3392521ca43057d23ce47982cc959f0a0c1668c81057d25165678ab2917f0ba405a48158692115235bc21d0a6518b620b86b6843f1f3440c881d102622fc350821f0cf2205a10fc813103a22fc35085bf0fee251410f8815045230443418b970a8a15642ad8b990ada0b8c1ce826d05962fcc167421f8fee08a440e88bf0d4216fc67b8683172e318c2a2856d0c5a09b416a8e2505960b3c671804305120a2c04e821f032933de3fb881d102622fc40a89458d4216fc34d86750a9e30244a2856c99ab122c1618ae68cf3152433c48bf8b522dcc2c988be99a315642ad80b48d2f09040ee8dce8ce70c5434b46698ce619a46a34ccf84da1852660c3e51b0d32fe1138540921f160c2c38e32801f003c4874c8d801e38fa20ec00f083922b600788ac85bf003c16f4c7f801e341a634c00f1c1126fe00789be983f003c6b14bf3801e33525f2c00f197d1ade00786b696bb003c5ae425f801e097a5eac00f1b712f060078be4960f003c5e04afd801e348a537c00f1b191cce00787329463003c63442e3801e0b8a452c00f114928260078cc093f7003c68b49bd801e347244ac00f1129267e0078bd4816b003c05a4027801e009a4b1c00f160d23ce64082b8916b15d46ff46e389ae360a13dc0af013a09ec30b46798b7e19e42b646b581ba3342212c425191918761148cf71bf1176e63f8434812302440218ddc832f2f9c2c181968b8b167c2444197873e37dc0cb849a843f003c20e821f004d045e2c480a9801e187204dc47d0861015e23288f280ab003c03b8ccf022d00d601a81d100fe176c35a405381d604d2023c8b502690066183832e801f29bc007804714621712007c5c500ae014c4de8c1f00aa00640078111013602a40e582c30dc627ec1bf8a1680ab015c02a80530b46258c4cf4a0785ea)) (q (ReplayFast.packedGroup 6 0x37523b9c6750fd91cd640087f916e61a6c33a87fb0f62274419487348e7315145e3465790b6349442c44af8fc21dcc32b87390f5a07bc5b9869b0b1a2c5c3e58c75097e33ec07f87d317ee12bc3ea46d38a9e316232bc7ad019a218c3eb865703de225c45585930b521a6c63a8d8901fe0c9421b8bf7114e11ec4594657819a218c3eb8b730d36195c0f78c7501fe2fdc40f4657819a218c3eb8b730d3619d436982c30ea211d432b87cd0f9207bc54387d508f627ca3e4c1ef18ea03fc5fb46d396e61a6c369845b08c607bc63a80ff17de1f4a369c13b0b1a2dcc351866f0d3218a435085bf0f9209fc15186d3169a1f7232bc3250cad218e0668739116e22ac21288ae8e7303343eb80cd0e71207e25188a88e732dcc34d86750e711fb619488b48e6b15d439a47bf865213aa39cc55f0e7213aa3d7cb730d36228c3e88c6d0f991dce06687d68caf157c27545f7825e099a29dc0411491079e6008bf7183e12220e1c40f17ee2ee424c40cd819a0bdc0f380cd05c237743d787ed047d03363b98cc709e6079c06685f70ee60bf4066ccc7019a13cc0f381c30a761efa0e1c0cd1bba1f2c122823f09ea160c2be8657013e382c0e1453b89e60a0c6728a23103e11ec29d481f9802328c6ab82be8ee7331c06684811561165e6058ce5187e1dca066c0cd13ee079c0668881105d033666384f30b2e37740f385ad0d4216fc40f80cd04da0bf446887bf8506302c61f853793b2168c47c40cd83ce37742cb87bf048a08fc61f8537056a0c0c06685b58366072a29bc1e71bba165c3df823f187e08742d686a10b7e207c34d81fb0b6a121c2d184f50b0612fc2c28537071e125c5218a93100d207e434886d10c2368c41347bf8b5a1a6c0fd87cb18161f743ed821d1a3e1f622dac5ad0d3607ec6ee881f048a08fc065821d187e16d43e187c11a3e1efa40fcddd03ce1f2c1418ce5144613d42be84d51a4e06e40ca8caf1925165e66384f303ce3774431826d103e22042cb85a70d4216fc40288d1900e38b42b68d51121523062a7886c90c7079c1608ddd0606072443187cb1b1a2aa47134881858204b46be84f490c7079c40fc2c1181630fc71347ed89ea13546b647af85c21f2a3bbc28305c2302c31088f88eeb1e0c3a8477399460ad22fbc4f509ee17dc6f8477195562fda3b7c28515f51c4629484f68d530b846b6453b99020afc2be84f4840b081439644958b420a0c1708ce513b2162428584950a75079e0f387f10b26079c6ee88690f8616a4350867b0a3e0e46431855510e1079e1c881e70fca0e446ee87ef0fc61ebc23483ef0b5a1f244d386a104da16fc4ca8dfb09e61fb21c8c5930722079c6ee85a90d4219ec3db8835103e1f444fc84f30d510e462c985a90d4216fc33d8ddd07221ed44138d45104a13cc4068c7d0a9220b21c8cddd07211aa61f78ab68723164c2d486a10b7e147c1c8886108d20fbc610886c87232d8470141e7998e13cc6ee888108b63004354847503ce13d42c184bf09a6135451087710ee61ddc3b783910ee9079e4408cc708b6300423a87511bba13d4724858509a613540f38711183d1aa64608cc71102116c27b84f31bba234427a85830b0a15f426984d50866083c51082c30eb6113c1be899104f2382c6c286a912f523463ed87dd0cca1f62460c881198e11d43d684f50b06134c26a8a210e9d220666384f31bba13d427b85830b0a15f41078881157609b42d686a10b7e2af446087f113921fb2460c8d11c5a230255ec5ad0d322c3c35085bf0d3607ec55e8ac3100e218c6078870958719947168824957b209c71688689103331c6ee84f3157a2b0c1368880944332d451082de910316b435085bf0f861f042b789c911012b0e11f821d0f861f044ce87be957b1f2466384f309ea160c2be820f09ee1eb455d826d0b26169c35085bf15790b7e24082de957b1f742b783ef0f9d2aee55d85b5157a10cc0b582c2957712041c282c313212ae606a8244956f01741368995848a08fc5148c851992265223bc4770f992aae5098dde952720144ce880288ef11dc3a84a8387d620a253ecdaf188929de2cf8b0694e70e7c65c8de107ba0eea526c50908ae2fa214dc163053529260678e0b013e08d2517c665112d288e61f8d2e85e3344c17882ca88db11b45bb420d94120f0a0f1c1e31782029410641e983d21622510c07b019d07a60f489628a7f2ff4648853e8cd319a46264a0383ba2ec24fcc7b7106635143f249f788ea3762298c7bd0f6e10943da43918a8e0e441f78530934332144d042658a460992332cc4f0cca35123adc4750eb50eae5fb83aa93e712843e941938162064a4eacadd15aa346c71f498793e632a24c1c48b11de25f23c5cdb30082381230dc61b13f2260c09f8a2e8ef71e2c3bd400794ee2ab44ea8a4d1592001c57548f991f20b324bbc323064e208a356cdfb0d5a26a227fc4c109fd25be2b583e51a6d0b4672283ba83cf0b440f38cfd037237b2119c98715560dac53941b9815e08cc0dc478392ee1e0c4b749d388b62e4c02b49a587060f0a4c2c985134a298a499c9290f1e151c5618932922b301c27448fd91fa2f6448a49cf8b0e2b4a4e2c09f0142159247ec92111fa24721a2c311068a3782067c0cf047d23a61f888e8934b0d8453246a99ae21aa4166498f8a1614f24bfccff18ae) (q (ReplayFast.packedGroup 6 0x386a459c64f078d0cee2f7864108820f4c19d831c915f249449c414592fa27ac0a2898d029625c20a2c9eb028a257218ac413062906e60dc819519f922ae4ff898b027e28d2454c049009e26c2451c3dd0ac91bd62bf86f4912f10b41c3488587a62a6a43cc94b1796153c6e94877844a136a1acc5590d7d0c7e2918c3d063e0d645f44863987e35a4165483d9af2009c0f984f68bef168c45285f7004d20ee0f98cc683bf07c40ef482d8b062b144b1481f994236323f6ca29077903f614380fc862730f41aa8313092d1f8e61e8d9f07751f460768ce48f93169c35085bf0d591a9620a86a48e5b134439646a589a21a923dac40f19e634123d7c4d7143e263a2e1c5a10b851e4e5b182d08f170b842cbc5970b422e623bbc1ef10ed1dce0f788788a87135c66880b50a86148239ccce90b461dda39ac96712c11c0e5098d76873b135c1a6839d06351bd62c1858712891bbe59483c08d4b0e7c4e5467991d22434480462783ca033a2f4c2eb0315170e67680eb156516de668853c8ae32a5400c40fd883203f20bdc12d17fe2bb40bd45199452179406b83c289d70d2465e41df89b60a140ef8e2e899b15244b744c78b0e22b2260c2e113b112b62178e31086d126e1ce8026877f26dc53e89e4868f11a43c943458a420de428c432b87b63262190c39d1c110c7e1a38344822f258c08b42d7937e09fe0128af0843f1a8c33786a10b7e1a6c32a8bdd169906360fb810082cf135c262839f19fe36f45e48df7044e009c0c68cd114120efa081c10302ce164c3fa41678206059c26184e31ab62c5a0b3c10310da059c16b8103043e1c0c3fa88710b2616a435085bf04fe09b417b87390ad909fe11486c51c4a185404481eb13f62c5c25f846c843f040c40541678fc2040e0818b73095a1a8433c849b0fd9040e24d84e30fde21a44028167043e1ed424d8103172a1294421410396e6163424d84a90fde09fc37a86f30dde12b4351866f0d4216fc33d82d7106a11a459f832b06421f042608b890c4e2184263810319ce16dc66e83e50ade15ac6e384bc82cf09fc37986ef16e61a842df869b0cea0c7c684816707e215bc2a9847107e22dcc25486a30cde1a8432684bd095616bc06385df0bd21a94303864b16d238541b844ad96e61a842df869b03f619d426684c3189a12b43ee44cd89361f6a256c5491a7230ec29981ed095a15aa262c08918d5126e262849b05ae128c5b98699161e1b9c42887ff099a161426b8bdf1a5a2132266c2290d8a11b45f089fb0a8a02246708d0c898b126c25187d489370b5c24d819717ce105425287fc832f0e7c0cb861c89370b5c62b839f0f96126c26284cd1bee2f9c65c8a73045e15fc2c38cd113823232262c2d7073e2f8c3d7446d84522f7c71c8c1105c50b5e27182d6864b0c9c23642d7864a04040f587e30b2633bc41285a9162e1a6c26284c71b121f3c41484eb020207ac2c985a90d36188c13f87f90dc20a5401c8699161e1a842df85c305461a0c1148545105a15c4684856b095212ac16b83f31bde2d5431c8103065d13ae3f18593020207ac58b84c3104d0c9608081eb09d61cd43fa85930b521a6c63a8d8901fe0c945fb821f1a9a21243b7c4a110a91cd639a85930b521a6c3b9883a8e6b10943f244eb8b1a04040f5873516e62c5c34d84c30cea188c3f784eb19861dcc19280ff106a205c5fb8d4d109e12844214735820207ac2c68b73162e1a6c35086990aee19d431185bf161e13ac1948325052a03fc39a8bf7043e35343b3c4a3094a20f239ac4bf0fa21fec1148be10ae2151441b82d50ada0b2c13681db1a0d1c1e00b88808a7714ec6c24429865210a2260c54f1299059e5b986a10b7e19ec26081671a160d744b4418d8026063226dc4db0edd1b1626e89348caf104421740858132021202ac04100a90636051818c8a6302cc71d419d80f22fca0c4c19d031112be17181c1831e0b3a080c1c102021f1c06684af10be07bc677886d10ce2c5426188490d8a2c5c23884750b2620743b388150fe912be416853110bd0706080880b02020704257878b105a14c6212883a83830404066885e82032dcc351866f0d4216fc34d8675019a14c439a8801100e1b6436a87b10ff238b425489d103de09bc13884c5098e13ac63a803901fe195c3aa810116aa11d40e08dc28caf1b5409d8b4d08c637f43fe453196e61a6c33a84af0cae14c43c587ed0f92209c61d87068f932dcc35085bf11462dcc34d867503de30ec63a80ff17ee1ed6251884e8f1708a46d9878b0026005c5fb88810b0a335c5f546578f6a2dcc35085bf095e03343de882310b61f2432b47b596e61a842df869b0cea12bc40f88850f6a20a40f78c3b19de218a442c4af103e2dcc34d85310d4216fc33a88850fda225c451cd250f81225e09d8b730d4619bc35085bf0d3619d40f78c3b18ea1bbc37980ff169a37f42318842910b03345e88db30f16005c5fb88810b0612fc65a8c6f043d22066fc8e39074d14c65b986a10b7e1a6c33a80cd0a6207bc6268cef09d62204194882910c7209c4318824910320d441b883310c708a4631481f96e61a842df80cd1046216c32b8ccf1c591c1e5b98699161e1a842df858d110a220c3838705180634e42a48b5a8fdb16343e18b1910d11f2630a822917a236cc70282c3002a00ec5ba8c630a4e) (ReplayFast.packedGroup 6 0x2a7a01ac059037e053c55081a30292282c70e80c1009204ec00585870b02161404189db00de00ac0ff829705620a0c1428a97153212c401a8a9b110a011c03f8a51033206dc6408bbf16ba10e45e78a9e80ff00ac0d180c1055e01fc54e4047815e091c02385e3087219145c8407f952e00ac02481a700fe2a3c12a818680ff01bc29c8aa500fe09645b2403581d6112409a8c81014629441578a9d062230f459489bf068a29ec29c8035151d12c654c802b00b20d6c63084491652320454e82af14a107fe04189db00b206fc0a78aa10292282c70e80eb018204ec134890b08722a6c4428c61034f2a640158b910c86175403f408380b206fc0a480831415061e03881ff00e2061c0d386030961020e0208e1d01d604ec087400b8106296c00583f589722a7a041c0830bae027404f80a1133e276c0058a9f01b32edc54c408381b2282c04e809f0142267c4ed80d3132e0fd426085cb0efe04fc0a68a3b154203d40418a9a81b3027404f80a1133e276c069899700560fd42c085870982002c54f809901de14dc06c81db137e0c140fc84e315320ecc5db8c9d0661036604e809f0142267c4ed80d3132e00ac06c800b153e130405b8991168a17242ea84fd010114de06c809d013e02844cf89db01a6265c260800b153e01144c88a99168a2de45db40f581ea112459b45138e622942253c2f9152d110e21c89cc87eb002c54f80a1096a2a840418a9b15460de41fa88b706ae243c28143f586f2111c22186728107027404f80a100162a7c25c8a5b133e276c27e809d013e02840058a9f0972296c4cf89db01a6265c015804901b22a441e584c1016e1a042eb85dd0c8a172c32d8b4507ea09bc04184a7139a2a62285cd5f168913f61d98a9889832a640058a9f06d6265c06980dd8972296a06dca9f15360d7454c406182c228ea005c0b701a2035c4ed89970056018406d805f18c2002c55280dd1522035c4cb80d113b6018406d8c451abe00ac05b805f06b61424294444b9542111625b8a5a81b7036c52d81a3016e2df4030c0d7132e03444ed802b00de036c52d80dd1522027409d814f1c3a05245508a0b00a603ac21c8449088a112c54d88850346130403085c70c822e4454c44c181ae265c06d8a5b029e2a8470e809d02760524505805308923182030c04901ae037405b809900c2357c4c8837f137e2064182826f0b79002e2608aa101ba2a44127854501ae265c02480d113b601bc06d8a5b016e02741eb81a314c2177c32285cb0c0e2a8c1bf800b18c2071406b80db0142027409d8e1d08922e3a005c99714b61dfc09d8e1d0292282c02984390892002c54d44c195320374548824f01ae265c02480d113b600ac03780db14b602dc1b68d210b8e0f5c0d185de892b0b1c54744939c8234aa228c94b150a374c4ce876084b7096c6c6419d97be08a45e3861d0d8a0b3c1f08b1d03390e9e1148bc70c3a0f844e28b1d1b190d065cb8cd0863f176452f42af86120ec460e8d490101097e00a8d98822b01cc5cf408589162852005cb9106822b5c27d8a98800f097c605822f050602144318bd108a2138c26884930afe162c2d185a9063e1a8430983a717ce024408081f5008a00fc6798029174614a41ad849703d633940c785a3181608b41418d7505c215841d180b5016e001c47c813b03920c0c13680dd00162b3453589b9035e0452005c3d7055e002c52d8a6514c6255c533400b8346002a157c9db13c6254c6ac89e08017071408a860b1362265c10d800a800f168c17082c105fa0bfc157845d090e001c43c896c874f114426884f5074e302c117808508a2134424985a3045a2f4467282e1170207d4022803f07822e8c1e18597194614a41bf8733058205143ca43a7810a097c22884d117a233940808bd3032a0e9c4a144938506218c67282e109820afc4978589036e1aac586445184be302c1178283010a218c5e88ce505c2149c0fb810108a22a241608493057e249427e8ca2892715fc2c585a317ce16a434d86750f1e3024457445197a2157a0c1c2e1050614da042c5a1010a060c1608b9883072f442d084d704be060c042828319ca0b842c480fb092607dc0808bc908a22b3c64088f30a160bfc0ca809d07822d8c68087830f2911462d0828319ca0b846e28b9903ee04042d082ff1946044c15f85130a160eec2288dcd0ee9124e1418ce505c22fa45d1850b194629fa12fcbd10fbd060e1c7808509ae1684672818305062f442c484050fbe097c34d866709261f5212fcb730b5a33dc6e28346810b135c2d0828319ca33ac49a82e105820a0c26b8d75181608bc672818f17a22f2424a8cd1174607240fb830304be02143cf49358b4233940c8818f126a1054649828309ae358c5e882e1052e044c02388f305fa0bfc5e4848708ba144c6eb8a271402286c5088927144a0f4c71e49358b420a0c26b85888f3f04043ef431f89a21e7c18f8ba288db1344562822912f227ec2364465901e11942448b04925f0b04492c28314462b3a1d3cb1117a633e41d347ab83e607c40134347868e1eaa0dec1c703790b4e4fd82d2921b076c70f42bd82860012109c04f00ea0f3c2f14201839e0af410982009217112409b490198820b5a474cc89170522be4578925125d14c65c38531185123465b68244916f14246154205987e08146b248b586ba))))) (q (q (q (ReplayFast.packedGroup 6 0xdd41c18aa11536265c21f803101e21bc44ed86470c96382c2fa85d1075a039c6908b5914a2296c2468e0e8003000408fc14b15410006074813f023e056451d816914b62a7c0b689970882000208fc02b022503be0b68d8a81d32a64077802b091605b44cb80311642296c06081591476120c21c845b01fe006c0a4805f0b8e17242f785b902421a1c00480e9023e138c6598333075a109c1fd8661153e1a8c5848678829303bc54c800b029231840a7c3cd153d03be077811f8a562a8a077c02b023e2a64550899706da00c447584390036119c34a8db113b6331c03b8041047a2e045f28a91151e030c124805f0b8e173c32085bb04e6358429484f90b3e03bc19f89bf069a2a6a0a6c0bb038903be077802b099e2ea44758e4a823f002c576402b823e2a84015814b896a2a7a099c9cd006e0ecc2b8411f80562a7c20f800b1532047c2408133075a052c34f89968297052400d8031000a17242dc8019027f03d454d411f80562a7c00d811f075a04fc23e877a823f00ac54f8a990292107c00d811f08fa05b44cb8031000a17242dc8019065e2a6c1848b291539047e0158a9f1532052420f801b0016362c4cb8031000a171c2e485ef0b7200641978a9b00120c2454e8b290f0e10e422484ab023e28ea0a4c00b06ba0dac54d8bad132d04ce099802b153e006c240847b0f120fbc3ce4133953200ac54f841f003610e409f835b01ea2a6c18381490296265c01881330009052e240800b0d3d052654c800b0766382c4ed413f953200ac54f841f0036002c09f8a9b175a2ca44cb8a9d06d600c40a3c005075e0c24099413f953200ac54f841f00160d74183848902b205a40b68e0b1476296c4cb89db00620af41d9813393de1722015c02b07f62a6409f8a9d061200ac20f801b00160d6c0998aa11c16276c01b83b1065e18e431f86410ba21dfc4cb837702aa2a6c3c28a3a826704fc240847b17c604ca09fc02b026f002c088413380361e52088c3d907fd03c65c2877e80570eb401580f102d2044452d40f180560eb420f8aa10cae2a64715842f180203c41ad813f06ee04cc4cb80311542006c51d894902fe383c528843d01ce17c42fc85b90c6e04dc19a413f9542195c54c802b1c5603c41ad842f075a107c00d8a9b060e04cc51d8949087e0cec31c8663065a04de08184788267054c22240f196be2a6c1af843b101d00ae1d6802b14b6044454c842f0afe161c20680f10dea04dc51d8133027e050601a8996827f0d6c55083ad083e00c469085c70b9217bc2dc832f001210f434341339542006c6e58ca715361b043684111883e002c5778997153203040888133079a3182099c0c1022200c400d805f0b8e17242f785b900320cbc54d830500120f6c1a8843908921a1c51d41118062006c1ad837300be2a6c2e485b9003100ae47f8111172a006c60087948037002c09d802b14b604cc4cb801b0b6a051a00dc01b153e04440158a5b001604ec00d8a9f1386072a099c01b153e04ec5d9802b14b604cc0b28a0a8273044c08780f1085d04ce0158a5b154205045918a3a82332a84088c37f154500d61c18aa28037006c09d8b8d006a2a6c0158a5b001604ec0e581b3147611040d88a5100e206d454b819b1666183c1e4804f00360f944cb8365018a04fc5058e0d06020eb45488569049a2a942f185650c8a379a01ac01b02762e3400d83e50056296c09d800b006a282c020811902220c445fe8b2907be167c0e581b11866135c6cb41198056296c09d800b0b6a265c07a814682230eec7064035932e2a640158a5b027604fc0a68a3b154206cc224803501eb0de455140359902294409c86f506d62ca44078a9d093e124447a401b80362a62011c0bf0cb1006e09d800b00360d6c1b5806b132d006e00d802b0602296a00dc035132e276c08c863d006a265c54889db0232172c5a289910a1619141d9803707ca008c008801b00fa2a741de80f506121cac088832f153611ac1bc8aa082330ecc2eb868080472a444cb83b3006e01bc0158a5b027619142e58b450a16264410c80f51416011401181111536046452c844d0892325a08cc0491476051c1bc81ad0ad22a9431588b7060a105c223833109c60b5a088ca0b0276006420f81108047282c024802301c203ac0768a3b028e29440d28569154a18ac54d830707920cf44e683310b36132c48a84fe81eb00ac52d814d027e2a8451d811915360de407a8449166e008c07b850306a9046618389cd066210e427189af166d00d64ed80351545028e59b8a3a806b04ec005806b070a0df45508339153500ae09d800b0056265c01a8a3b027a1a7c50540838766315201ac02b132e04ec01a8a0b0296011e550804707020fd203fcb8d13b5011e005806a806b00ac4cb800b00c500ae0df813b00b205240a78e1d14162a8407580350056112448581350b8602c41ab837307e900ae02c81bf0292282c70e80eb018204ec54d802b14a2044c20f86b9153231840188307021e284c02089db055e31541d98a9d075a384c54f402b80b206fc0a78aa1110a00d40d181491416387407580c10276002c0db8d71190204cc023802b13b5011e03c81191bda0bac6418e0a8057320421c8a9b0056011c54e84b115321bc41d88caa808f01bc6408439036e012400584b115322e4432186450baa178c5db824716ba) (ReplayFast.packedGroup 6 0x84c32285cb008d0186030805900562a7454c83090002282c01c83d10346006c0478a9b00e2084c04186450b9619441c98323008f017c3788047132d023e00583cc810701640158a9d07a2068c03a804f00e21782040c061034a00ac54e8a9906120004505801b14a2124437286010c0a17cc3298c1d075a0ec419189db0e62265c39e8a3b02ca039a030c00114162a6401c802b153a006c0408a5101ca124403081088103069402c802b153a2a641848001141600e41e881a300ea002c1fd8401075a0f6c54d804f00e2178c2f085f30c7a1754197874918c2276c03cc73d0242054a030c6bd0dc901660058079087201644cb8081008e1a3c54d404788760184023408186ee0e0454d807f88762a8202cc07900b2052c54d843b0231016602c8079087200ac03f8c6115460f6c1ab85090a1a2a945e48e1904b2094c54b8263151d01fe02c808f00f210e41238001153206fc005808115360f6c5af801f016a01fc0bc8d770909020600d8095048e00ac54e83d1178a13e44518aa50aa2206203fc02b153a06dc4f6818680f302540008a0b153200e40158a9d0036020451d8079132e01fc04780a31536318404140a3848e002c1ed844916be0d5c00f8bab15462a5c28482591549023e4cb8a99037e0004505801b15420604211836d086e1df203fc00114162a6401c802b153a0f4400d835b00be171c3208b9115360dcc0d2407980f20e040d24079810228ec0478a91048e2a6401580011416028c07080e514a201e40db807f0d12066454d8bbf101e04d41af81611541028e0408a3b011e2a440518a8f04a630d455240a3810228ec0478a91048e2a640008a0b003601ec61a8aa504b22a5c0dd8689153604fc550816104e5023e005824d0492093c54b8a8f154a01ec5c54081953200045058bc30102265c0a489db1452000450580e300562a741e8801b06b60ddc12a8a9a810317d42e680950002282c54c80390036002c02c805f18c20d6c1e6407f80f2002c12380b507ba2a9412c8253092a2a5a038c0bb018216744ed402b810201fc4ed807114b600045058009153200e406c801b026e0eb408e899718c200aa040c07f13b60504004407f80fe0ee454f807101b901fe0388a5b026e0fd2038c00b0102276c08f80d9153e01fc0388a9b01ea2ca2038c01b153204444cb80050ba2196c2e386410b960314024807f0102276c06c86af014628ec59b823d0366004c528807103520f2454c807d0016178c12380b507c22a9408a8551049e2a3c45a8a91075a023a051c0d900fe028c00d8a990222265c00285c70bde0c72051c0011416038407180a2822302044ed80d902e62e3203fca9901b2006c08885c7000a265c0b9807e822310e454c80d90c8217bc4e6817f153501fe03f808181b2020414080088103265c05c800114162a6401c801b001600241ec808118c200ac1d683fe81030024088800114162a6401c80d90c660eb40408bcd02fd044606c8009050204441ad8b2918c1044600080d9141600241408997153200e400d802b075a0442140c173176509ce1868aa28283050406c4255863a11042fc864b172108f60798b36823f0f6408f41b586fa2a8a08fc3b907fd036606c811e83130c0454840d983120004218800b01b2276c1dc8aa11416338c54c8101084620e20c4c0d90dae276a06cc44b071e03640da800906ee06220ffc31107be2ca459881ff13e206520ffc31107be2cc459480fb08a506d654c8a9b154206d40f68a3b0002069c50541ed95420004505801b001606cc0ad8065002604d454c8bef1b9106d601a8008834f1cbc59786fe834b12dc550418980160f7c200414b86ea2a8a0a0c373165205fc2f885d507be0dcc00589990282326452d40d995422a7406c814a830f000450581b3036e144c52d40d99542265c00583d907fe0004505802d00360eb41dc89db15320db40154083970a017a004ca9f0002282c00d800b153229744cb800906d22a845518bb5052629ea004ca9f15322edc2e9864f0bae191400d8a5d132e00045058033030e2a8400484210106062454d837b01b22ca44078a9d09420f1a0c4cbb70bae18f432285d3076601bc0278307139a1abc19885b30b3607b41408b508107000450580e301ca28ec5288161146632042218a9a80132edc2eb85ed017e00cc04180090211061e5db85d70bda02fc2118b2d0012020a011c3c9004503660bf85f10baa0362011c3b306ba008a0bfc0011416006c21c84491b5a28ea088c9970036002c54c8a5d02222a7a0b2c00b07fa36520a4c00114162f0c2fa831e823b0eb40008a0b0772050454c89db0bae175403780bb0be6059452881491466047451d8439178505960008a0b003603940c484a101ce28ec0b08bb282a72f0c51d41499536013c0008a0b0036002c44281a30242178451b8247147606dc5ae41418002282c1d683b90e92276a09fc6ff1a6a2cb2090c439088201846408a3a81e3038c18e4061887611040308aa081d30dec0b9806a80c70dec0b08b8e80571dfc05c8ba4800300ac000800b00c60ee47054063800203a40a080e9000200ac1ec835b13b6006c00583ff075a2e9a015c00101d20464551800b0242018c4cb8a9d000203a41ad801b06ea2a6c01589db087603c2015c04100561844090ca9d15320004074835b0036002c51d8aa306fe)) (q (ReplayFast.packedGroup 6 0x53e16a829e82970ea424b402d905e118c01640478cae0eac0868c01008d00b60168471101e052c4218c5b0fce21043dc86651089052e0168103193500b63ad845b005a052c21882c10f1500b63ad82c10296302c170802d024208743ed85a10fb226743ee414b88c61ff2016c75b029604041608c0b050608dc016414b8eb6116c32b8d1702960a0c6008dd08297201c40288011b9e118c4244143842a240c10c8217140900d612b80348267134429e872d138a096a018c50f13550066232814b1976006463b89d68033052c232840d085e10e420f8af900322c0c1d6803115fe11245278757028629e417f8ae880630c1c09989cd13d2190c64a85b913ae00c4197401995f211940a5841f0eae0fec65d8dcb13ae053c00c8afe829f052c65d8dcb13ae10342178449149e050c1958a78803300c41d68439003218e432083d31721052e24588ef160905261d58ab1008a12b20a3c1050f6d05061128c0a827f164c15040dd9b6a0372099c35d026504de1088492826b10341ce412b800e1ce2093c4cf03c504860038ce8823f3604723411d9b022e6a08cc2c117d904562ac8de882230a6c245410986b6275207bc13b130502b61ad80ac81eb0a9451140e993a623ba001c217000500de0038a3e804700dc01140e785822b9a072c19d074d03864df8cba81bb014c6ee40db89a208ec6fb40d99afe20f2062c2eb1129030e54281030eb902e605c84810ec902e6240876308b6030c24080b90f4e31ec23d87a10d96031406c821f0f19036650684a10f4502e606280b9018612043d280950ef1031623d848108b603143cd80d90f32316c3cb893f03de1da206cc48108f603143cd845b18f6151c4d486a1071e16fc6fd8e0307ca0eec3c440c58902030c22d8591018a03643d484810f1a120422d87c90ebd03662c885a70d4216fc70187a90a8e1e9a062c45b0b22169c34d80c30902316c3d487a50cea1daa061c58d0186031406c84a508f6120422d87890f36316c3e4879881b3030c252847b0902036c3c440c588b6030c23d8481018a12943c486c301b21e6c06dca0d0f2903662c685a709521a6c0fd8675189a00ec70b8d5107e607442558618818b11ec24084a50f2d030e23d848108b616342d386a10d4612942df866f0d8e1b0c5a640bb881e12645fb8cf3199502e62918ba2814731ac2078bf70072319204ac0070205024e0c886b8811f0a9c161408d808a366a045c9cf0f55020e1418a4281032c7c1b1407f814a029c2b3407997763202038ce2b0e05018e122823f01120894013406196e2090202fc2691a7a10d2029c4d11bf207c40f98db7074a009a024cce518160b840c8818f0442012467f8afc8093005c0448ac5107a08342678528808f022c666403b8a920c3a01cc041199500d61ea84fb04061922002c005112100b6181893b14b20982015c9b9042e2b0200dcd711a7a1262006c053026a03dc219400b880e0a72004ccd7167900162a78549111d000654c80011416002c5508423003600344cb802b153a0024002802d06b6051c0a58a9e8017001407a8008800b00344cb800900162a64002836b029d001601a8a99001a265c004801b001600e40bf85f50b9a00140a74039953200240158a9d001600e41d683af07fa2a7a01cc035003600045f78a0b15322a84211877d001a05f4093812b00562a741e88309132e00b419786390c9e0e4c60e848d032a294201ac035153e00e40058400806b00ac54e8a99001a265c00d803480732a640068997001200ac54e801b07b62a7c01ac36b000a203c2e384a11165003600481b50002282c54c802b153a003454f83af006a2a84211836900721fb44734039806a000421b4035801200e452d800b01d10036015800906ee0f6c01c8a5b00160ff459a83c0801300e452d8a9b001a002401d8047006a07b2023c15b176500ee4cb8c610002282c01d802b153a2a6c01c8a5b00361bc432585d11502030c0c4400981b600e452d800913b62a7c0068049018a011a024c02b153a00ec54d86f10c96174401c8a5b0012276c00680011416006c540804796de265a01dca9b00fe00e452d800d0366002c0ae81ca801b2a6c51d8441001a00ec51d802b153a2a6c02486f1008e17c43288cb7091a1244528803914b606c41ad8001141606540098c191542069c54c4059858e35b2023ca3b0002282c01c8a5b0036011a024c001141600e452d801b0c8e17d4023c1ab094d003651d8a9b00562a740008a0b0036265c0168049001a011c378400d809200045058997005a00ec51d80e300562a7454d830b079e013c01c8a5b00ea006c1b2836715422a8c6818aa5035a0c7400685f10bf20734328864b072a0d0c2968c5f0aae224c06180b91522276c11c8d128093365451d403b8002282c51d80e300562a7454d83cf00360eb454c83b113b600ec6308254808f191c32585f50ba2024c51b403b8072296c01d808c80730fd40d1802b153a0004505801b153200e402c81a5008e0d6c1c08373132e2a6c060805f0b96084a023c1a500b22a640158a9d0002282c0408061008e276c05d83b10e92175c2e985d5094217cc61880831786012454d8a3b132e0f6c0bf81b700c5011e04081a500b2068c0158a9d0002282c0478a9b00e2084c02385f300f23182023c0590002282c54c8039034600ac54e801b00e2) (q (ReplayFast.packedGroup 6 0x5342d08120825f16840a68175024304bc09041758b42133c562814d173a0a0c0b98c8d02c105ce0f8887682c3061c3b3884882af120c656414d8ffa129440541338b0e09f462e8434825f0a0c160800705c204ba098ce0709e904be6988ace824f0a0c5ce8afd004a3232084c5a916e616444248127021201942d68b7308e211d445388150ed9049e08480650b52163c5b988b8821304242d685a90b1e2dcc47884eb123104262d68b73068d01260248ae281fb01245a640f1809209d2074c04902e9035602481a0812f012404b40d380921782062c0490bbd02fe02485e6816f01245a740b38b420482053c48900ca122a035ca5514a60d844c0406995aa2f5456e404f82de11ca01ec9ab02fd00a6416842e804700f406b80d315ca01ac011803d01a629a406a8abf0142027c51489e500d2381c63b82f3002a005c5448a1708720d4c53684f90bae08042f980011786082c52082b3089a1442011c03d01a629a406a8abf01ae2b9405b8a2913ca2b7402783c9014e01a40148ad5132638fc01187570f6609bc61140a7807a035c57280d300d729a403584bb15cd01ae01e80d314d20584520819f014d00f651489e500d6019c09d803d15aa285c0598add017e182c0628ae702c205cc51c814d14d103160d384b71482056c53440b380ce00f4009806b145202cc56a8a1715ce108c09d89e5018a056c520872f0be219442f586c914ae06c40ca81ff091a2b841d8830907a20e4a062c0c515cd02ce033803d142e2b5400b801500d628a44f2816102e6290453480e906a22ca458d80b315c22b942fe8a5681d310e45e185f1097217545728de50e91031625b8a68817f04ec32285f30dfe2b9c0b080f1148102ce02483c501662b544f283df07c60f6c5708ae915ca264c18480bf176e174c317864f072a14b42978235058e2b2c0d782dd02f20a5c6428000814f04ec514816d13ca309c304407589ea149a039cb11029501be437886b0a9221ca036c0dd19b1012637d80490b521bec2c685930e421bec2c786ed0b1a164402485ad00de01cc03a8283023201b4366874708de367439d40758df6163439440738df61634003872880df1bec3918007005901b6387874d03de029a024c6f700921bec08186eb00ea01bc34d807300da1b6406286f30db2151435085bf00da11b462d856b0dc20fb436e40c58aba02b6114846d026501d6037869b00e61bcc71a86d880e707ec03a80730a6a1c02037c69b00de07ec03980750a6a1c6a037c7190df6040c38b806f0e2a128c38d406f8d3619544fa8bdd0e25012634d804903f62f6c36c80070de50126056869b018a03a436c80070e32001c32a806d00ea01bc1da84a30e6e01243a040e98e52001c3a640ad815a1c02062c727000e1d0c3a380ad8df601d40398ab516e5029e6268bfb17b500460088de2814b0b9c45f407b80f601f405280a70e9502661a6852880c301841814083930e22aa03fc2f7047d01e634b823e8013002401340459c560064022819918f2321c65d40658b46019420681dd003206ca032ce2b172a1034032843480b3168c09780fd00b20afa032c019008a06642d1840d00f2019400a80170082090c6c28cfb09c201fc28886a9057d01fe03c85a31b05019603c8c49003201140cc85a3081a019463c807f0106078401384e101da0824282851101322fc464f82fd047d026615481090eae0be4498408380f2168c02282bf18f20bd46c8407f808a31e403c802509b201fc6c885a3008a02b203fc04518f21364012825c80f304bc0cc85a3081a01e403f8bbd1c66043a03fc0990a7501e603f812f00f2043c041810107f60672041c041048a04c46248045033238cc6418dbb018901e60228c79025e00640cc85a3081a0ab41558083191e0b2c600807903ca112418c86db0a3501fe2958019808a31e45ca807f0032331a056c25d140d01fe096847d1649006665d807f172a381c0228c7909da103415d81990b46055c17e82f5057e157461c8c3f013e02cc2008d8d015a23dc00c407f972a168c022840d0576099c0978c7909aa134c0cc8529107617dc093869d18961cfc03f89648133005431340458356161427a8b95013207ac022828304fa0664206843501d203fc0d2817b0cf20a5431285bf11c6344447041a5850609f4472817b969216b204ccb950b0a06ac2778ac5034a115423e8529069a229404c82c102f506ae0d58045850e0a141418199008906ae20681ab050a06ce67881f883570a0c0cc8285081a14ec21a4045808a38ac0878cba834b0664141828503560694022c40d011210d40228d84834b06940d5c071114a0c046284199835606641438cbb050a06cc03e80270622115408741b38356066414282870b0a150403d80271a760d2c1a68cf4835b01f424d41ab9976011402081ab172a0f041e1839911a106ae0cc81a5850632ec02281a4835314f44ad854080cb325455c8064834b0404404419d8cf22b920ccccbb18f2137426884df12be168c206819d03320bf417b890104ba0ada0ccc40d18a2307c0cc419d92be103463c812f09a2137c2d1819d057e226c12e419d85ea099a0cccc51142626fc176810e83130a5444c81050ea900260ed81d90011061e252876e83030b8c166417f990a26ec11f417d9bfe15d42144179809a25ca0b2c753020a1f920a9c419148d) (ReplayFast.packedGroup 6 0x1f2a027c055009e0f0c687810d0902195c217810b172a02a40338b63112e06ec1c6406780aa343c085810d009e0eec1cc83c3090210bc2c18dbf0afe161c08b8b95010e019c168816b02aa029415c4067810e160c6df85b7040e04a2027cd0f02161204217858300aa36fc086857f0b0e045c1fc804f1a020ee465f404f9a1e042c240842f0b0601546df810d0afe161c08b806703ae04a4687810b00ce120432b842f0b0601546df806b0f5604342bf8587022e076405481d707820fe45ae834104d6348c027406b80aa343c085810d090210bc2c18dbf0afe161c08b81d90152075c1fb83f9172a2e84035406780aa343c0858481085e160c6df810d0afe161c08b80670456089c13d8a0880cf045c0f484db040901562408d0f021a019c02a8cd31be501562408067085e161c2c1857f1a1e04346c9808500aa081c4748df280ab195c0858c1f00aa394a042c0670902195c6c98b950f263332035c2c1014a24ea033c4810cae364c687842f0b0e37440df8b9500c312843fe404f8cae2e54293838a80672e541b98e4c80630f0c1e0838119a500a62c184c6804b014c27786bb00d2134c2678bae8043000c0748cd5004a078c001802100a60b0c0748e07091630b43608959006235aa012c1e300060b0c0748e07091626d2010c00305861d3c08981470109007e2a48c7c803b0414008c5730b55000e0f180031c0e00440f18003163e00fc04d81f518a200fc4b1802902da10d2008c1e3000600fc04d801d004200940ec81db03e228a4033809f013a028406b8011003e0f0c0a5401f832a0bbc16987ca8023078c0ec809b09aa009400186bf002214640d440118006078c01f809b00ce035c0508a2900a6076c26a8025081e358c598801101d2064c0bb803280231404294400383c600445888c47003e2f4c00182c300a60fec02784770a520264579847309121714485840d137e1e443a8401180060b0c00f81e30136014c41d81f107f6013c2948473002201842c3843480c314342818d9d062900460f88011167620b4281404f87f60264572401f8006078c04d80530e06007c1d58149167610b41618489057614a449e8068803f2e8c2688529003e20ec08f81390b8a365a00fc11517461c0c5e980e10119000e04d801f1c56000c4fa81608007007c04d8003008f345c02340038136007c1d5804f1c56000c37783db1a29000e04d801f075638ac0ac816f03c6042c6c08003136201844ba400380a6026c00f83ab02de013c7158c1315be0f5c0b4898502b2078c085811d1b0204ec060806b02c233fc5f18397183e29c45b6840103b22abc04f800280d736041b08a3d00c311043e987ab19fe0582001c0530c3e261429489fd09f20004099867d00c2000c03589b10c6225d2099c8a9039a07644d181a30c31013e715805307762ca4027409980a60fc4541401f8136078c0f581dd09a6026446585a90d36188c0ff84ef0a52134c2778411003e00941fd8053086a00a40b784730266140a0ffc1dd1622078a04cc1dd07f6014c23e836f01320d8a0eece2b07f6078c0b08053081e30045fb817f03ba05bc0ed85a508e6140c35d41ed81861f820a5c40f029503866c082651662103407041e5808200e44de41e3998e026a0b8c7c307221fc20afc1fb02471f843e587db181e1f62046c05305861b040468122827b0b544a84137820620fa04dc10301361f5a061c4a3037d026e0298137018611c4081885f02062d1c351866f0d361954311813b020207ac3f5882319860fac55380ff094612ac25281bf107e026c4188977020e0eda061c137020207ac081878110be2d1c34d8623094606fc3f58cc301fe2fdc06141378206217c08184a3037e014c238885b07e200ec42c8197100103a6238805280670b0c0af816b02e204ec5158a751496279c019819f0c1103760cb80dc81c704dc4d040bf85b218d405f405d8b1a16a434c84a90d4619bc31486a10b7e1a6c31183f108e2330c63e805d097a154c2d784a5027e038c09e80e881fb03f42d541b983b22f4c0dc41e19b6a2414268840d0bb631a20e8ce37035906fe42981bf0fd21b9c3ff87d50b26040c425885103a2213c71a80ad08da151441085a918b61a84621805283a306fc081884b10a221543f485930a9216a435085bf03a621340e5cc5b18fa014a0dfc7ff000e213c42981cb037e21520e5c84b012a2154427858d09862e243dd41bf82121a64587869b03f60a0c5ce8c0f037e147c42641bf8faa07c40f9884d099e18b409741a589be00841178289034a37dc66b41bb87c62d4a0dac88b0652221a07cc8c110d101f6066807d08ae2ca41888ac70a1a143c15d81dd036a009c07c8c04836b09f406681eb002607cc14681091aba1a6c3118188815b01ec05641ab8b56041410f4053903606ac3e687f70dbe02544098ddd08da014c40841ab902e207440d87cd10321fdc5b98d390d4209b42df8c511a220f9440c88111a4a05cc40641a78a921a143588a44834b0a2428e40fd820a03f2036c46d00d9068663e87f6833b2dfc0d4419982ee0b0a0c9c02315b5002e41787f90ff61ff43fb8323001501ce2078bd300e6064c35c418785c635020bac109119d05ce6b38cdc819305cc2678283173a05d456288ac817f03241e580be82ff312c0f3417b88222d9a027c04f06c505e60b9882c8243)))) (q (q (ReplayFast.packedGroup 6 0x258c007842f01de019c60f80a680cf014c5098c1702de1f8c292806880af015c11c8c0a80af0f0435a83c2805f00bc0118804805f040c084869b00be19d4030805318e600bc3fd80650ff900be405810302121a6c32e806100a6117c01780230cea015c07f8e4317ee236202bc10302121a6c01186a10b7e31d403584cd100d00be08181090d36015c07f8c7503de017c017806510fa01dc02b80ff0206042434d84c318ea06fc34c85910816019a03bc10302121a6c02b80ff18ea07bc011887e80af015c0f7802f004610d443f84c303de040c02f806510fa101408181090d321644033c28f0af5015e08181090d36008c33a8098805f040c084869b0cba018402981bf064a1fea011c09509c6017c011802f00ce31ac04481f8805f040c01181eb00c2014c084869b1b120c9c02f87fb00ca0582007cd81001d008e03084e30a56017c08181090d4216fc0178023014e006c032805705fa2b9a011c26d00a60eb409d82c11512008c0f783bf0f8608e42b786c518c60f9429f8192805f0184271852b00be01ec0818245047e021c5148223044e01dc09d82c10c2e2a2455f89b7016a00bc08a824b04ba000203bc05f0112018408180a7095a006a030c05f00c201dc0448085011a019c20e8be6811b0284042c05f00c2022404281030582017c084869b0cea023404f8c3b13a2337c40284bf10c20b843c585a1024d027e08181090d3619d402f84e30f8231346e78d5a80c30214081805f0582027c03d80a1098a393c033897f02ce018420e8d868143025404b409f80be138c629808d0786021408182c100be042435085bf0d3619d41f283f907ee15bc052826d135a091412080b503d6088404ccc4d1009025e0df84a31015023608181090d3619d43e181ef189a21a2042c00d0037017c042894b1796373c3b080950035021608181090d3631d40f780850f6e040c084869b18ea07bc0fd865d00be10ac714846909ca06fc213840517ce02344028dcf100d023660587c10d6e1f0a042c10302121a6c6a18c748037006c3aa406b83de21fa033c227183501862be8a7280bf040c0848699161e1a6c0fd8675052e017c03084c3189a21ec2c685491c2e300c6aa81af03aa0e3c2bd8405091e013a030c10300c222f400388a080c31f6c02f810302121a6c33a806109d212fc271818d0d4216fc25181bf1972330433640618eee040c271800710e9017e08181090d3619d43b98c4d1176001c44f404f892e06fa023c1eb020221740f781b4808310e404d8041119a1d144848593008e169c34d86a10d46197433385bf0cde380c7168dc31246152c2a681a3018e253c0698097122617fc31d84b30cbe0614204404788d22e544894041985e208a01cc4a5005a241c1f7803a806b00d44888065125900d643480350506247c08480c90d361a6448b8d33124100d65ce8033006a00e467285291afe1eac0768298807300d400c82e11252364c6d04035973a00cc0a0882d003235bc60582e1187e00d427a82df0afa2b3a01ac71100672e741418179182900c61b1838700a5006e08287fa801b2e5400d81bf00c22e54006801b125500360068b951196040c00d8031005a169c34c8b0f115e006c0198481008d00ce62d855d075636045ca800d00be052412f870301723334020803913f626f467e82d505ea0be40438b5712660bea018c00d0206006c5ca81a5115e316c6ee80ad174607d46dc804306fe0f0a00dc01b0fbe00cc62d800d172a040c6d28136803700cc6738a0d18022fdc6c98c4b001a006c66e825f07f20fdc1b9837f009e0b8c0c58da900c6090c13b8a6f0a2e063c28a401b838600346c982c317ee2834600800d172a364c00d803501720f0c018837f126100ce5068c0100660dfc1e18bf71b2600d601c86b88067103c5fb8d93172a00cc5c6804f071230f401a404f881e2fdc6c983b9006b00e424e40339b2600cc1e180bb00d500ce60080b9001a364c1618b9500362fdc1ad8ad51482103c2d280850aba2d0c1078add15d225944808001060e210454481cf023600d2006cb95001a30040b0400d972a05842078bf7001a019c66287d10f950036019837f009e019c00681f7002a023405187cb050604ac60582f10c4209443d6400d806601ac0068cf3008636e41bf8e1080d72ac41bf84f6801b00cc1fc804f07ee36040528c5b00ce2e540fa8bd316fe075c1748c0b06fe10bc6008989001a02bc396892b021200b435085bf12521e3c356889c80cf01ac0338c01011901ae6c0803307ee0fe40278283000e17a46058221044a28240c387031a3a02aa033c033009e019c5ca809900d6097c2168161141a125c5388d8480d72e5403540998d2601ae5fb816080cf00cc6c08b951b62047c416842f06fe036407686b902c100ce0278b9500ce36041e18b8d011201ac16880330712149c6d8811f015600e46728527023e369c03081be80d701ac046cb9502c101ae2d08c5b00ce0f0c04380891b020eec3368bf7081e359c1cb8e4f138e009c07585e9135e029415c82bf05fa2aa411f4067972a048403581ed0cda103c5fb804f011a35bc033408d83da149c0278b95010a351c1c44085987a2f8a035c1ed17ee19b4207804f1622019e1e183bb00720e5c6ed405585fa0ae2027c4811a1e042c217810d0afe160c2c380551b7e045c027822f044e) (ReplayFast.packedGroup 6 0xc00781f303e2014c26b800b0b3e25ac2c380110062044423940119452388c58f85e51c4a1a4414683030332054a005c3fb00a6000c006848302ae02045148e250015003e0068035001e036c0f6400f801a00d45888bd318b600840718db509ae003c00886bf06b2156c284850700361f2c01182e30382150a011cb8707f6014c6da80910f9636ac2c3805108e6007e17e80de8037071c0e485428023003c0068c5b004236d400881c7039233445f483a3016a08b43e54011801a00d45bf803f03b22e040078c5b07f62f4c0298471004236d40088265069e105415d828d05920b14116801b04da037c0de80b4803734fc3ee401187f6014c001815708e600c42cf84150221003e006803503d6316c001805308e20fec58880050b5a1a8430980210276135c52681a903b22e045bf867d007e055c23980310e6a10e45938163046611840cf8a370be6182c5b481c5043602f447d400d8022006c00684cf09ea007c09780190b421ed40f6400d803e004400d8023001a302c6728191001e312c67981d9004e02ac2948d7e801b008c00f81090d4216fc008801b001a00ec02f880a801b0044011801b005a0034066402d8022312c00f801b17a62c4467980731ca20102011c0c31016007c0088023008a0582011c01f00360a0c6058ce505c21e2c6988ca3057e15f40dc84f4803f00440018b9500720582008c00500360044011801f005a012c5b986a10b7e00dc00d802318b6001400d80110046007c025803503e207ac2678ac5009a201c37c84a5108a29dc20b834d06360e6c061404d804204ec029882916e61a6c32a862307d6100c0d187f1106e330c0838323076d012e016887118b6014c478802107e234fc585813b04e209bc35086990d4616fc314866f07ce12f40d181c50c1a181c31a80c505b6012c09f871e806f15240e5403589e6078a016c035005a3294476403591a616a4351866f0d3218a435085bf18b6014c0f1802103d604ec01a85ab052221a41f88c7d1a7e12f412783d704e2068c0e28607018a0a8c38e403583c607ac029891b123a0174462401f8fb61f845b986a10b7e00d4029801f0fb900d600d8c5b004700d40118802806b008c0088005100e00d4402402382ea1a842df867b0022001401b802302e200d44338d25104900de01b81750d4216fc33d8011000a008c0b8803510ce34441f2803d894606fc6e08172806b074c33287f4804700dc0ba86a10cf61574008803d006a00143f7886910c221b407c8469094a07f4684802310862ab423f8052806f004400287d90fb61f740e98a2e806b0014008803711fa05d4350867b006900de46488c3118a074c4634035906a380441940238022001408982c31432374c3b08bcb0aaa0592008c01b000a002414b81090d361a8434c86a30b7e2c3c2e080570506302c170821d0046157461f80610022044c22888fd143a283c026815f006a1d642b6856b08ea085c1f480d502a1008e14184cf025e032435580368023015c605821d050635d400d8005187e018408984510306004408080230afa134c69384f70a520bf4031814316c62692008c21d08a2044c0848699161e1a6c0fd81eb03b2048c0f9801100b22502008c02d002101866058c3f05c2006c00282c1023237c415a802d004626cc181815d164635aa02bc80b0036042435085bf100e20140e9854900ae200a02fc7f9100e3494402405798b60682024c4ed0a52311c5888a31025d00e601c800d803600ec00680030082168c3da800e80830034001840f085e04bc2448529023900ee00680031b620064097831302fe0e6c0bd40398036033401c81f119e600ec6c98c4b0156024c3b8403b8036033401c81f11896000c00c812f0a5235fc0f340398036033467980390006363c039403980360334679840f1b26366c21a401b803600243eb401b8036002442f401b8036002442c401b96e61a6458786a10b7e1634004800500360a5c01c8d391a22300c255826f0dd202fa00dc0c3003600e6004885a803700245b986a10b7e344400d83e51ace370466e8800803700240208038801f006c08040058f8e003c3d887ad00ae030c06e8b730f861a842df80051c0600ec02f8d11096a0124382800d0e11017e444800d110500ee25287ad0f62003c06180dd0f86015c029847107e200ec444888d00ca000a002c7ad0f62003c06180dd0f86015c00285491112316c019800280af003c3d687b100ae03740614057801e015c06681eb08d22d1c351866f0d4216fc2c687c300be1c3407e888280bf16342348b470d322c3c3e184a900ae1a842df8d251a22300c69c870509560fcc12680b680af030c3d686cf08d22d1c35085bf0f62065c3e180490f8100be1a68bf4804701d4278401b801a331a007c7bd0013003c004840f081a0582004c1030012003c08081090d3607ac21a80ff18e9003e081800f02121a6c32e8675003605f414987be80370024080800902121a6c33a801b03d63134413401b801e002404a84250ff1003e3fd800902121a6c33a810103d6313404a883480130024017806100a6040c271847100360b841418b13090614ac073400980be00bc030810300ae017c0178103173a008c084869b001e07ac63a80ff1aee2fdc21a8ccd08260224004400f80be00bc081806505062e7403084e3048a08fc0448087044a)) (q (ReplayFast.packedGroup 6 0xec00581eb003f128c001401b850601ea007c01100e2004400685990072008c004800f043a007c2518003009a07cc00d85b105aa0b3c16584e700c21604027805d0622016c5378459089e207c6b881630605006e35886b30cee16fc00d401f8022128c00480390022008c00181eb007625545b5838f07ca0fbc1dd801e801f00440068023001e1a140fd86770d1a128c00181eb003619a401d401b804215542b5803518b6014a007ce170a6a347c299803b071e00d425f859f0946000c026804303e631fc145807480170044004828318160874252800f0016189433f84a31a3e010c01a400b981608740128119001600dc016846b052a15dc2bc85fb0a65000e00d82e500c20b3c11480090162087404e81810b0a161c035838f09ea00ec2618bd70d0a19c400184e8807b00e4334401b803609dc110823e803700f42c0858500da019400d828317f2161c645804f0076158c66d852100d101b603c803d047e161c164806c80f300f42c38a6f00ba013a034c0290a4e000c54640658516161c4fd8063011229bc1218069059201aa01ec01900220194004803d00f200ec03dc5490042000c61d86690ce208740d38c0b0b32003203cc04300e312940074043809a0aea01ec009006a13242ca80431bf60f94692803d003d0196114807f17bd017e02f89fa80871a3434581fb161e010a012ce2b00ca00943498cba80cb01945ca805300310196715807100f62e54032840d085e32ec57789c311fe1a9c018802f006e00945ca807d048a079417a8079126101f617e852b126101ee012803b000600945ca852b151501e60128b950a5501de0d88d72804b32ec7158077172a01942068b3b18ee0b0c15d8529004901de5ca8cc680cb01940184075869a022a039c7ab09e901be0f7803a802b128c250801480a70fc4029406d893206fa035c49d037d01a61cb81be80cf0e7c0df4061831e06fa02fc3a5037d01761d081be80b70e6c0df4057832206fa028c41b037d013620a81be809736d40364049924a23ca023c4cf0b423882022c035029e039200dc2290c2a38e400d8707019d010e2998c0d1805010601d8669008e31c201fc6690007000c612403b8006217201cc00300dd00de0018764806b000c432403180061f7a017c003101100b60018a848053000c4a3402380061bf2010c0030f89007e001882a8033000c4374015800624da008c00310e5003e0018846801b000c3f9400b800620e2004c00310d5001620781be80070014006800b001202b400c800f002a004400181090d4216fc029880b0ff21b4c4034019800a200a00ac009001a002c0028011172a02b40a64011801e04040f58009001a002c00280ad002205d440584690b1a1b543fc81ab100d0046006800b000a002405687fa801f00340048db50022002a004c00b00120014006880101ca217c42b813d10b5002e3ee800b0fc2001400680090fae134453980c280171f8400281750d4216fc3ec8da30f9d0016002800900161f5a002c00b0012003400c800f000a065c4574005801a0064341855b002a04044fe800b000a00765cb84d704fe220411486831c72006c7128d070196010c0ed84e700420bd42838d60803709e42578a6e801f003400c86830a8a08a426b8df91c72002c004859f001e0c5c03c826d10b6343442f400f801a00640cb800e8033002c00488df001a002c00a809b0036006425181bf073e19aa00dc00b0012003400a809b00322e5c0b388ae8033002c00c800911be129400488da8033003400c81010016005404d84d70b3e10542c48349121a116200cc1bf0946006a00ac019002a002c2c3800d00122f9c061885e8033005414382830b0e042434d85a10016002408081eb120210d446a872511ba235c234801d043d00560058009003200544584019801a005426b85a10016006400f80219bf208a46d5401f802a002c004801b094a236a00dc00b0012237a00cc009115d005600684d70d56003e0df800b0012128c42f400b801a2e8c0068db5001604bc62d81090d36188c2d084d7001e03341fd81eb003207cc021803f002a33cc20a86ab04fa0a0c298801b0a121afc6a7807d0582062200dc4d70d560a0c02985a108e600c46a986e3164e007c6684015801e033400c803f03e6005c00a800d001604bc62d85a109ae29340d4801b19f608c4371401b87f600c402984730582122a00cc00f019a00340058c5b09ae00640108049033900660668db5025e316c482801903e21eac014802e801f0034005812f120a135c0078ac5003614240ef89051b6a009c0d68d3a803707445f4400f801e0034005812f0036316c2d084d7004602cc3d7802d1696357409685871a9e1c2c28486be805b014c238813109162bca011c00f001a002c0978c5b0036168426b802d0262122c00386a50046377426b85a10b121ebc29880310a12113459c8b4114fd008e2d0801b18b6122c2c3808f08a5003e006800b025e316c482811516da1004068800f004500b6160800a8047003400387ca80432c44663401b826a0782007cdb509ae091419087aa8017266c0068db5001e002c008c9f508da025a005c00d006a003c0028c5b00a611c42d686a30cde1a8432680210276038c1fd800b066e142435f8e35170208dc40383f106e212f402d81a30c12277410b89de8017316c1fd800d006a) (q (ReplayFast.packedGroup 4 0x84022868309ae156c6fc89fd003a128c033400580620044011801e80071344025805f1bf100060038001003600042d08b9d00060014170828319ca00546b981b700a900166728b9d000600546b981b7033601dc0038005000216840098113005a00dc0048c0b043a0a0c1228b8d0c36051407b848718b60d246a58017001e249c0318df500de01040788082802b00042d08b9d00063394170828301e603ec15f851116f6005200bc037048a2e343c1401385c2339414182c1186e0ae40928d72800b00940028b9d002a000a002c00100660094605822503660054002400180260b041708c0b000e00a42ae8ce5173a30fc09482b5000204946b9800313660c0c0ad802b0041004e1708c0b000e00a42ae822519ca2e741418027002e004c01285a3005a044c50c80f5006a000c02681f31405004e013801700260b8460580070052002410e8b9d009215f4039803f0075009e1708c0b000e00a42ae822519ca0a0c0138c3f007200d60168113006a168c02c82bf036e35ca01cc0250029009e6058007005215741128ce5173a0a0c0018057004e043c6bb810f005a07e44a0803588ba121c516401b981608946728b9d0506006c0fc84cf008e22b407d8027002a014200dcc0b03d608740f9800f807600f4004400b8012008c008800f0036) (ReplayFast.packedGroup 1 0x1780310032008c0058011000a00040f984a30005000600280310032002c0088001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19729 : (runProg 6 (evenMask 217) (s19729,get4 s19729 0) p19729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h47 h48 h52 h64 h78 h84 h90 h96 h98 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s19729 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4973 u14 14) u29 29) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z7078,Z940,Z940⟩,(R (R Z2081 u112 112) u120 120),Z3445⟩,⟨⟨(R Z269 u14 14),(R Z5143 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7512 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2283,Z3801⟩,⟨⟨(R u26 Z443 26),(R (R Z5705 u120 120) u124 124),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z7844 u52 52),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2640,(R (R (R Z4119 u14 14) u78 78) u127 127)⟩,⟨⟨Z598,(R Z6769 u28 28),Z598,Z598⟩,Z1862,(R u121 Z2957 121),Z4843⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5004 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R Z7147 u98 98),Z1051,Z1051⟩,Z2145,Z3550⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5234 u22 22) u29 29) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1364 u28 28),(R Z7593 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u48 (R u47 Z2402 47) 48),Z3862⟩,⟨⟨Z518,(R (R Z5787 u120 120) u127 127),Z518,Z518⟩,Z1720,Z2665,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z6816 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1908,(R u121 Z3059 121),(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5024 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z7255 u28 28) u52 52),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u47 Z2207 47),Z3642⟩,⟨⟨(R u7 Z339 7),Z5460,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1426 96),(R Z7696 u28 28),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u57 Z2509 57),Z4002⟩,⟨⟨Z550,(R (R Z5837 u124 124) u127 127),Z550,Z550⟩,Z1790,(R (R Z2770 u118 118) u125 125),Z4635⟩,⟨⟨(R u48 Z765 48),(R Z6858 u98 98),(R u48 Z765 48),(R u48 Z765 48)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3337,(R (R (R Z4917 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5047 u14 14) u78 78),Z164,Z164⟩,⟨(R u71 Z1167 71),Z7437,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u48 Z2247 48),Z3713⟩,⟨⟨Z387,(R (R Z5582 u29 29) u124 124),Z387,Z387⟩,⟨(R u96 Z1580 96),(R (R Z7757 u28 28) u52 52),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2556,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z581,Z6735,Z581,Z581⟩,Z1822,(R Z2874 u120 120),(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z6993 u28 28) u98 98),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2019 71),Z3384,(R (R (R (R Z4936 u14 14) u22 22) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4977 u14 14) u29 29) u78 78) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z961,Z7096,Z961,Z961⟩,(R u57 Z2089 57),Z3470⟩,⟨⟨Z292,(R Z5153 u84 84),Z292,Z292⟩,⟨(R u121 Z1279 121),(R (R Z7529 u28 28) u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2293 u112 112) u124 124),Z3823⟩,⟨⟨(R Z462 u14 14),(R Z5742 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u1 Z1666 1),Z2645,(R Z4149 u84 84)⟩,⟨⟨(R Z625 u29 29),Z6786,(R Z625 u29 29),(R Z625 u29 29)⟩,(R Z1867 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4850⟩⟩,⟨⟨⟨Z35,(R (R (R Z5009 u14 14) u78 78) u120 120),Z35,Z35⟩,⟨Z1058,Z7163,Z1058,Z1058⟩,(R (R Z2161 u46 46) u58 58),Z3572⟩,⟨⟨(R u71 Z327 71),(R Z5260 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1372,Z7613,Z1372,Z1372⟩,(R u48 (R u47 Z2409 47) 48),Z3868⟩,⟨⟨Z525,(R Z5793 u120 120),Z525,Z525⟩,Z1729,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z4419 u29 29) u127 127)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z6834,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,Z1920,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4900 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5028 u14 14) u78 78) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z7273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2224,Z3649⟩,⟨⟨(R u7 Z344 7),(R Z5472 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1490,Z7729,Z1490,Z1490⟩,(R u57 Z2518 57),Z4030⟩,⟨⟨Z557,(R (R Z5866 u120 120) u124 124),Z557,Z557⟩,Z1799,Z2827,(R Z4702 u124 124)⟩,⟨⟨(R u96 Z801 96),Z6865,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u7 Z1984 7),Z3352,(R (R (R Z4922 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5051 u14 14) u78 78) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z7451 u28 28) u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u48 Z2254 48),Z3754⟩,⟨⟨(R u1 Z402 1),(R Z5661 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1585 96),(R (R Z7768 u28 28) u52 52),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4097 u14 14) u78 78)⟩,⟨⟨Z585,Z6741,Z585,Z585⟩,Z1829,Z2888,(R Z4759 u84 84)⟩,⟨⟨Z859,(R Z7036 u52 52),Z859,Z859⟩,(R u48 Z2038 48),Z3390,(R (R Z4958 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4994 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z7124,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2117 121),Z3505⟩,⟨⟨(R Z298 u78 78),(R (R Z5184 u84 84) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z7578 u28 28),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,(R u47 Z2310 47),Z3829⟩,⟨⟨(R Z488 u78 78),(R Z5776 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,(R u65 Z1698 65),Z2655,(R (R Z4200 u22 22) u29 29)⟩,⟨⟨Z644,(R Z6796 u28 28),Z644,Z644⟩,Z1879,(R u57 Z3021 57),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5015 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R Z7192 u28 28),Z1070,Z1070⟩,(R (R Z2185 u110 110) u122 122),Z3608⟩,⟨⟨(R u71 Z331 71),(R Z5279 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R (R Z7644 u28 28) u98 98),Z1379,Z1379⟩,(R u47 Z2418 47),Z3883⟩,⟨⟨Z538,(R Z5810 u127 127),Z538,Z538⟩,Z1735,(R (R Z2740 u54 54) u61 61),(R Z4502 u120 120)⟩,⟨⟨(R u71 Z733 71),(R Z6841 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1931,(R (R Z3233 u61 61) u64 64),(R (R (R (R Z4907 u14 14) u29 29) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5033 u14 14) u78 78) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R Z7322 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2237 u111 111),Z3663⟩,⟨⟨(R u71 Z364 71),(R Z5503 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z7743 u28 28) u98 98),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2538 121),(R (R (R Z4054 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5872 u120 120) u124 124) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1813,Z2832,(R (R (R Z4734 u14 14) u22 22) u78 78)⟩,⟨⟨(R u1 Z817 1),Z6877,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u47 (R u7 Z1992 7) 47),Z3359,(R (R (R Z4927 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5055 u14 14) u78 78) u120 120) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1201,Z7468,Z1201,Z1201⟩,(R u48 Z2259 48),Z3763⟩,⟨⟨(R u65 Z422 65),(R Z5671 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1637 96),(R (R Z7801 u52 52) u98 98),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R (R Z2608 u118 118) u122 122),(R (R Z4106 u14 14) u78 78)⟩,⟨⟨Z589,Z6749,Z589,Z589⟩,(R Z1843 u52 52),(R u57 Z2939 57),Z4805⟩,⟨⟨Z897,Z7046,Z897,Z897⟩,(R u48 Z2047 48),Z3424,(R (R (R Z4963 u14 14) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4999 u14 14) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z7136 u28 28),Z982,Z982⟩,(R u121 Z2125 121),Z3524⟩,⟨⟨(R u71 Z318 71),(R (R Z5225 u22 22) u29 29),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1355,(R (R Z7589 u28 28) u98 98),Z1355,Z1355⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3858⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5782 u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,(R u65 Z1704 65),Z2661,(R Z4239 u22 22)⟩,⟨⟨Z651,(R Z6810 u98 98),Z651,Z651⟩,Z1900,(R u57 Z3031 57),Z4871⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5019 u14 14) u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z7200 u52 52),Z1105,Z1105⟩,Z2189,Z3632⟩,⟨⟨(R u7 Z335 7),(R (R Z5306 u22 22) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1390,(R (R Z7689 u28 28) u98 98),Z1390,Z1390⟩,(R u48 (R u47 Z2463 47) 48),Z3915⟩,⟨⟨Z544,(R Z5827 u127 127),Z544,Z544⟩,Z1770,Z2761,(R Z4582 u124 124)⟩,⟨⟨(R u71 Z745 71),(R Z6847 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1954,Z3323,(R (R (R Z4912 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5043 u14 14) u78 78),Z141,Z141⟩,⟨(R u7 Z1149 7),Z7404,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2241 u111 111),Z3690⟩,⟨⟨(R u71 Z368 71),(R Z5547 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z7749 u28 28),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,(R u121 Z2547 121),(R (R (R Z4067 u14 14) u29 29) u78 78)⟩,⟨⟨Z576,Z6726,Z576,Z576⟩,Z1817,Z2863,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),Z6939,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2007 71),Z3376,(R (R (R Z4932 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5070 u22 22) u84 84) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1222 96),(R Z7488 u52 52),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2266,Z3780⟩,⟨⟨(R u65 Z430 65),(R Z5699 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z7817 u52 52) u98 98),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2613,(R (R (R Z4112 u14 14) u78 78) u120 120)⟩,⟨⟨Z593,Z6757,Z593,Z593⟩,Z1852,(R u57 Z2947 57),(R (R Z4825 u29 29) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7071,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2069,Z3430,(R (R (R Z4968 u14 14) u29 29) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4974 u14 14) u29 29) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z7080 u52 52),Z943,Z943⟩,(R (R Z2082 u112 112) u120 120),Z3446⟩,⟨⟨(R Z270 u22 22),(R Z5144 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1274 121),Z7518,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2289 u112 112) u124 124),Z3803⟩,⟨⟨(R u26 Z450 26),(R (R Z5706 u120 120) u127 127),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z7848 u52 52),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2642,(R (R (R Z4120 u14 14) u78 78) u127 127)⟩,⟨⟨Z599,Z6782,Z599,Z599⟩,Z1863,(R u121 Z2961 121),(R Z4846 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5006 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z7153,Z1053,Z1053⟩,Z2151,Z3564⟩,⟨⟨(R u71 Z324 71),(R Z5248 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1365 u28 28),(R (R Z7595 u28 28) u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u48 (R u47 Z2404 47) 48),Z3863⟩,⟨⟨Z519,(R (R Z5788 u124 124) u127 127),Z519,Z519⟩,Z1723,Z2695,(R Z4387 u29 29)⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z6819 u28 28),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,Z1911,(R u121 Z3060 121),(R Z4882 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5025 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7256 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2217,Z3644⟩,⟨⟨(R u7 Z340 7),Z5468,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z7707 u98 98),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R u57 Z2512 57),Z4013⟩,⟨⟨Z551,(R Z5856 u127 127),Z551,Z551⟩,Z1791,(R Z2771 u125 125),Z4679⟩,⟨⟨(R u48 Z776 48),(R Z6859 u98 98),(R u48 Z776 48),(R u48 Z776 48)⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3339,(R (R (R (R Z4918 u14 14) u78 78) u84 84) u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5048 u14 14) u78 78) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z7445 u28 28) u98 98),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u48 Z2248 48),Z3725⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5584 u29 29) u120 120) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1581 96),(R Z7759 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2560,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z582,Z6737,Z582,Z582⟩,Z1823,(R (R Z2875 u120 120) u127 127),(R (R (R Z4748 u14 14) u78 78) u120 120)⟩,⟨⟨(R u65 Z853 65),(R Z6994 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2022 71),Z3385,(R (R Z4955 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z4978 u14 14) u29 29) u78 78) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),(R Z7097 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2095 57),Z3471⟩,⟨⟨(R Z294 u78 78),(R (R Z5155 u84 84) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1280 121),(R Z7559 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2294 u112 112) u124 124),Z3826⟩,⟨⟨Z470,(R Z5746 u127 127),Z470,Z470⟩,(R u1 Z1672 1),Z2646,(R Z4154 u84 84)⟩,⟨⟨Z637,Z6788,Z637,Z637⟩,(R Z1868 u98 98),Z3018,(R Z4856 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5010 u14 14) u78 78) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1062,(R Z7168 u52 52),Z1062,Z1062⟩,(R (R Z2162 u46 46) u58 58),Z3575⟩,⟨⟨(R u71 Z328 71),(R (R Z5267 u22 22) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1373,Z7614,Z1373,Z1373⟩,(R u48 (R u47 Z2411 47) 48),Z3875⟩,⟨⟨Z526,(R Z5794 u124 124),Z526,Z526⟩,Z1732,(R (R (R Z2718 u84 84) u120 120) u124 124),Z4472⟩,⟨⟨(R u7 Z722 7),Z6835,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1923,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4903 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5030 u14 14) u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z7288 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2225,Z3651⟩,⟨⟨(R u71 Z361 71),(R Z5480 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7739 u28 28) u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2521 57),(R Z4045 u127 127)⟩,⟨⟨Z559,(R (R Z5868 u124 124) u127 127),Z559,Z559⟩,Z1802,Z2828,(R Z4708 u127 127)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z6867 u52 52),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u47 (R u7 Z1986 7) 47),Z3353,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u78 78)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R (R Z5052 u14 14) u78 78) u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1175 71),(R Z7452 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u48 Z2255 48),Z3756⟩,⟨⟨(R u65 Z415 65),Z5663,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1590,Z7793,Z1590,Z1590⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z586,Z6743,Z586,Z586⟩,Z1831,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4767 u84 84) u127 127)⟩,⟨⟨Z864,Z7038,Z864,Z864⟩,(R u48 Z2041 48),Z3413,(R (R Z4960 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4996 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z7132 u28 28),Z971,Z971⟩,(R u121 Z2119 121),Z3512⟩,⟨⟨(R u7 Z304 7),(R (R Z5187 u84 84) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z7584,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,(R (R Z2320 u46 46) u61 61),Z3830⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5778 u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,(R u65 Z1700 65),Z2658,(R Z4211 u22 22)⟩,⟨⟨(R Z646 u78 78),Z6802,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1893,(R u57 Z3022 57),(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5016 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z7195,Z1072,Z1072⟩,(R (R Z2186 u98 98) u122 122),Z3610⟩,⟨⟨(R u71 Z332 71),(R (R Z5284 u22 22) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,(R Z7645 u28 28),Z1381,Z1381⟩,(R u47 Z2427 47),Z3884⟩,⟨⟨Z540,(R Z5813 u127 127),Z540,Z540⟩,Z1736,(R (R Z2741 u54 54) u61 61),(R Z4506 u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z6843 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1937,Z3317,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5034 u14 14) u78 78) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z7354 u28 28) u98 98),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2238 u111 111),Z3670⟩,⟨⟨(R u71 Z365 71),(R Z5505 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1499 u125 125),(R (R Z7744 u28 28) u98 98),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2541 121),(R (R (R Z4055 u14 14) u22 22) u78 78)⟩,⟨⟨Z573,(R Z6721 u28 28),Z573,Z573⟩,Z1814,Z2834,(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z6879 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u47 (R u7 Z1995 7) 47),Z3372,(R (R (R Z4928 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5056 u14 14) u78 78) u124 124) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),Z7469,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,(R u48 Z2260 48),Z3775⟩,⟨⟨(R u65 Z424 65),(R Z5678 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1638 96),(R Z7808 u98 98),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R (R Z2610 u98 98) u122 122),(R (R Z4107 u14 14) u78 78)⟩,⟨⟨Z590,Z6753,Z590,Z590⟩,Z1849,(R u57 Z2940 57),Z4808⟩,⟨⟨Z909,Z7048,Z909,Z909⟩,(R u48 Z2050 48),Z3425,(R (R (R Z4964 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5000 u14 14) u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z7141,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u121 Z2126 121),Z3545⟩,⟨⟨(R u71 Z319 71),(R (R Z5229 u22 22) u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,(R Z7590 u28 28),Z1358,Z1358⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3859⟩,⟨⟨Z503,(R Z5783 u120 120),Z503,Z503⟩,(R Z1706 u98 98),Z2662,(R (R Z4251 u22 22) u127 127)⟩,⟨⟨Z705,Z6811,Z705,Z705⟩,Z1902,(R u57 Z3032 57),Z4872⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5020 u14 14) u78 78) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z7217 u28 28),Z1108,Z1108⟩,(R u47 Z2194 47),Z3633⟩,⟨⟨(R u7 Z336 7),(R (R Z5307 u22 22) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1391,(R Z7690 u28 28),Z1391,Z1391⟩,(R u48 Z2472 48),Z3931⟩,⟨⟨Z546,(R Z5831 u127 127),Z546,Z546⟩,Z1787,(R (R Z2766 u118 118) u125 125),(R Z4587 u127 127)⟩,⟨⟨(R u71 Z748 71),Z6851,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3326,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z157,(R (R (R Z5044 u14 14) u78 78) u120 120),Z157,Z157⟩,⟨(R u71 Z1158 71),(R Z7413 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2242,Z3696⟩,⟨⟨(R u71 Z369 71),(R Z5553 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z7750 u28 28),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,(R u121 Z2548 121),(R (R Z4074 u14 14) u78 78)⟩,⟨⟨Z577,Z6731,Z577,Z577⟩,Z1818,Z2864,(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z6961 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2010 71),Z3378,(R (R (R Z4933 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7491 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2270,Z3784⟩,⟨⟨(R u65 Z431 65),(R Z5701 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1649 96),Z7823,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2632,(R (R (R Z4115 u14 14) u78 78) u124 124)⟩,⟨⟨Z595,Z6759,Z595,Z595⟩,Z1853,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4838⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7072 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z2077 u112 112) u120 120),Z3437,(R (R (R Z4969 u14 14) u29 29) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4975 u14 14) u29 29) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,Z7082,Z954,Z954⟩,Z2083,Z3449⟩,⟨⟨Z286,(R (R Z5145 u84 84) u120 120),Z286,Z286⟩,⟨(R u121 Z1276 121),(R Z7520 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2290 u112 112),Z3805⟩,⟨⟨(R u26 Z456 26),(R (R Z5707 u124 124) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1659,(R Z7851 u52 52),Z1659,Z1659⟩,Z2643,(R Z4145 u84 84)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z6783 u28 28),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,Z1864,(R u121 Z2962 121),(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5007 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,Z7154,Z1054,Z1054⟩,(R (R Z2157 u46 46) u58 58),Z3568⟩,⟨⟨(R u71 Z325 71),(R (R Z5256 u22 22) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1369,(R Z7596 u28 28),Z1369,Z1369⟩,(R u48 (R u47 Z2407 47) 48),Z3864⟩,⟨⟨Z522,Z5790,Z522,Z522⟩,Z1724,(R (R Z2713 u120 120) u124 124),(R Z4397 u29 29)⟩,⟨⟨(R u7 Z716 7),(R Z6829 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1914,(R (R Z3069 u124 124) u127 127),(R Z4893 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5026 u14 14) u78 78) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7265 u98 98),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2219,Z3645⟩,⟨⟨(R u7 Z341 7),Z5469,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1484,Z7713,Z1484,Z1484⟩,(R u57 Z2515 57),Z4014⟩,⟨⟨Z553,(R (R Z5861 u120 120) u127 127),Z553,Z553⟩,Z1792,Z2825,(R Z4689 u127 127)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z6861 u52 52) u98 98),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,Z1977,Z3341,(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5049 u14 14) u78 78) u124 124),Z189,Z189⟩,⟨(R u71 Z1171 71),(R Z7446 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u48 Z2249 48),Z3732⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5586 u29 29) u124 124) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1582 96),(R (R Z7761 u28 28) u52 52),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2570,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨Z583,(R Z6738 u28 28),Z583,Z583⟩,Z1825,(R (R Z2876 u120 120) u127 127),(R (R (R Z4749 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z6999 u28 28) u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2030,Z3386,(R (R Z4956 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4991 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z7103,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2112 121),Z3473⟩,⟨⟨(R Z295 u78 78),(R Z5161 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1282 u90 90),(R Z7566 u52 52),(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2295,Z3827⟩,⟨⟨Z481,(R (R Z5750 u120 120) u124 124),Z481,Z481⟩,(R u1 Z1674 1),Z2647,(R Z4173 u84 84)⟩,⟨⟨Z638,Z6789,Z638,Z638⟩,(R Z1870 u98 98),(R u57 Z3019 57),(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5011 u14 14) u78 78) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,Z7169,Z1064,Z1064⟩,Z2166,Z3579⟩,⟨⟨(R u71 Z329 71),(R (R Z5275 u22 22) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z7629,Z1375,Z1375⟩,(R u47 Z2412 47),Z3880⟩,⟨⟨Z529,(R Z5804 u120 120),Z529,Z529⟩,Z1733,Z2719,Z4478⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z6837 u52 52),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,Z1924,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z4904 u14 14) u22 22) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5031 u14 14) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),Z7289,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2230,Z3656⟩,⟨⟨(R u71 Z362 71),(R Z5498 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7740 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2522 57),(R Z4047 u127 127)⟩,⟨⟨Z561,(R (R Z5869 u120 120) u124 124),Z561,Z561⟩,Z1805,Z2829,(R Z4719 u127 127)⟩,⟨⟨Z811,Z6874,Z811,Z811⟩,(R u7 Z1987 7),Z3355,(R (R (R Z4925 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5053 u14 14) u78 78) u127 127),Z194,Z194⟩,⟨Z1182,(R Z7461 u98 98),Z1182,Z1182⟩,Z2256,Z3760⟩,⟨⟨(R u65 Z418 65),Z5668,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1591,(R Z7798 u98 98),Z1591,Z1591⟩,Z2590,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z587,Z6744,Z587,Z587⟩,Z1833,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4783 u22 22) u127 127)⟩,⟨⟨(R u26 Z873 26),Z7042,(R u26 Z873 26),(R u26 Z873 26)⟩,Z2042,Z3415,(R (R Z4961 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4997 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z7133 u28 28),Z973,Z973⟩,(R u121 Z2121 121),Z3519⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7586 u52 52),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2339,Z3833⟩,⟨⟨(R Z490 u90 90),Z5779,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u65 Z1701 65),Z2659,(R Z4223 u22 22)⟩,⟨⟨(R Z647 u78 78),(R Z6804 u52 52),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1894,(R u57 Z3029 57),Z4868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5017 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z7197,Z1075,Z1075⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3611⟩,⟨⟨(R u71 Z333 71),(R (R Z5291 u22 22) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1388,(R (R Z7650 u28 28) u52 52),Z1388,Z1388⟩,(R u48 (R u47 Z2459 47) 48),Z3895⟩,⟨⟨Z541,(R (R Z5815 u120 120) u127 127),Z541,Z541⟩,Z1738,(R (R Z2743 u54 54) u61 61),(R Z4510 u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z6844 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1948 u46 46) u54 54),Z3319,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5035 u14 14) u78 78) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z7355 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2239,Z3672⟩,⟨⟨(R u71 Z366 71),(R Z5536 u29 29),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,(R (R (R Z7746 u28 28) u52 52) u98 98),Z1553,Z1553⟩,(R u121 Z2542 121),(R (R (R Z4065 u14 14) u29 29) u78 78)⟩,⟨⟨Z574,(R Z6723 u98 98),Z574,Z574⟩,Z1815,Z2836,(R (R (R Z4737 u14 14) u29 29) u78 78)⟩,⟨⟨(R u1 Z828 1),Z6880,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u7 Z1996 7),Z3373,(R (R (R Z4929 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u32 32),(R Z7484 u52 52),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u48 Z2261 48),Z3776⟩,⟨⟨(R u65 Z427 65),(R Z5686 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z7810 u52 52) u98 98),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z4108 u14 14) u78 78)⟩,⟨⟨Z591,(R Z6754 u28 28),Z591,Z591⟩,Z1850,(R u57 Z2945 57),Z4809⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7049,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2053,Z3427,(R (R (R Z4965 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5001 u14 14) u78 78) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z7144,Z1023,Z1023⟩,(R u121 Z2128 121),Z3546⟩,⟨⟨(R u71 Z320 71),(R (R Z5231 u22 22) u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1361,(R Z7591 u28 28),Z1361,Z1361⟩,(R (R Z2346 u110 110) u125 125),Z3860⟩,⟨⟨Z514,(R Z5785 u127 127),Z514,Z514⟩,Z1714,Z2663,Z4353⟩,⟨⟨(R u7 Z707 7),Z6813,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1903,(R u57 Z3033 57),(R Z4873 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5021 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z7249 u28 28) u98 98),Z1114,Z1114⟩,(R u47 Z2196 47),Z3635⟩,⟨⟨(R u7 Z337 7),(R (R Z5309 u22 22) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R Z7693 u28 28),Z1392,Z1392⟩,(R (R u48 (R Z2480 u46 46) 48) u64 64),Z3955⟩,⟨⟨Z547,(R Z5834 u127 127),Z547,Z547⟩,Z1788,(R (R Z2767 u118 118) u125 125),(R Z4614 u124 124)⟩,⟨⟨(R Z754 u111 111),Z6852,(R Z754 u111 111),(R Z754 u111 111)⟩,(R (R Z1973 u98 98) u118 118),Z3328,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5045 u14 14) u78 78) u124 124),Z162,Z162⟩,⟨(R u71 Z1161 71),Z7416,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u48 Z2243 48),Z3708⟩,⟨⟨(R u71 Z370 71),(R (R Z5574 u29 29) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1578 u32 32),(R (R Z7752 u28 28) u52 52),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u121 Z2550 121),(R (R Z4075 u14 14) u78 78)⟩,⟨⟨Z579,Z6733,Z579,Z579⟩,Z1819,(R (R Z2872 u120 120) u127 127),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R u65 Z847 65),Z6966,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2013 71),Z3380,(R (R (R (R Z4934 u14 14) u22 22) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5106 u29 29) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z7497,Z1235,Z1235⟩,Z2272,Z3787⟩,⟨⟨Z436,(R Z5702 u120 120),Z436,Z436⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7825 u52 52),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R Z2634 u52 52),(R (R (R Z4116 u14 14) u78 78) u124 124)⟩,⟨⟨Z596,Z6760,Z596,Z596⟩,Z1854,(R u121 Z2955 121),Z4839⟩,⟨⟨Z926,Z7075,Z926,Z926⟩,(R Z2078 u112 112),Z3441,(R (R (R Z4970 u14 14) u29 29) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4976 u14 14) u29 29) u78 78) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z7084,Z958,Z958⟩,(R u57 Z2086 57),Z3469⟩,⟨⟨Z289,(R (R Z5146 u84 84) u124 124),Z289,Z289⟩,⟨(R u121 Z1277 121),(R Z7527 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2291 u112 112) u124 124),Z3806⟩,⟨⟨(R u26 Z460 26),Z5719,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u1 Z1663 1),Z2644,(R Z4147 u84 84)⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z6785 u98 98),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,(R Z1866 u98 98),(R u121 Z2963 121),(R Z4848 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5008 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z7159,Z1056,Z1056⟩,(R (R Z2159 u46 46) u58 58),Z3569⟩,⟨⟨(R u71 Z326 71),(R (R Z5257 u22 22) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1370,(R Z7607 u98 98),Z1370,Z1370⟩,(R u48 (R u47 Z2408 47) 48),Z3866⟩,⟨⟨Z523,Z5791,Z523,Z523⟩,Z1726,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4399 u29 29)⟩,⟨⟨(R u7 Z719 7),(R Z6831 u98 98),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1919,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4897 u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5027 u14 14) u78 78) u124 124),Z88,Z88⟩,⟨Z1129,(R Z7267 u98 98),Z1129,Z1129⟩,Z2223,Z3647⟩,⟨⟨(R u7 Z342 7),(R Z5470 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,Z7717,Z1487,Z1487⟩,(R u57 Z2516 57),Z4015⟩,⟨⟨Z555,(R Z5864 u124 124),Z555,Z555⟩,Z1794,Z2826,(R Z4691 u127 127)⟩,⟨⟨(R u96 Z790 96),Z6864,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u7 Z1981 7),Z3351,(R (R (R (R Z4920 u14 14) u78 78) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5050 u14 14) u78 78) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),(R Z7448 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u48 Z2253 48),Z3735⟩,⟨⟨(R u1 Z398 1),Z5653,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1584 96),(R (R Z7764 u28 28) u52 52),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨Z584,(R Z6740 u98 98),Z584,Z584⟩,Z1827,(R Z2877 u127 127),(R (R (R Z4750 u14 14) u78 78) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z7032 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2036,Z3388,(R (R Z4957 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4993 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z7106,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2115 121),Z3501⟩,⟨⟨Z296,(R Z5183 u84 84),Z296,Z296⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z7568 u28 28),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,(R u47 Z2306 47),Z3828⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5759 u124 124),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u1 Z1675 1),Z2649,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z641,(R Z6791 u52 52),Z641,Z641⟩,Z1871,(R u57 Z3020 57),Z4859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5012 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z7191,Z1067,Z1067⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3606⟩,⟨⟨(R u71 Z330 71),(R (R Z5276 u22 22) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1377,Z7636,Z1377,Z1377⟩,(R u47 Z2413 47),Z3881⟩,⟨⟨Z535,(R Z5806 u127 127),Z535,Z535⟩,Z1734,Z2735,Z4494⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z6840 u28 28) u98 98),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,Z1925,(R u47 Z3231 47),(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5032 u14 14) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z7292 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2236 u111 111),Z3661⟩,⟨⟨(R u71 Z363 71),(R Z5502 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7741 u28 28) u98 98),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2535 121),(R (R (R Z4049 u14 14) u78 78) u84 84)⟩,⟨⟨Z564,(R (R Z5871 u124 124) u127 127),Z564,Z564⟩,Z1808,Z2830,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6876 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1990 7),Z3357,(R (R (R Z4926 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5054 u14 14) u78 78) u120 120) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1189,(R Z7463 u98 98),Z1189,Z1189⟩,Z2258,Z3762⟩,⟨⟨(R u65 Z421 65),(R Z5670 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1605 u127 127),(R Z7799 u98 98),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z4105 u14 14) u78 78)⟩,⟨⟨Z588,(R Z6746 u52 52),Z588,Z588⟩,Z1836,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4802⟩,⟨⟨(R u26 Z879 26),(R Z7043 u28 28),(R u26 Z879 26),(R u26 Z879 26)⟩,(R u48 Z2044 48),Z3422,(R (R Z4962 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4998 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R (R Z7135 u28 28) u52 52),Z976,Z976⟩,(R u121 Z2123 121),Z3522⟩,⟨⟨(R u7 Z317 7),(R (R Z5221 u22 22) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R Z7588 u28 28),Z1341,Z1341⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3854⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5780 u120 120),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R u65 Z1703 65),Z2660,(R Z4231 u22 22)⟩,⟨⟨(R Z649 u78 78),(R Z6808 u28 28),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1899,(R u57 Z3030 57),Z4870⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5018 u14 14) u78 78) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z7198,Z1103,Z1103⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),Z3613⟩,⟨⟨Z334,(R (R Z5302 u22 22) u127 127),Z334,Z334⟩,⟨Z1389,Z7672,Z1389,Z1389⟩,(R u48 (R u47 Z2461 47) 48),(R Z3903 u84 84)⟩,⟨⟨Z543,(R (R Z5816 u124 124) u127 127),Z543,Z543⟩,Z1765,(R (R Z2744 u54 54) u61 61),Z4539⟩,⟨⟨(R u71 Z742 71),(R (R Z6846 u28 28) u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1950 u46 46) u54 54),Z3321,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5042 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z7360 u28 28) u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2240 u111 111),Z3689⟩,⟨⟨(R u71 Z367 71),(R Z5545 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1571,(R (R Z7747 u28 28) u98 98),Z1571,Z1571⟩,(R u121 Z2544 121),(R (R (R Z4066 u14 14) u29 29) u78 78)⟩,⟨⟨Z575,Z6724,Z575,Z575⟩,Z1816,Z2838,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z6883 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u47 (R u7 Z1997 7) 47),Z3375,(R (R (R Z4931 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5069 u22 22) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1210 96),Z7485,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2262,Z3778⟩,⟨⟨(R u65 Z428 65),Z5698,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z7813 u52 52) u98 98),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z4111 u14 14) u78 78) u120 120)⟩,⟨⟨Z592,(R Z6756 u98 98),Z592,Z592⟩,Z1851,(R u57 Z2946 57),(R Z4810 u120 120)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7051 u52 52),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2057,Z3428,(R (R (R Z4967 u14 14) u29 29) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5002 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z7145 u98 98),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,Z2136,Z3547⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5232 u22 22) u29 29) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1363 u28 28),(R Z7592 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2347 u111 111) u125 125),Z3861⟩,⟨⟨Z515,(R (R Z5786 u120 120) u124 124),Z515,Z515⟩,Z1715,Z2664,(R Z4365 u127 127)⟩,⟨⟨(R u7 Z710 7),Z6814,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1905,(R u121 Z3058 121),(R Z4874 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5023 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7252 u28 28),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2198,Z3641⟩,⟨⟨(R u7 Z338 7),(R Z5453 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R (R Z7695 u28 28) u52 52),Z1393,Z1393⟩,Z2507,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z548,(R (R Z5836 u120 120) u127 127),Z548,Z548⟩,Z1789,(R (R Z2769 u118 118) u125 125),Z4632⟩,⟨⟨Z758,(R Z6856 u98 98),Z758,Z758⟩,(R (R Z1974 u110 110) u118 118),Z3335,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5046 u14 14) u78 78) u127 127),Z163,Z163⟩,⟨(R u71 Z1165 71),Z7427,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2244,Z3710⟩,⟨⟨Z386,(R (R Z5576 u29 29) u127 127),Z386,Z386⟩,⟨(R Z1579 u29 29),(R Z7753 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u121 Z2551 121),(R (R Z4076 u14 14) u78 78)⟩,⟨⟨Z580,Z6734,Z580,Z580⟩,Z1820,(R (R Z2873 u120 120) u127 127),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),Z6987,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2016 71),Z3382,(R (R (R (R Z4935 u14 14) u22 22) u78 78) u124 124)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5111 u29 29) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7499 u52 52),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2277,Z3789⟩,⟨⟨Z440,(R Z5704 u127 127),Z440,Z440⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z7832 u52 52),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R Z2635 u52 52),(R (R (R Z4118 u14 14) u78 78) u127 127)⟩,⟨⟨Z597,(R Z6762 u52 52),Z597,Z597⟩,Z1861,(R u121 Z2956 121),Z4840⟩,⟨⟨Z938,Z7077,Z938,Z938⟩,(R (R Z2080 u112 112) u120 120),Z3443,(R (R (R Z4971 u14 14) u29 29) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19729 ok19729)
