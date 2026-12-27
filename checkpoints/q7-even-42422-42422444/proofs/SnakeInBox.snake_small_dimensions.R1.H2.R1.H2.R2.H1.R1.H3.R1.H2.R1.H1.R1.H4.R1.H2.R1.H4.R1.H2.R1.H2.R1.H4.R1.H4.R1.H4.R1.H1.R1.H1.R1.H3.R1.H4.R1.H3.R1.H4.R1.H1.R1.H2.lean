import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s24435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9329164384) (lf 57349) (lf 57349)) (node (lf 15503646887) (lf 1035926878798266420) (lf 15503646887) (lf 15503646887)) (node (lf 13960298636) (lf 8781397859094644441110) (lf 13960298636) (lf 13960298636)) (lf 3227927)) (node (node (lf 1155085) (lf 126450682888216) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1035933475868033088) (lf 7449468971) (lf 7449468971)) (node (lf 69825364451359) (lf 7305676355290286866468) (lf 69825364451359) (lf 69825364451359)) (lf 3277139)) (node (node (lf 1286291) (lf 981870486714122268) (lf 1286291) (lf 1286291)) (node (lf 30239992635415) (lf 1035953266674679908) (lf 30239992635415) (lf 30239992635415)) (node (lf 1071986469458690218) (lf 936853181466968126) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 125353386082328)) (node (node (lf 14966579355) (lf 8634058105779951190060) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 828755799051681800) (lf 175926222913568) (lf 175926222913568)) (lf 9445818463007429755056) (lf 100064618414134))) (node (node (node (lf 1597573) (lf 128651921129578) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 1035927976699035702) (lf 12416589961) (lf 12416589961)) (node (lf 14966989007) (lf 1071984264730230806) (lf 14966989007) (lf 14966989007)) (lf 3309863)) (node (node (lf 647179) (lf 126452293746712) (lf 647179) (lf 647179)) (node (lf 62126769446957) (lf 1053967664244621384) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772459235) (lf 909828290939273254) (lf 15772459235) (lf 15772459235)) (lf 3441003)) (node (node (lf 819742003734659206) (lf 1035913683048071196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 6272523563778688778248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69826572574827) (lf 8781650089261079969866) (lf 69826572574827) (lf 69826572574827)) (lf 1053928081825431563)) (node (node (lf 106113677893777) (lf 1053936879261270060) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545760) (lf 8191210127429340741640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023655) (lf 1026926274868150283))) (node (node (node (lf 4630814725) (lf 94562832187416) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 1026920778652483638) (lf 15772000427) (lf 15772000427)) (node (lf 12396716473473078771728) (lf 6125057710773940551712) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3473717)) (node (node (lf 7600842271574581133446) (lf 774704905868115996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 1053962166686449754) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062977070778040484) (lf 1044943976610185258) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3375481)) (node (node (lf 14698111123) (lf 1080949680529866780) (lf 14698111123) (lf 14698111123)) (node (lf 104466222563498) (lf 828747002958528520) (lf 104466222563498) (lf 104466222563498)) (lf 132507192058031) (lf 1080958476085461003)) (node (node (lf 15235080355) (lf 8486367063997741006900) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715013) (lf 1071984263790706696) (lf 55530236715013) (lf 55530236715013)) (lf 17248944320) (lf 9060728904))) (node (node (node (lf 1122313) (lf 864791188308672536) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 981890278326222912) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107586635) (lf 127555698163744) (lf 6107586635) (lf 6107586635)) (lf 3162439)) (node (node (lf 10805715081) (lf 819740900531290140) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 119855224127578) (lf 12282388643) (lf 12282388643)) (node (lf 9076870068535266164902) (lf 108863999754308) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9059893259)) (node (node (lf 2214846491) (lf 8043645201829859950636) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956087) (lf 6272631650169745866760) (lf 69823350956087) (lf 69823350956087)) (lf 132507192074417) (lf 1026919677798285323)) (node (node (lf 11611185285) (lf 8855419039062914973748) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142154248) (lf 127555697999884) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3260681) (lf 119855828156506)))) (node (node (node (node (lf 548869) (lf 125353386246244) (lf 548869) (lf 548869)) (node (lf 11208532105) (lf 1080962874669400116) (lf 11208532105) (lf 11208532105)) (node (lf 5436465227) (lf 891813891356016662) (lf 5436465227) (lf 5436465227)) (lf 3490073)) (node (node (lf 9887652997286160605194) (lf 119853210615832) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879702699) (lf 1026940568519524424) (lf 11879702699) (lf 11879702699)) (node (lf 122610177917086) (lf 8781442902787499622436) (lf 122610177917086) (lf 122610177917086)) (lf 3490145)) (node (node (lf 1482909) (lf 1053928081825792028) (lf 1482909) (lf 1482909)) (node (lf 11437512784544503578646) (lf 1080989262948466788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16175177963) (lf 1071984267414585406) (lf 16175177963) (lf 16175177963)) (lf 9060728856)) (node (node (lf 35736342732825) (lf 1026915279752134700) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744825) (lf 7674638242969750470664) (lf 141300197744825) (lf 141300197744825)) (lf 679987) (lf 1026920779927552054))) (node (node (node (lf 1597575) (lf 774704900767711256) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 100064014434358) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 7453205266386399789082) (lf 16040714443) (lf 16040714443)) (lf 3309867)) (node (node (lf 1302673) (lf 131949449314328) (lf 1302673) (lf 1302673)) (node (lf 11216124826914795126800) (lf 1053968763756265544) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15504007363) (lf 1071957877524906022) (lf 15504007363) (lf 15504007363)) (lf 3309935)) (node (node (lf 1261025489527685128) (lf 85770363469852) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416639157) (lf 1044912088490803208) (lf 12416639157) (lf 12416639157)) (lf 69826572574799) (lf 810742494416699403)) (node (node (lf 105563922071696) (lf 8043600170231632674868) (lf 105563922071696) (lf 105563922071696)) (node (lf 1597507) (lf 127552476184584) (lf 1597507) (lf 1597507)) (lf 25233924214) (lf 105561572507659))) (node (node (node (lf 1155205) (lf 1053936877918584856) (lf 1155205) (lf 1155205)) (node (lf 8633859947400709554314) (lf 8855491097756464660534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1522266157645053970) (lf 6272640670563140157472) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3522871)) (node (node (lf 3288473613) (lf 810733699665920028) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 8486529214475047567450) (lf 16174686353) (lf 16174686353)) (node (lf 56631493189671) (lf 127555698294832) (lf 56631493189671) (lf 56631493189671)) (lf 3473785)) (node (node (lf 2214830107) (lf 8043591158634331406380) (lf 2214830107) (lf 2214830107)) (node (lf 104465551409306) (lf 7674539163777948139528) (lf 104465551409306) (lf 104465551409306)) (lf 1080995317913796782) (lf 819754097288069172)) (node (node (lf 1351717) (lf 981883680853655604) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 6125039685380314759180) (lf 56630151028807) (lf 56630151028807)) (lf 3260675) (lf 1026940570868416602))) (node (node (node (lf 9740205138888510980100) (lf 1080963973643681816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 981890279936835648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610245001371) (lf 936836688792551456) (lf 122610245001371) (lf 122610245001371)) (lf 3342663)) (node (node (lf 14027071633) (lf 8855256896282189807644) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 125352379449440) (lf 1482805) (lf 1482805)) (node (lf 16175145191) (lf 909835988728627270) (lf 16175145191) (lf 16175145191)) (lf 126452897726475)) (node (node (lf 2080595991) (lf 864785694911365164) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 7674584199774221926408) (lf 69823216672799) (lf 69823216672799)) (lf 132507057856721) (lf 1053941275965161483)) (node (node (lf 15369281669) (lf 1035926877187604532) (lf 15369281669) (lf 15369281669)) (node (lf 13893198019) (lf 1071984264059142156) (lf 13893198019) (lf 13893198019)) (lf 3195149) (lf 125353654517856)))) (node (node (node (node (lf 286739) (lf 125353654730852) (lf 286739) (lf 286739)) (node (lf 15637880999) (lf 864791190456238134) (lf 15637880999) (lf 15637880999)) (node (lf 5302214727) (lf 1071957876451164182) (lf 5302214727) (lf 5302214727)) (lf 3178785)) (node (node (lf 11611021453) (lf 128649974775832) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 119854821228616) (lf 12819226795) (lf 12819226795)) (node (lf 6510223393) (lf 7674737337554715590692) (lf 6510223393) (lf 6510223393)) (lf 3424613)) (node (node (lf 30238247673875) (lf 981870487116922908) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 1053968764695822438) (lf 101717107859607) (lf 101717107859607)) (node (lf 16175177957) (lf 127558247759940) (lf 16175177957) (lf 16175177957)) (lf 810733698323546123)) (node (node (lf 35736342700049) (lf 94566053838892) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115557171361) (lf 891813890416492552) (lf 106115557171361) (lf 106115557171361)) (lf 1859763) (lf 100064887291958))) (node (node (node (lf 1597587) (lf 1026906483658555416) (lf 1597587) (lf 1597587)) (node (lf 1044936280432230536) (lf 8855419040162426601526) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1712209) (lf 828755800259641370) (lf 1712209) (lf 1712209)) (lf 3457325)) (node (node (lf 1433739) (lf 7084324429206577840156) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 1080992560946430024) (lf 132503030849709) (lf 132503030849709)) (node (lf 8634112179769926238370) (lf 1071947978161815590) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441009)) (node (node (lf 85232590831888008332066826) (lf 1026906485403975708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819341467) (lf 828744803935240200) (lf 12819341467) (lf 12819341467)) (lf 69826438291535) (lf 981879285827190828)) (node (node (lf 3422871587) (lf 8633895980591412068404) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 8781541966586139164680) (lf 5033746499) (lf 5033746499)) (lf 2105533) (lf 125353654517832))) (node (node (node (lf 73735) (lf 981883680853491736) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 100064014827574) (lf 24741897609229) (lf 24741897609229)) (node (lf 2023623) (lf 828755800662294560) (lf 2023623) (lf 2023623)) (lf 3440961)) (node (node (lf 5435957257) (lf 8486313007608072929308) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 1026940570264436826) (lf 3691421747) (lf 3691421747)) (node (lf 13208400242012121219110) (lf 127555160539184) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847)) (node (node (lf 88521223397517) (lf 7084369473998944649260) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548445) (lf 7010483398720960593928) (lf 1548445) (lf 1548445)) (lf 1076488969238724782) (lf 981883683873701940)) (node (node (lf 10773348927599370608674) (lf 1053941275965325364) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736546106338197510) (lf 828753600296828940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3449251) (lf 1053962168632688730))) (node (node (node (lf 106507) (lf 1026926274868150296) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1053947873035288640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698496154) (lf 1044943975939096608) (lf 14698496154) (lf 14698496154)) (lf 3244363)) (node (node (lf 3422740499) (lf 8043645193033766928412) (lf 3422740499) (lf 3422740499)) (node (lf 169328347856932) (lf 126451891093600) (lf 169328347856932) (lf 169328347856932)) (node (lf 61030076604459) (lf 1071965575314260038) (lf 61030076604459) (lf 61030076604459)) (lf 98965106622488)) (node (node (lf 6375596055) (lf 1035922479140896812) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 747672309497905160) (lf 12953575583) (lf 12953575583)) (lf 141303419314353) (lf 1080962875944468532)) (node (node (lf 1368103) (lf 98964503003188) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 720658408315027478) (lf 15772246211) (lf 15772246211)) (lf 3162383) (lf 128649974775819)))) (node (node (node (node (lf 1106053) (lf 126453166309478) (lf 1106053) (lf 1106053)) (node (lf 15637815461) (lf 864791192066850870) (lf 15637815461) (lf 15637815461)) (node (lf 7449731143) (lf 1071939182068793366) (lf 7449731143) (lf 7449731143)) (lf 3227941)) (node (node (lf 11611119757) (lf 1053967664244621336) (lf 11611119757) (lf 11611119757)) (node (lf 16040583343) (lf 131948912312392) (lf 16040583343) (lf 16040583343)) (node (lf 7181475939) (lf 828759099599880230) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 10256632915856673923078) (lf 8855419025868775440412) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135801968320663) (lf 1080992561886003306) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676909) (lf 1044949476047454278) (lf 15906676909) (lf 15906676909)) (lf 85770967449628)) (node (node (lf 87046200935750735069642768) (lf 8634112148975479734316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197695649) (lf 1071957875511640072) (lf 141300197695649) (lf 141300197695649)) (lf 8121147495) (lf 981890277923356683))) (node (node (node (lf 2483101701) (lf 85769960259608) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1053942375477149750) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750363153) (lf 891813891624452122) (lf 53331750363153) (lf 53331750363153)) (lf 3309873)) (node (node (lf 1695879) (lf 8412490002516081475612) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 131949851967560) (lf 12953460909) (lf 12953460909)) (node (lf 195719848542244) (lf 8781559997477323096102) (lf 195719848542244) (lf 195719848542244)) (lf 3359091)) (node (node (lf 10537361555) (lf 1035913684658733084) (lf 10537361555) (lf 10537361555)) (node (lf 12819259563) (lf 8191029983444245594120) (lf 12819259563) (lf 12819259563)) (lf 132507192090855) (lf 94564442800139)) (node (node (lf 12013838499) (lf 864790089333997620) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1044949471886704648) (lf 15235342531) (lf 15235342531)) (lf 1720444884563640414) (lf 131950455947336))) (node (node (node (lf 1122439) (lf 1053941275965161496) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 1053947873035092032) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1794139) (lf 855785095008075808) (lf 1794139) (lf 1794139)) (lf 3178821)) (node (node (lf 9731940489) (lf 810733703289798684) (lf 9731940489) (lf 9731940489)) (node (lf 1482931) (lf 1053962167626055770) (lf 1482931) (lf 1482931)) (node (lf 9076870068535266394310) (lf 1071984266475061296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408255)) (node (node (lf 12684894365) (lf 8486322023603420708908) (lf 12684894365) (lf 12684894365)) (node (lf 12685058221) (lf 7674566185375712411656) (lf 12685058221) (lf 12685058221)) (lf 202317723713584) (lf 98965106982964)) (node (node (lf 12148056227) (lf 981883681256456244) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 855785093665898508) (lf 44535120453701) (lf 44535120453701)) (lf 3383707) (lf 1080983766665396314))) (node (node (node (lf 1155211) (lf 105561169854488) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8486529200181396406336) (lf 4228259887) (lf 4228259887)) (node (lf 1826911) (lf 747687702660694052) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 1466515) (lf 8633941003393546321948) (lf 1466515) (lf 1466515)) (node (lf 12416622757) (lf 128651317035104) (lf 12416622757) (lf 12416622757)) (node (lf 1630361895557480490) (lf 1071971072872398928) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060286488)) (node (node (lf 12819112095) (lf 94566456295468) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 8191102041038283653128) (lf 1581121) (lf 1581121)) (lf 9445818464107210014896) (lf 98965375664180)) (node (node (lf 11745419427) (lf 1026919679140855860) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478159274122) (lf 738672806824542230) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3293455) (lf 8053850123))))) (node (node (node (node (node (lf 90117) (lf 1053967664244621323) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 8855491096656953032756) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756332376204) (lf 828759098526138390) (lf 129756332376204) (lf 129756332376204)) (lf 3293463)) (node (node (lf 80999653353768227677749252) (lf 128649974579224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1053947873974894656) (lf 4228243495) (lf 4228243495)) (node (lf 12913153249393756454942) (lf 828759099465662500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277151)) (node (node (lf 1482899) (lf 85768350007324) (lf 1482899) (lf 1482899)) (node (lf 34638307581975) (lf 1035953267077333092) (lf 34638307581975) (lf 34638307581975)) (node (lf 1071986469458493610) (lf 127556100063294) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 126452897726488)) (node (node (lf 12819095703) (lf 8855419034664868462636) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 828759097586614280) (lf 106115691421881) (lf 106115691421881)) (lf 974947) (lf 100064618610742))) (node (node (node (lf 1138823) (lf 128652189565034) (lf 1138823) (lf 1138823)) (node (lf 15637881009) (lf 1053942375476953142) (lf 15637881009) (lf 15637881009)) (node (lf 16040730831) (lf 6272613645666841002010) (lf 16040730831) (lf 16040730831)) (lf 3326247)) (node (node (lf 81605370723245044590002182) (lf 1080992560946429976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 1080989262411497544) (lf 62125695672337) (lf 62125695672337)) (node (lf 15369789635) (lf 936849888703545382) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 18143619768329) (lf 1053928081825988636) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 6493884492663606050824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129856929871) (lf 1071984268219891786) (lf 62129856929871) (lf 62129856929871)) (lf 85770967646236)) (node (node (lf 88521290514576) (lf 1080958477025542188) (lf 88521290514576) (lf 88521290514576)) (node (lf 9445602264933595480224) (lf 1044939576281907208) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16577781943) (lf 1035933476472012864))) (node (node (node (lf 9463472261) (lf 981879282806915096) (lf 9463472261) (lf 9463472261)) (node (lf 11745452195) (lf 1026920779055136822) (lf 11745452195) (lf 11745452195)) (node (lf 16174948559) (lf 738678304382681120) (lf 16174948559) (lf 16174948559)) (lf 3506485)) (node (node (lf 1187857) (lf 774704906270769180) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 1080983764853325914) (lf 132503030833297) (lf 132503030833297)) (node (lf 129757741858980) (lf 855785096081817648) (lf 129757741858980) (lf 129757741858980)) (lf 3408249)) (node (node (lf 8043492070650799079562) (lf 1080949680932519964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104466222563482) (lf 693629113969360904) (lf 104466222563482) (lf 104466222563482)) (lf 131407411994831) (lf 94567060668460)) (node (node (lf 12013887651) (lf 8633941016587685855284) (lf 12013887651) (lf 12013887651)) (node (lf 1459205866317692932) (lf 6272586616372495335436) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3187075) (lf 119855827910746))) (node (node (node (lf 40133852274697) (lf 100062001020952) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460059277) (lf 8412697187890150195264) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521051) (lf 1071957877122252832) (lf 6107521051) (lf 6107521051)) (lf 3211591)) (node (node (lf 11879456905) (lf 8412535038512355262492) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1035953265466703968) (lf 12282388627) (lf 12282388627)) (node (lf 9076870067985174806694) (lf 114361557975108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85770966892555)) (node (node (lf 2214846487) (lf 864785692898099244) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 6493992579054663139336) (lf 69823350956079) (lf 69823350956079)) (lf 141303419363537) (lf 1035926877187244043)) (node (node (lf 15369347237) (lf 981883682867068980) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1071957875780075532) (lf 1663051) (lf 1663051)) (lf 3293449) (lf 125351037239303)))) (node (node (node (node (lf 155659) (lf 125353654681700) (lf 155659) (lf 155659)) (node (lf 15637733541) (lf 1080962875072053300) (lf 15637733541) (lf 15637733541)) (node (lf 5436465223) (lf 909828289865531414) (lf 5436465223) (lf 5436465223)) (lf 3195163)) (node (node (lf 9731940485) (lf 119854821228568) (lf 9731940485) (lf 9731940485)) (node (lf 12819243183) (lf 1035947767908483144) (lf 12819243183) (lf 12819243183)) (node (lf 6510338129) (lf 1071957877390688292) (lf 6510338129) (lf 6510338129)) (lf 3514795)) (node (node (lf 1482885) (lf 1080949679992668188) (lf 1482885) (lf 1482885)) (node (lf 11437512780695877238806) (lf 1080989263351119972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15906726117) (lf 936857579513495620) (lf 15906726117) (lf 15906726117)) (lf 774704900767711239)) (node (node (lf 53328528777241) (lf 1035922479141093420) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744817) (lf 1044931879700398088) (lf 141300197744817) (lf 141300197744817)) (lf 1666396739890462770) (lf 1035927978913873974))) (node (node (node (lf 1335435) (lf 810733698323546136) (lf 1335435) (lf 1335435)) (node (lf 1044936280432230564) (lf 981884780768084022) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14966972615) (lf 6272640667264605274138) (lf 14966972615) (lf 14966972615)) (lf 3375405)) (node (node (lf 1433745) (lf 8456699928) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333678096) (lf 1080990361923141704) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15504007331) (lf 891803990382641190) (lf 15504007331) (lf 15504007331)) (lf 3342703)) (node (node (lf 153933775577096) (lf 8634103132980131954716) (lf 153933775577096) (lf 153933775577096)) (node (lf 12953526455) (lf 5903633718300100444168) (lf 12953526455) (lf 12953526455)) (lf 69826572574767) (lf 819749693805658123)) (node (node (lf 2617548835) (lf 819754094670823476) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1071931485487398920) (lf 4765294659) (lf 4765294659)) (lf 25233924214) (lf 9060483144))) (node (node (node (lf 11074117765) (lf 94566053412888) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1053942376416755766) (lf 1417261) (lf 1417261)) (node (lf 1827015) (lf 828753601639006240) (lf 1827015) (lf 1827015)) (lf 3309887)) (node (node (lf 5435957261) (lf 8043591149838238384156) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 8634103167064992415834) (lf 132504104607889) (lf 132504104607889)) (node (lf 61029808136231) (lf 1071957878195994672) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 2214830093) (lf 810742497369554988) (lf 2214830093) (lf 2214830093)) (node (lf 1581245) (lf 1044919785072312328) (lf 1581245) (lf 1581245)) (lf 8855513644349823500462) (lf 864790088797028363)) (node (node (lf 55528894275619) (lf 98962489540660) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027628456416746422278) (lf 720652910756888588) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3318163) (lf 1026940568519524363))) (node (node (node (lf 9740205143287027277830) (lf 100063611633688) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707709976289488486564) (lf 981890280339488832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14899962058) (lf 127554086797344) (lf 14899962058) (lf 14899962058)) (lf 3457353)) (node (node (lf 14027202705) (lf 819740902141902876) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 125352782102624) (lf 169328347856932) (lf 169328347856932)) (node (lf 16175145189) (lf 936857586492899398) (lf 16175145189) (lf 16175145189)) (lf 128651921014795)) (node (node (lf 4228112411) (lf 981879282807144492) (lf 4228112411) (lf 4228112411)) (node (lf 11732696719070564040734) (lf 8781388844198808289288) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 132507057856689) (lf 1053941278180196404)) (node (node (lf 125906229502117) (lf 1053941275965521972) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537163) (lf 6272586621870053474326) (lf 14698537163) (lf 14698537163)) (lf 3244301) (lf 126452897726560)))) (node (node (node (node (lf 548883) (lf 1053968763756265483) (lf 548883) (lf 548883)) (node (lf 15637733513) (lf 8412580088802280210486) (lf 15637733513) (lf 15637733513)) (node (lf 6375989323) (lf 891795194289618966) (lf 6375989323) (lf 6375989323)) (lf 3244321)) (node (node (lf 95118293049477) (lf 131948912312344) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 125351037239368) (lf 16040452267) (lf 16040452267)) (node (lf 1585320401457250336) (lf 1044943976207532068) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457381)) (node (node (lf 30238650343447) (lf 8412697168098940895260) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 1080990362460094566) (lf 105015642841239) (lf 105015642841239)) (node (lf 1974509) (lf 130857453862980) (lf 1974509) (lf 1974509)) (lf 819740903416971292)) (node (node (lf 53328528744465) (lf 94566456492076) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115557105825) (lf 909828288926007304) (lf 106115557105825) (lf 106115557105825)) (lf 16510632114) (lf 105557948628999))) (node (node (node (lf 1597603) (lf 1035913683047514136) (lf 1597603) (lf 1597603)) (node (lf 1044936280432214152) (lf 981884782378696758) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 53331750412361) (lf 7453250302382673575962) (lf 53331750412361) (lf 53331750412361)) (lf 3522861)) (node (node (lf 1695883) (lf 774704902646890524) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 128650914381896) (lf 12953460911) (lf 12953460911)) (node (lf 1876069) (lf 7674737338654227218470) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 10404368998033136959498) (lf 8634112140179386712092) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685041835) (lf 675614715459846152) (lf 12685041835) (lf 12685041835)) (lf 69826438291503) (lf 981879282806915083)) (node (node (lf 6644097059) (lf 8855256909476329340980) (lf 6644097059) (lf 6644097059)) (node (lf 5570617411) (lf 7674755336560062316552) (lf 5570617411) (lf 5570617411)) (lf 1941693) (lf 126452897726536))) (node (node (node (lf 188423) (lf 98962489376792) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 105559559307328) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630359) (lf 7010528447911373914144) (lf 1630359) (lf 1630359)) (lf 3473729)) (node (node (lf 3288604689) (lf 8633886960198017777692) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 1035947769116541018) (lf 3557187619) (lf 3557187619)) (node (lf 128108608643271) (lf 1071953475719954480) (lf 128108608643271) (lf 128108608643271)) (lf 3416479)) (node (node (lf 10537361549) (lf 819749695013699628) (lf 10537361549) (lf 10537361549)) (node (lf 12953559221) (lf 720650711733633032) (lf 12953559221) (lf 12953559221)) (lf 1974385) (lf 981883680853491723)) (node (node (lf 10773348923200854310916) (lf 1080962874132201524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 7453232280287582666764) (lf 15503777987) (lf 15503777987)) (lf 3482023) (lf 1053962166686400523))) (node (node (node (lf 221195) (lf 1035933474257109016) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1080969471202164800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 794715) (lf 8781541979780278698016) (lf 794715) (lf 794715)) (lf 3342667)) (node (node (lf 5570224147) (lf 864776896805077020) (lf 5570224147) (lf 5570224147)) (node (lf 20669964324) (lf 126452293746784) (lf 20669964324) (lf 20669964324)) (node (lf 1630363545429098570) (lf 127556906319946) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98965375057944)) (node (node (lf 6375858207) (lf 1053936877918814252) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 7305658325498614562824) (lf 12819292335) (lf 12819292335)) (lf 132506789224625) (lf 98965107179572)) (node (node (lf 10846928735012479320070) (lf 8486529193584326639668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772377291) (lf 7305631311597431685142) (lf 15772377291) (lf 15772377291)) (lf 3211535) (lf 131950455947360)))) (node (node (node (node (lf 1138821) (lf 126452293746699) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 864791192469504054) (lf 12416491657) (lf 12416491657)) (node (lf 7449862223) (lf 7674737329858134196246) (lf 7449862223) (lf 7449862223)) (lf 3162407)) (node (node (lf 6346382602072256233604) (lf 125352379449368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 8053850184) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181492323) (lf 855785095410728998) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 10256632915856606773254) (lf 981870488727535644) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 128651317149802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1941677) (lf 1044957172628963398) (lf 1941677) (lf 1941677)) (lf 1026906486007955484)) (node (node (lf 87046201075363972919820304) (lf 8855473077860397006892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197630113) (lf 855758700554993672) (lf 141300197630113) (lf 141300197630113)) (lf 8121147447) (lf 981890281211904064))) (node (node (node (lf 4630585349) (lf 85770362912792) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 1080963973644025910) (lf 11745468587) (lf 11745468587)) (node (lf 62127843385361) (lf 891797393312874522) (lf 62127843385361) (lf 62127843385361)) (lf 3375413)) (node (node (lf 1433759) (lf 8486276978811053899804) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 8456699976) (lf 11879686289) (lf 11879686289)) (node (lf 1603336999258325028) (lf 1071984265803972646) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859)) (node (node (lf 120407060603027) (lf 8855491083462813499420) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259547) (lf 1044917586049024008) (lf 12819259547) (lf 12819259547)) (lf 132507192090831) (lf 94567328907308)) (node (node (lf 15235063971) (lf 8043645206227906461748) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8781587002582412951560) (lf 15235375299) (lf 15235375299)) (lf 1720444884563640382) (lf 131948912115723))) (node (node (node (lf 1237127) (lf 1080962874132037656) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 1080969471201968192) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376087635) (lf 101165807730720) (lf 6376087635) (lf 6376087635)) (lf 3195205)) (node (node (lf 10805715085) (lf 7084369465202851627036) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1053962168028708954) (lf 12148170915) (lf 12148170915)) (node (lf 9076870068535266394278) (lf 909831590682116158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 12684861581) (lf 8855256905078282829868) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 1044923083607244808) (lf 12685058205) (lf 12685058205)) (lf 202317723467824) (lf 98962489376779)) (node (node (lf 15369281699) (lf 8412697181293080428596) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 101164465553420) (lf 40136939708425) (lf 40136939708425)) (lf 3178761) (lf 119855828107354))) (node (node (node (lf 1269899) (lf 105561572507672) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8855464081656258527296) (lf 7449485359) (lf 7449485359)) (node (lf 69825498701915) (lf 7305658340891777351716) (lf 69825498701915) (lf 69825498701915)) (lf 3260753)) (node (node (lf 10403111059) (lf 8855301932278463594524) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 131949449314400) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 131407411765419) (lf 127558248497246) (lf 131407411765419) (lf 131407411765419)) (lf 4832034827)) (node (node (lf 14966595743) (lf 981879283209945132) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 1044926382142177288) (lf 35738356162593) (lf 35738356162593)) (lf 8892402629997261095088) (lf 864791188308672519)) (node (node (lf 12282290339) (lf 1026919679543509044) (lf 12282290339) (lf 12282290339)) (node (lf 14027415693) (lf 7305649325995941199894) (lf 14027415693) (lf 14027415693)) (lf 3326223) (lf 9329115232))))) (node (node (node (node (node (lf 155653) (lf 1080989263955099748) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 1053941276905127988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15839346828) (lf 855785094336987158) (lf 15839346828) (lf 15839346828)) (lf 3408153)) (node (node (lf 9887580933094851559428) (lf 8053653528) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 105561572966464) (lf 7449468967) (lf 7449468967)) (node (lf 14967070927) (lf 792723698934480932) (lf 14967070927) (lf 14967070927)) (lf 3318163)) (node (node (lf 12147990661) (lf 1026906483658915868) (lf 12147990661) (lf 12147990661)) (node (lf 65424633159703) (lf 1053967665184194660) (lf 65424633159703) (lf 65424633159703)) (node (lf 1062978719843958954) (lf 7674737351848366751806) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 131950455947288)) (node (node (lf 14966841503) (lf 981879284820557868) (lf 14966841503) (lf 14966841503)) (node (lf 106115691421873) (lf 792708305771692040) (lf 106115691421873) (lf 106115691421873)) (lf 974899) (lf 100062001020939))) (node (node (node (lf 1204359) (lf 128651317035019) (lf 1204359) (lf 1204359)) (node (lf 15637815433) (lf 1080963973643829302) (lf 15637815433) (lf 15637815433)) (node (lf 13893198023) (lf 720660607338283034) (lf 13893198023) (lf 13893198023)) (lf 3195179)) (node (node (lf 1187979) (lf 128650914381848) (lf 1187979) (lf 1187979)) (node (lf 62126769446929) (lf 125352379449416) (lf 62126769446929) (lf 62126769446929)) (node (lf 15369789603) (lf 999900283486847014) (lf 15369789603) (lf 15369789603)) (lf 3539307)) (node (node (lf 153933775577110) (lf 1080949679992864796) (lf 153933775577110) (lf 153933775577110)) (node (lf 9076653868811560468630) (lf 828739306377019400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69826572574823) (lf 1071984268622544976) (lf 69826572574823) (lf 69826572574823)) (lf 85769960259595)) (node (node (lf 105563922088092) (lf 7084369478396991160372) (lf 105563922088092) (lf 105563922088092)) (node (lf 9445602264933327044768) (lf 936823494653018120) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023607) (lf 1053947873035026443))) (node (node (node (lf 1122437) (lf 94564442800152) (lf 1122437) (lf 1122437)) (node (lf 15772016811) (lf 8855473083357955145782) (lf 15772016811) (lf 15772016811)) (node (lf 16174948497) (lf 7305649331493499338784) (lf 16174948497) (lf 16174948497)) (lf 3522869)) (node (node (lf 1140957193) (lf 6715425576528734748700) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 119854821277786) (lf 12953460881) (lf 12953460881)) (node (lf 129757943210148) (lf 101166881472560) (lf 129757943210148) (lf 129757943210148)) (lf 3424633)) (node (node (lf 1286173) (lf 85770363666460) (lf 1286173) (lf 1286173)) (node (lf 104466222497946) (lf 7305604282303086018568) (lf 104466222497946) (lf 104466222497946)) (lf 131407411994799) (lf 94566053412875)) (node (node (lf 15235113123) (lf 8855301945472603127860) (lf 15235113123) (lf 15235113123)) (node (lf 11953940559313576148996) (lf 828747003226963980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3195139) (lf 119856096346202))) (node (node (node (lf 9739988966106397196292) (lf 1026920777309929496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 8486484164185122619456) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909905995) (lf 1044939577892519968) (lf 52232909905995) (lf 52232909905995)) (lf 3227975)) (node (node (lf 14026940553) (lf 8486322014807327686684) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 1053967664244621408) (lf 1466531) (lf 1466531)) (node (lf 132506789404901) (lf 15570763844) (lf 132506789404901) (lf 132506789404901)) (lf 9060483083)) (node (node (lf 4228128799) (lf 8486367059599694495788) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 738665110243147784) (lf 69823350956063) (lf 69823350956063)) (lf 141303419363505) (lf 1053941275965161479)) (node (node (lf 12148056197) (lf 981883683269722164) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 936825693676273676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3326217) (lf 125353386082400)))) (node (node (node (node (lf 286731) (lf 125352782102535) (lf 286731) (lf 286731)) (node (lf 15637815463) (lf 98964503199796) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 936849887629803542) (lf 6376005711) (lf 6376005711)) (lf 3244315)) (node (node (lf 95118293082253) (lf 125351037239320) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1053962166686400584) (lf 16040468655) (lf 16040468655)) (node (lf 6510338081) (lf 936838887815807012) (lf 6510338081) (lf 6510338081)) (lf 3375461)) (node (node (lf 98966516678788) (lf 85769960620060) (lf 98966516678788) (lf 98966516678788)) (node (lf 105015777091751) (lf 125352782266468) (lf 105015777091751) (lf 105015777091751)) (node (lf 1941739) (lf 127556636950596) (lf 1941739) (lf 1941739)) (lf 774704900767711243)) (node (node (lf 35736342732817) (lf 1053936877919010860) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197744801) (lf 8781442887394336833544) (lf 141300197744801) (lf 141300197744801)) (lf 2023651) (lf 1053942375476805643))) (node (node (node (lf 1597579) (lf 819740897712504856) (lf 1597579) (lf 1597579)) (node (lf 1044931881714614408) (lf 8412697182392592056374) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040714439) (lf 828753601236353050) (lf 16040714439) (lf 16040714439)) (lf 3391789)) (node (node (lf 1695889) (lf 6641602571436743295004) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 126451891093576) (lf 11879702701) (lf 11879702701)) (node (lf 15772442819) (lf 936839987327434790) (lf 15772442819) (lf 15772442819)) (lf 3375473)) (node (node (lf 1269787) (lf 8855464061865049227292) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 6051207670890045292552) (lf 12953526453) (lf 12953526453)) (lf 69826438324327) (lf 864785690750451723)) (node (node (lf 2885984291) (lf 8412535051706494795828) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 7674737322161552801800) (lf 5033730115) (lf 5033730115)) (lf 3080313) (lf 125353386082376))) (node (node (node (lf 1351813) (lf 819754091852234776) (lf 1351813) (lf 1351813)) (node (lf 26941055131685) (lf 1053942376819408950) (lf 26941055131685) (lf 26941055131685)) (node (lf 2023647) (lf 747685503637438496) (lf 2023647) (lf 2023647)) (lf 3350935)) (node (node (lf 2214731785) (lf 810733701276532764) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 8855464095949909688410) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65427854647335) (lf 891809487940780080) (lf 65427854647335) (lf 65427854647335)) (lf 3539321)) (node (node (lf 1279039888305635340) (lf 8486313016404165951532) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1548469) (lf 6125039683181291503624) (lf 1548469) (lf 1548469)) (lf 1080995317913600174) (lf 98965106786356)) (node (node (lf 55528894341157) (lf 1026919677798449204) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3350935) (lf 1026940571136852058))) (node (node (node (lf 79174032212100) (lf 105557948629016) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 1026926274868412480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14899962010) (lf 1071944679626932256) (lf 14899962010) (lf 14899962010)) (lf 3162443)) (node (node (lf 7674638256168252833928) (lf 819740902544556060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856932) (lf 1053968763756265568) (lf 169328347856932) (lf 169328347856932)) (node (lf 131957033582820) (lf 999907981276201030) (lf 131957033582820) (lf 131957033582820)) (lf 9060679691)) (node (node (lf 6375596059) (lf 94564443029548) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 6494001586253917896712) (lf 12953575607) (lf 12953575607)) (lf 132507057660081) (lf 1080962874132037639)) (node (node (lf 125905692565637) (lf 1080962874132398132) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772278987) (lf 7453178242589612261398) (lf 15772278987) (lf 15772278987)) (lf 3293453) (lf 126450683084811)))) (node (node (node (node (lf 548899) (lf 126452897874022) (lf 548899) (lf 548899)) (node (lf 12416589989) (lf 8633941017687197483062) (lf 12416589989) (lf 12416589989)) (node (lf 7449731147) (lf 936831191234412566) (lf 7449731147) (lf 7449731147)) (lf 3277089)) (node (node (lf 10537246853) (lf 8053850136) (lf 10537246853) (lf 10537246853)) (node (lf 12819226791) (lf 126450683084872) (lf 12819226791) (lf 12819226791)) (node (lf 1859683) (lf 1071984265669754916) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 84022336846697872777953286) (lf 8486484144393913319452) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 126452293894246) (lf 100617327796375) (lf 100617327796375)) (node (lf 16175177901) (lf 7674755370644922777670) (lf 16175177901) (lf 16175177901)) (lf 864776894657298443)) (node (node (lf 53330676293657) (lf 8634103141776224976940) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 936849886690279432) (lf 106115288670369) (lf 106115288670369)) (lf 2023543) (lf 105562176553024))) (node (node (node (lf 7158066364012550996100) (lf 1053928081825431576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 981884782781349942) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 7453277323980437848090) (lf 62127843434569) (lf 62127843434569)) (lf 3178801)) (node (node (lf 1302663) (lf 8043555121041219354652) (lf 1302663) (lf 1302663)) (node (lf 16174686383) (lf 128651317035080) (lf 16174686383) (lf 16174686383)) (node (lf 55531981545509) (lf 1044943976341749798) (lf 55531981545509) (lf 55531981545509)) (lf 3482023)) (node (node (lf 10671595675) (lf 8855473069064303984668) (lf 10671595675) (lf 10671595675)) (node (lf 12685041819) (lf 7305586267904576503816) (lf 12685041819) (lf 12685041819)) (lf 110620845065368920025317422) (lf 94564442800135)) (node (node (lf 11208532131) (lf 819754096281436212) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 8781559980984648679432) (lf 6644359235) (lf 6644359235)) (lf 17181802684) (lf 128651921014856))) (node (node (node (lf 319495) (lf 1026919677798285336) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 1026926274868215872) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16577716423) (lf 792721499911225376) (lf 16577716423) (lf 16577716423)) (lf 3522881)) (node (node (lf 5436088337) (lf 8855247889082935050268) (lf 5436088337) (lf 5436088337)) (node (lf 3557187603) (lf 1035947769519194202) (lf 3557187603) (lf 3557187603)) (node (lf 131407277777095) (lf 7674737344151785357360) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 12684861595) (lf 8043600165833586163756) (lf 12684861595) (lf 12684861595)) (node (lf 12953559213) (lf 7305631303900850290696) (lf 12953559213) (lf 12953559213)) (lf 62129856716849) (lf 981883684142137396)) (node (node (lf 10773348927599370608644) (lf 98964100153396) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15503843527) (lf 828755799320117260) (lf 15503843527) (lf 15503843527)) (lf 3514795) (lf 1080983766396960858))) (node (node (node (lf 352267) (lf 1053947873035026456) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 105561170116672) (lf 3288719403) (lf 3288719403)) (node (lf 745501) (lf 1071984265401319456) (lf 745501) (lf 745501)) (lf 3178833)) (node (node (lf 1237139) (lf 8412580074508629049372) (lf 1237139) (lf 1237139)) (node (lf 12148170917) (lf 1080992560946430048) (lf 12148170917) (lf 12148170917)) (node (lf 1630363545429098538) (lf 1071967774337515594) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 105562176487448)) (node (node (lf 10805829787) (lf 1080958476085690412) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 7453232278088559411208) (lf 12819292319) (lf 12819292319)) (lf 141303419117745) (lf 98965107228724)) (node (node (lf 10847144907794593103878) (lf 8634103146174271488052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 8191075027137100775446) (lf 129207314800843) (lf 129207314800843)) (lf 3244303) (lf 131948912312331)))) (node (node (node (node (lf 1204357) (lf 1080992562489983082) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 100062001168438) (lf 15637880997) (lf 15637880997)) (node (lf 14027448523) (lf 1044943975268007958) (lf 14027448523) (lf 14027448523)) (lf 3211559)) (node (node (lf 647185) (lf 1053968763756265496) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8456503368) (lf 1450033) (lf 1450033)) (node (lf 7181459491) (lf 101166210383910) (lf 7181459491) (lf 7181459491)) (lf 3359083)) (node (node (lf 12282159251) (lf 981870489130188828) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 131949852033136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1957999) (lf 1071984267951456326) (lf 1957999) (lf 1957999)) (lf 1026906483658555403)) (node (node (lf 87046201075363972919787536) (lf 1035922480751755308) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7121298999747529801888) (lf 7305766411889671651336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523800679) (lf 105562176749632))) (node (node (node (lf 2483134469) (lf 810742494416699416) (lf 2483134469) (lf 2483134469)) (node (lf 11611234467) (lf 100063611977782) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502259728) (lf 8781559990880253329434) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3391797)) (node (node (lf 1695903) (lf 8633850931400998748188) (lf 1695903) (lf 1695903)) (node (lf 16174686381) (lf 1026940568519573594) (lf 16174686381) (lf 16174686381)) (node (lf 128108474425509) (lf 828759099868315690) (lf 128108474425509) (lf 128108474425509)) (lf 3424627)) (node (node (lf 14698127515) (lf 1053928082765594652) (lf 14698127515) (lf 14698127515)) (node (lf 12819194011) (lf 8781325793804024987656) (lf 12819194011) (lf 12819194011)) (lf 132507192090799) (lf 1026915279751708683)) (node (node (lf 11476983971) (lf 864790090944610356) (lf 11476983971) (lf 11476983971)) (node (lf 124258371551427) (lf 1044957168468213768) (lf 124258371551427) (lf 124258371551427)) (lf 1720444884563509310) (lf 9060679752))) (node (node (node (lf 1368199) (lf 98964099989528) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 105561169920064) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376087627) (lf 891813892027105312) (lf 6376087627) (lf 6376087627)) (lf 3227973)) (node (node (lf 11879456909) (lf 819740898920677404) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 1080983765390327898) (lf 12148170899) (lf 12148170899)) (node (lf 8781695141208057757862) (lf 127556101013566) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473791)) (node (node (lf 846764701413228684) (lf 819749698637578284) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12684992669) (lf 8781370829800298774536) (lf 12684992669) (lf 12684992669)) (lf 141303419363561) (lf 98965375418420)) (node (node (lf 125905692565667) (lf 8486484157588052852788) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 891813890684928012) (lf 44535120453641) (lf 44535120453641)) (lf 3211529) (lf 119854821228555))) (node (node (node (lf 1400971) (lf 119852807815192) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1026926276613275712) (lf 3154468903) (lf 3154468903)) (node (lf 69825498701855) (lf 8781397866791225835556) (lf 69825498701855) (lf 69825498701855)) (lf 3293521)) (node (node (lf 12013723795) (lf 864776898415689756) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 131949851967584) (lf 1499191) (lf 1499191)) (node (lf 129207851638955) (lf 130857454469230) (lf 129207851638955) (lf 129207851638955)) (lf 119855827861528)) (node (node (lf 10671579287) (lf 8412697176895033917484) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 8781397851398063046664) (lf 175926223028272) (lf 175926223028272)) (lf 9445818464107209818288) (lf 864791188308672523)) (node (node (lf 15503515811) (lf 8634112153373526245428) (lf 15503515811) (lf 15503515811)) (node (lf 15906463885) (lf 828753600967917590) (lf 15906463885) (lf 15906463885)) (lf 3162391) (lf 9060728928))))) (node (node (node (node (node (lf 286725) (lf 1080989262411497483) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 1053941277307781172) (lf 12416508069) (lf 12416508069)) (node (lf 15839395980) (lf 101165136642070) (lf 15839395980) (lf 15839395980)) (lf 3424537)) (node (node (lf 9887652990688889487364) (lf 8456306712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 119853210615880) (lf 7449600047) (lf 7449600047)) (node (lf 14967070879) (lf 7305703376888051138596) (lf 14967070879) (lf 14967070879)) (lf 3440993)) (node (node (lf 1286277) (lf 1035913683047874588) (lf 1286277) (lf 1286277)) (node (lf 11437512784544503578662) (lf 1053967665586847844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1071985919098699946) (lf 1044943977952362558) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060679704)) (node (node (lf 1318945) (lf 981879285223211052) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 7305703361494888349704) (lf 106115691389089) (lf 106115691389089)) (lf 811059) (lf 1026920777309929483))) (node (node (node (lf 1335431) (lf 131950456012912) (lf 1335431) (lf 1335431)) (node (lf 15637880969) (lf 100063611781174) (lf 15637880969) (lf 15637880969)) (node (lf 14966972619) (lf 7305631313796454940698) (lf 14966972619) (lf 14966972619)) (lf 3244331)) (node (node (lf 1187975) (lf 128651317035032) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 125352782102600) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772475619) (lf 127555698212902) (lf 15772475619) (lf 15772475619)) (lf 3285391)) (node (node (lf 153933305790472) (lf 85769960816668) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115288719541) (lf 7674476113383164837896) (lf 106115288719541) (lf 106115288719541)) (node (lf 62129856897103) (lf 1071984269562069086) (lf 62129856897103) (lf 62129856897103)) (lf 85770362912779)) (node (node (lf 105563922088080) (lf 819754093060210740) (lf 105563922088080) (lf 105563922088080)) (node (lf 9445602263833815416992) (lf 999873890375729160) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 25233924214) (lf 1080969471201902603))) (node (node (node (lf 11074084997) (lf 1035922479140667416) (lf 11074084997) (lf 11074084997)) (node (lf 15771984035) (lf 1035927978309894198) (lf 15771984035) (lf 15771984035)) (node (lf 131955422773392) (lf 8191093047033168429088) (lf 131955422773392) (lf 131955422773392)) (lf 3359031)) (node (node (lf 2214731789) (lf 7084360458003596869660) (lf 2214731789) (lf 2214731789)) (node (lf 16174817457) (lf 119855223930970) (lf 16174817457) (lf 16174817457)) (node (lf 1892455) (lf 891813893100847152) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 18143888236557) (lf 810742495758942252) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366039781530) (lf 7453178234893030866952) (lf 103366039781530) (lf 103366039781530)) (lf 1080995317913796814) (lf 94567060717612)) (node (node (lf 8338730055520019054755) (lf 864790092957876276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56629748359235) (lf 7453178237092054122508) (lf 56629748359235) (lf 56629748359235)) (lf 3227907) (lf 1026940568519524359))) (node (node (node (lf 79791760533807327459983364) (lf 1053942375476805656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 8855419045659984740416) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909840411) (lf 891800691847757856) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 11879587985) (lf 8633895967397272535068) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 1080989262411497568) (lf 1466515) (lf 1466515)) (node (lf 15638257893) (lf 130854232637508) (lf 15638257893) (lf 15638257893)) (lf 125353386082315)) (node (node (lf 6375612447) (lf 8633941012189639344172) (lf 6375612447) (lf 6375612447)) (node (lf 69823216672815) (lf 7305649318299359805448) (lf 69823216672815) (lf 69823216672815)) (lf 132507191877809) (lf 1053941277911760948)) (node (node (lf 15369412773) (lf 1026919677798645812) (lf 15369412773) (lf 15369412773)) (node (lf 12175328513094792527882) (lf 7674737324360576057356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3178765) (lf 125351037239307)))) (node (node (node (node (lf 548875) (lf 125352782102539) (lf 548875) (lf 548875)) (node (lf 12416508041) (lf 8043645207327418089526) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 127555698081814) (lf 7449747535) (lf 7449747535)) (lf 3391773)) (node (node (lf 10537279629) (lf 126450683084824) (lf 10537279629) (lf 10537279629)) (node (lf 11745452199) (lf 1080983764853276744) (lf 11745452199) (lf 11745452199)) (node (lf 53332689952801) (lf 1071946878650187812) (lf 53332689952801) (lf 53332689952801)) (lf 3391845)) (node (node (lf 1237015) (lf 85770363273244) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 8855491124144743727206) (lf 105015777091735) (lf 105015777091735)) (node (lf 15906726061) (lf 127557308121156) (lf 15906726061) (lf 15906726061)) (lf 810733703893778460)) (node (node (lf 53330676293661) (lf 1080958476085887020) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 101164197117960) (lf 106115557171377) (lf 106115557171377)) (lf 2023603) (lf 1080963973643681803))) (node (node (node (lf 1335443) (lf 85766739034136) (lf 1335443) (lf 1335443)) (node (lf 1044936279761125512) (lf 8634058111277509328950) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16040845519) (lf 6494019610548032061466) (lf 16040845519) (lf 16040845519)) (lf 3440941)) (node (node (lf 1302667) (lf 6715389547731715719196) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 126452293746760) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772442787) (lf 127554489450534) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 10404098780955983101962) (lf 1026906485001322524) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105565532897460) (lf 6124994647185017716744) (lf 105565532897460) (lf 105565532897460)) (lf 69826438324303) (lf 94567060275244)) (node (node (lf 2886000675) (lf 8486322028001467220020) (lf 2886000675) (lf 2886000675)) (node (lf 5570601027) (lf 1044943974328483848) (lf 5570601027) (lf 5570601027)) (lf 2105581) (lf 125351037042699))) (node (node (node (lf 1105927) (lf 864790088797028376) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1080963974583681078) (lf 26941055131661) (lf 26941055131661)) (node (lf 1826967) (lf 1044926383752790048) (lf 1826967) (lf 1826967)) (lf 3408193)) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1026940569861783642) (lf 1466419) (lf 1466419)) (node (lf 13208400242012121219142) (lf 936845484885573680) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3187075)) (node (node (lf 10805813403) (lf 810742499382820908) (lf 10805813403) (lf 10805813403)) (node (lf 1548461) (lf 828750301493461000) (lf 1548461) (lf 1548461)) (lf 1080995317645164718) (lf 98965375221812)) (node (node (lf 55528894275589) (lf 1035926877187407924) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736546106405347334) (lf 828752500785184780) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3416479) (lf 1035947767908483083))) (node (node (node (lf 1138699) (lf 981890277923356696) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1035933474257371200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122060489179290) (lf 7674737335355692335136) (lf 122060489179290) (lf 122060489179290)) (lf 3195211)) (node (node (lf 1812127763) (lf 864776895194464284) (lf 1812127763) (lf 1812127763)) (node (lf 20669964338) (lf 1080990361923141728) (lf 20669964338) (lf 20669964338)) (node (lf 1925227) (lf 127556637884486) (lf 1925227) (lf 1925227)) (lf 85770966892568)) (node (node (lf 4228112407) (lf 1026915279751938092) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 828753600028393480) (lf 12953575599) (lf 12953575599)) (lf 141303419314385) (lf 1080962874132037643)) (node (node (lf 8412526040113556504708) (lf 98964100350004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698504387) (lf 828750302432985110) (lf 14698504387) (lf 14698504387)) (lf 3326221) (lf 128651921014880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126451891093515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 8855301946572114755638) (lf 11879620745) (lf 11879620745)) (node (lf 6375989319) (lf 127553415708694) (lf 6375989319) (lf 6375989319)) (lf 3195173)) (node (node (lf 11610988677) (lf 8456503320) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 128649974775880) (lf 16040452263) (lf 16040452263)) (node (lf 6913040483) (lf 828755801064947750) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 10256524826167014998022) (lf 8634058096983858167836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 1080992561483350122) (lf 105015642742935) (lf 105015642742935)) (node (lf 1941733) (lf 8191264204709729747014) (lf 1941733) (lf 1941733)) (lf 85770967253020)) (node (node (lf 87045020344130017658339344) (lf 1026915281496997932) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197695665) (lf 127555697967112) (lf 141300197695665) (lf 141300197695665)) (lf 8523817079) (lf 105557948629003))) (node (node (node (lf 872488965) (lf 1080949679992307736) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 1026920777310273590) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192777) (lf 101165405077530) (lf 62128917192777) (lf 62128917192777)) (lf 3211569)) (node (node (lf 1433735) (lf 774704904257503260) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 131949449314376) (lf 132504104607919) (lf 132504104607919)) (node (lf 195719848542276) (lf 8781541983078813581350) (lf 195719848542276) (lf 195719848542276)) (lf 3539313)) (node (node (lf 120407194837147) (lf 1035913684256079900) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684976283) (lf 7674521149379438624776) (lf 12684976283) (lf 12684976283)) (lf 110621361578709332567638062) (lf 94567060471852)) (node (node (lf 11476967587) (lf 819754096684089396) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 8191291192222633558024) (lf 13624729795) (lf 13624729795)) (lf 69826438225983) (lf 131948912115719))) (node (node (node (lf 581639) (lf 1035926877187244056) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 1035933474257174592) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 135254830006422) (lf 7305703374689027883040) (lf 135254830006422) (lf 135254830006422)) (lf 3547567)) (node (node (lf 5436219409) (lf 810733702887145500) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 8855491117547673960538) (lf 12282405043) (lf 12282405043)) (node (lf 135805324288199) (lf 1044943977012838448) (lf 135805324288199) (lf 135805324288199)) (lf 3383707)) (node (node (lf 10805813389) (lf 819749696624312364) (lf 10805813389) (lf 10805813389)) (node (lf 12953559197) (lf 7453205256490795139080) (lf 12953559197) (lf 12953559197)) (lf 202317723713616) (lf 98962489376775)) (node (node (lf 11611185315) (lf 98964502806580) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 828759097855049740) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3547567) (lf 1080983764853276683))) (node (node (node (lf 614411) (lf 1080969471201902616) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 105561572769856) (lf 3288719399) (lf 3288719399)) (node (lf 794653) (lf 828753601907441700) (lf 794653) (lf 794653)) (lf 3211601)) (node (node (lf 1269907) (lf 8486367050803601473564) (lf 1269907) (lf 1269907)) (node (lf 12685090997) (lf 128650914381920) (lf 12685090997) (lf 12685090997)) (node (lf 1630363545428901930) (lf 127557308973136) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 4832034823)) (node (node (lf 10805829783) (lf 94566053642284) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 7674593206973476683784) (lf 864796144030826654) (lf 864796144030826654)) (lf 9445818464107210014928) (lf 98964502642699)) (node (node (lf 10847144912193109417990) (lf 8855464075059188760628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 1044923084546768918) (lf 129207314768067) (lf 129207314768067)) (lf 3260687) (lf 9060679776)))) (node (node (node (node (lf 1335429) (lf 1080992560946429963) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 1026920777310076982) (lf 15637717129) (lf 15637717129)) (node (lf 14027448519) (lf 8781541974282720559126) (lf 14027448519) (lf 14027448519)) (lf 3227943)) (node (node (lf 253963) (lf 126451891093528) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 1035953265466703944) (lf 35737416622125) (lf 35737416622125)) (node (lf 15504023779) (lf 891813892429758502) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 12282224791) (lf 1026906483659112476) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925142) (lf 6051162634893771505672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129856929895) (lf 8191291228506517274698) (lf 62129856929895) (lf 62129856929895)) (lf 1035913683047514123)) (node (node (lf 106113677910173) (lf 8855491092258906521644) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545776) (lf 7674701293364533772296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8523800631) (lf 105559559241739))) (node (node (node (lf 4630618117) (lf 864785690750451736) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 100064014630966) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226540187664) (lf 8781650062872800903194) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3424565)) (node (node (lf 1695919) (lf 8855211860285916020764) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 1035947767908532314) (lf 106114751766673) (lf 106114751766673)) (node (lf 129757943210210) (lf 127555698245674) (lf 129757943210210) (lf 129757943210210)) (lf 3252619)) (node (node (lf 14698143899) (lf 1053928083168247836) (lf 14698143899) (lf 14698143899)) (node (lf 12013887643) (lf 6272586614173472079880) (lf 12013887643) (lf 12013887643)) (lf 132507192058063) (lf 1053936877918584843)) (node (node (lf 12013854883) (lf 8412580087702768582708) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715075) (lf 8781650052977196253192) (lf 55530236715075) (lf 55530236715075)) (lf 17248952513) (lf 8053653515))) (node (node (node (lf 1630343) (lf 98964502642712) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 105561572573248) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376087579) (lf 936849888300892192) (lf 6376087579) (lf 6376087579)) (lf 3342661)) (node (node (lf 14026940557) (lf 8043600157037493141532) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 1080983765792981082) (lf 1499315) (lf 1499315)) (node (lf 9076843046387410583718) (lf 1071961177267748926) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539327)) (node (node (lf 1302559) (lf 864785691287486508) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 6125057697579801018376) (lf 1564735) (lf 1564735)) (lf 132507192074449) (lf 1026919680147488820)) (node (node (lf 12148121765) (lf 8634058110177997701172) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 936849886958714892) (lf 44535120437257) (lf 44535120437257)) (lf 3227913) (lf 119856096542810))) (node (node (node (lf 1663115) (lf 6443040792) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 8634112159970596012096) (lf 4228243499) (lf 4228243499)) (node (lf 69825364451407) (lf 828755800930730020) (lf 69825364451407) (lf 69825364451407)) (lf 3342673)) (node (node (lf 12147990675) (lf 864776898818342940) (lf 12147990675) (lf 12147990675)) (node (lf 34638307680279) (lf 8456700000) (lf 34638307680279) (lf 34638307680279)) (node (lf 1071986469458690250) (lf 891817184522174526) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060483096)) (node (node (lf 12819095707) (lf 8486484153190006341676) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 6494019600652427411464) (lf 175926223028256) (lf 175926223028256)) (lf 9445818464106941382832) (lf 864791193341919286)) (node (node (lf 12282355879) (lf 8855473082258443518004) (lf 12282355879) (lf 12282355879)) (node (lf 15839396042) (lf 747680006079299606) (lf 15839396042) (lf 15839396042)) (lf 3211543) (lf 8456503307))))))
set_option maxRecDepth 524288 in
private def p24435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c35a43238b4a0c7218dc31b0b1e0c8a35ac0711b551aae0388db48d5301546c744d780be135a353c0d71b59002602b80088d47058c6d1416b850605aa34ec05f1bdd1a660b18dd68c43058c310427d80e2376a11cc27d047101a6028806880cb0144032406780a2019a0f9c05503e5021e0388086826301cc098413380e604ca1e6c0570799020e038808287cf01dc1f343cb80ae0f2a1e8c05707a10f3e02b83ce83ef01540fb411b80a6046a08bc053022d04660298118822b014c08a43e580ee0f92042c0710109022603880888c131b1c30446918d8e1a62303c6c70c0d1a2e36386908c5b1b4c316460f8da6183a2e3c6bf0b8d186635f86188cdb1b3c6cc46578d9e19b232ac6570ca9191632b86448c67195c31946898d161a2234dc6b50d451a5e35a869a8cd71ad433546938d6a1a4a2c5c6d70b151a1636b869c8d071b5c34b464d8c9a1aaa33fc64d0cfd197e326865e8d031a1435444498d4e112232dc6a70d05185635386148b8b1b442e246178da2196a2e4c6d10c2d162e35c858a88931a0422440178b92005a2e3c5c7002d17162e280169c0b0be4026810c851f01f41474d5b809a356a701c0e91a8d081602e8204849301f412443d780be0f5a090c05b024101b602c806c813701e404d414380f6050a694c05d1a51380628b85b49bff12b401a4dfd8b8216d26fdc2590c8218c635a86309bf30d6431bc51b04d5189631b86249bef146c1ff4df58abe111a6f9c17b0345192e1a78344874b1a14325439d874a16c41ce4c0b99420c0c60546738c9a19ca2fbc2930aa107d602a81f4814717dc0514df1807a36de0638db69bdf03ac20f80c09bdb03ac6f5c421018136d66da80869bd30ad40604dad87ba10fa2f8c0a31b5a17c26f3c6610bb517ce051866f0be5379603c807f0805378e331866f8da219ba6f0c07d05120302161c2c30181377e07381a28c03028c300811687f301fc1fc4ddd8cea10f20b5c16b00e6377221fc555087d004618180109bbb03bc1818dbe9bb700dc04345fb8bf6028a6ecc0a30be21b3c2ed80689baf014409181169b5b1b3c33a843e9b3317c40514d8f9b1e07d235dc6d30d76162a6c5c0511b1501ae066805100d5362e01c80648c43048c06682770021180e0288d8a8023014430186850c4207cc00880071b31180e02885e30c0636b26cdc0a31b3606726cec017014636742e246298d0a18a26eac28d0aa1197635f865c9ba706dc13746698c9a19a26dacdb50145367e2f980a2825f028c6cf812e9a8b028c21e8d450be137462ef85ea846f01d411b4db18cfe19342f7426580f203741328db09b9f1b1432845c38b8619fa362c6c70d8917e62fc80a29b9707246e54d7d9afa0bb26e6c47315f1372e1768dc98c8a195c3668d309b8f165c6a64dc5874e369606d8da48dab1b5c36a8d809b87108c0604db381b236ca6c4c0a9015e36226e0c05b03060c3c090461f8d7e187a2efc6bf0bbd36fe02980a30c02046a6dec07104a6021a6ddc2ed1a9b35f42d4463d808a35322e7c5cf039218f417645e98da217a231ac635055136e6699868c9b63012c04d423980ea01540d78db10472187436886249b6f05840a380a3010a36d62f886cf0bcd36ce03c80430135266e29089388c3726742e6c5211335172e33485c3814617342fd40098c3618842e185cb0bb6199c00445f58bea028a004c00900d1199635f86649b6306bc0fa4daf81d2069a6d6c065000a04526d5c083054e17a431bc6d10c6d36a603f841d0181369e05186018c021afc2fa46398b9618e2004c0090799369603c81571b1117f636785fc9b47014c01c80cd0246362e03280a31b16176a6cacd950c353686367861a8c171b4430546618d9e19826cfc60b1b3b1b442f94d9b9b1618426ccc11500ca365e2fe8d958d9e176a6a4c07f1a91364e2e586209b231b6434fc6d30d3d363e31080a30b9617e26c6c2a70c6b028c31a8d8b8d9e17c26c4c04901351ace36e85590ba7174c3594d3588620ffa324c1e71aad175e2cb8d348383175c32441bf837e07042c94d6786ae359a175c1c905d5361e2cb8d810bb3176436a4d85811e101a6c1c5990b4d36062cb85bc9aff16ac1778d7d8d8635ee369863c8ba31b142e8865106f917662ec86c10b5535e614e837c9aef165c2d54d75837200d26b9c59f0b7935c60ca837e8c8f1b5c3234d6f831e0dfa31fc63f06fe17443284d6d8daa1b5c31d46bd85a20bba304c6bd0b1517562ea86089ad70d0c1a282e504910b2e363863e856f0b2c15b80c09ad300bc01884b09acf0684047815c854b0a940c88380851f0a3c1244d658a2e0ffa6b1c50d07e60ffa6b0c5b90aae1b5436b86ac9abf167c1b083069abb0d0c1a3807d036e0a441244d5b85ea03e40864d5980fe10941db83f89aaf0cb46aac35305f5354e1a783469aa302a405684889a9f02b405e81a29a9b0164070806c89af0f5c269c4d309ae164a6a5c34d05b20bea0ddc0b3017200d20dcc1b90376164a6a4c42707f106a621780c0834b06a405481a49a8f10842234d458d9e19d26a1c421088e02a42444d4182f610842444d3f86ba16d269ec3570b6934ee2d484b91a731b0c347c6d30d1d34de28d85b49a6b16a42dd86c11a671b5c36a4d318b3616aa697c5ab1a5b16141764d2b8542156a694c1bd051e081212ac2a104a9) (q (ReplayFast.packedGroup 6 0x15c41ec8ba70c161e2c22c80b5014e017402d8059009e2de45978b7d16da11a413d8b7500ee0ec41f286730bf6058c0d38b4c8f171e2c2348b428f1702dc05a805f00b601645df8457099616942d0837716721e2a5a1c459016a029c02c81a709222d745ab83b11d2a378c1f2460b887210cc1ee83d91e2a16fc2ae8ba708b202d4053805d00b601645b88b3317562d0c14281a7016e02d402c804f00e603bc0b4816b1d26367c6df860b05fa04c41bb818b16a12e9e05c80b500b212245d34f1587b20f7402c8b8f004a006428985b51e270bdc788c35102193c3e1d883e49e1b05a47494f0b85ee0d5c19747438e861dcc0e688089e1335ec1764f078b7e144c7684561850a09dc5cc856117053c161ec8b8e9e073c045c843cd802a001c1e64d9d983a048c638481d8a26143440e4113822604446ce4f0187ba0f7c6704eff8bb619841e54efd8a3216d277dc6ff086e1c126c7c2d11b1d1b4e36982ec9df30d7c1924ef78b3a14946b04ef5816a029c0d3835703453bce05c80a70a26111a5d0c0b5014e069c0d1835701721a042234b3980b6016459c830317413bc677885b48dbf0df432a86de9de3006401385170a3607ba777cd7b05dd3bb63d586f9032a1e52632c30318c93bae1a685b49dd30b7c1924ee780be016c02c8c091722048c62e4ee587b62dea771c05f00ba127c26f4df58172029c6fa4ee184ee003276fc2770d51002600481f49dbb092416f8edb869e0d0a36bc43d0dae19e2021c04301b201b276cc40907ca0f0c32e86709daf10b41eb4e19815a02ac2a8464d84f603242fa46239c96026a08dc16901de046a2bfc05302e217e22bdc3bb0b2514d62bd85af0afd0a8e1f58e188473132c03b84f1035e1aa40fa82390c460a8c32685349dab01342614e339c6616b272fc34b1cbd3b4e361868f096d3b461a585b49d9f16942c94ecd893212da765c46b1b4e115a764cec90d2612e42c185871b753b2632086c91a5d3b1e0bc8e6c9d8b13cc6c885b89d870fcc2024ec18a3e126c2794ebf86ba146c04c826e9d7b0d841bf4db580fe01f46da4ebb853a156275ccce717320f6c6784e4f96de32741ed8c9e8d2b126425c8e4f0d293ade03c807d0a3207ac1384c03980632641818cc297ab094c5ea4eb580fe01ec2374eb39a6616ea758c5110b69141e28285070a12153a757c51d0b753ab634986409d570d5403c807d05823a926e4cdc905dd3aa624c84b89d4f174c2ab4ea58a2a09ba184c59b061216ac0e086cc9d47111c2014ea180fe01ec2384e9f80f201ec0ae4e9d838607142c94e9b8b620b9474cc593038a0d1a74bc07504ea17e274ac4150762132c1e84e9381de1802748c46d07f13a3e03b84130cd93a3614181730be93a2e2ce85ba9d13039c0bd80c09d0f03bc0b48dbe9d0b1b146974e83808e01b2740c525156d39fe24c8d3a9cfb34e42d4445588aa0ee273dc5591cf3174c3644e779c6634c273ac51709d939ce23383e49ce3145c25f4e6f843a2ee2736c07d05220302735c50d0a01180602986009cd312a4733c5a30b25189615f83550a36024413742a784ea0a9c31282369ca7145c2614da7884a394a08cc1631b4e0462732c4f51cc70d7c11a83409cc30b2c3284e5f86da0b7c1a04e5d88fe14bc2dc4e5b886e358272cc4970971205e29085ba8e3f1c7c40b4e5785220dda72ac5090b69394e1db83d68d171a2c3504e518a221602727c64505d939363618d769c970d442da4e49827a11c2723c2d9068d206e2cb84a107e611ac40d84fe9c8b169422b4e378b4a0c7a40dc51d08f216e2409c2d106c20c223f6c3530b6918ae342862a8f9f04f43b1c3f308e11c7e3b1871f08ee1fb23b1c1090ec638dc3e7807700ea206c3618d7b0d3e0bbc2c3813d09f2204c2384e438482354a27bc52109ed390625084fe90270fcc4094e3f87e611aa71ec13d08d9206e6bb881a9c7716fc2da4e39894a128c01a4e3788e61fb271ac07700ea13da161c2b1058538ce6e7837e84af0a8412b4e318a3638be1a785b49c5b18cc12c4e2b84821402714c2410681389e0db82489c4b01dc03a86669c47169c710c6c50d41387e36285aa8ccf126427c400d80aa199c3328d930bea00340fa4e1d80ee10543364de780f2036c06043cd879a379c0344deb82f603a46f54e1b894e13fa70cc48508d5381628d84049bff164c0dc8035094607ba6d1c0f71c09347e2858da28bff03242ff85e9010d345e04c815c9a2b12bc6ff43938726103420b8d148727347c2058d1684cf3694133839287730ee42c94e179b4a055c133839303490d6e1ad82fa9817302c66d439387360e4c2da438b883e0f5a1c2c385071616d26cac1ab1b1636540f94e1585ae0bea709c40d0cd90e3e1c785b48acb144c2b285b49c2314342824e0f894212fa703c37706a2381a706c2b91b6515b62ba856d0b69382e062803700c938261bb8e0785be0d1a6f7c3710181376e28985b4835306140d44dd78a9e15346dac4a70a0936b61d583ca8a7714ec0604dab885e1b420d4c2990351368e25085049b3314242824d8f85da35ec327837c8d0315bc2b485b487130e242da40ff81fe076401a45378d0214da36bc5df00d11b4e2c5863a8da30a642a746cf830609b607a812084d309b42d982688d8f14342da46bf8a1e09ba35cc29906ed1ad613b80c9007a) (ReplayFast.packedGroup 6 0x46e26582850bea19941e88013076a0ecc6df8305060204662d3858b0d8103ce08c84330172029c02f805d00b203cc08d8bad1722111c779815b07c21334340860709ba1c0c0ca87a2899b009400c8f1287c3016402f80b9014e2eb422380250032133408685cb043a1a0427583e116ce0d7433587430d92360a2e5c05f00b22eba266c0b9014e111c02c805f05ee1a045d7415b804a00642df85b50fda0d5c08640f381e6046421984cd03ee172c265815a83ef02e4053805903ee111c7378b6883ef01640fb8bc117721a1e7798607817202dc02e8059004a006401385670ac616d417b810d06ba3c2c2d2822d03de3b8c25f84a10aa107de02c81f700b237d410e8b6a8b97017402c8b7b043a2d7a0adc419099a10cc08c811b01e602e40538059050a172c0ad844703ed172e20c851d0866046408d805f00ba016c02c804f167613740b187030dd22ea40c983ab0b95056e02c815b03ef08745b4415b850a016c02c804f004a00642b9868105ee04340ad8f0b05fa087427481f7165a2d8c58f86e90c3e058c32644cd8866046408d80b9014e017402d8059172a2dbc598844702c62e5c6fa8573171e2e645c183ab0832132c0698ee107a103ce08c843301e6046e24986870c0e04ac36285ad0e0d03ce0e481190172029c02e805901e6111c08d84cd0ace08b22e2c05d00b22dc2266c0f31de602e405384470392017402c84cd0aea08bc02e8059009e009400c85b505ee04340aa815b16f62f045a58b2908320a140398df0899b01740e480590459046e05c80a7023203cc22385730d02046c01280191e21046e0e4805d00b20bdc11440f380b210cc5db8b95174a0eac0208bb901e6044e05082231711028602d8059166e058c02e8b770356034c05080f081e7016403880730dc22c9c5a4818b02a61b8a078c277009e367c2fc8edf0b8a364c26684c901e203cc0f9858b02261b042d387068143017402c8b7704ee016c59b80b9016a013c05083c9082207d45d9861d0b8a03bc21c8b48823310cc02e805b16ae04645fc811b07b6149c0668bcb195a30540d581231b161b842ed82231b42333c13b86a3079207d25e5c0b9014e009400c87019886111a35ac0731b6d149e02e805b004a006435a83951de637d42b98681170a0bdc6368c4d18aa2fc40868419050a033c0ad8f0b02aa2f2c17e8c2500e23a1a1cac0b5014e01746348cad16f2068c1ca85268d6b02e405a80a700ba111c6348cad04462de40d1852782ae333c1bc81450d6a2f9208dc0b9016a029c02f805d0a4e046c2238cb318de088c5bc81a302ae33541bc81450bff1ad45f3411b80be046c63785131709046e01c805f00b6009400c8ef30ae61a045c282f717e6315c086815b1e1605545e682fd184e094c2ff811a8a4f009400c85270e02310e78986808e03033402f805b1836048c3838d8b0b5a176c27584e90d8217f438087030d32125c2cc80f101e6162a293c0cd0172029c02f805d00b6111c6598c1b0356048c3838d8b0dc21c142d685db04461b246d08cd50ba609dc35181f50a4e155a5fccb57023210cc5fc83db043a2fee05c80a700be017402d802500322fec6488c7b088e3bcc2b98681170a321c17b8ce918892fe65ab8119086602e40538c79191a2fe42238ef3170a310a63ccb57043a04625fcc0b9014e017402d802500322fe46468c79088e15cc3408c8505ee33a6310810d05fa3c2a5dfc3e50cde18725d3c4e9088d046621981190023017402f84dd0a3a02e4053805b174e0f6c60b8caf1a1e111c7798567170a33440088c6a974f017402f84dd0a3a02e4053805b1a3232d460e84471de6159c5c28cd718e2004606782770246058c0088ba70e0d04662198bbf0231338e7798b84987716fc768411980be346477980b9014e111c02d8c1d00ba32d40278b8518e2033409187030e0e1b846c185990d8234cc3848d810b7214c408c4bbf886602e4053805d00b6013c1ed8c17195e343c2238ef3170a31ac06681230e061c1c37084cb079204645d3c5d70e112e165bc8ef51c7513866bd82f289bb13842c684dc96f302d405381a696af10cc5ab8b7580be209c5d085e296af016c5ab8ee707b62db66038b658246316a5abc4330172029c02f88270bc6111c340847706a21bba2f1cce507b633ba155c05f00ba016c02783db0076327c6048c5d198e0a14066816300ca176c2ee85e31c3a17a431c8ce905560fec0c7808517b9209e675881d87b6338a402cee1001e0f42378c15b0135182e340856d046110ce02f80590c163c0c21983df0c1610dc02f805b0de22014609812318cd201605a80a71dea069c1cc8e01100905ae67f816b187520162da8513103a209c40284991da616b25a8c5970b711bf61f984fe8de31c1c2d686c30d8235ec699847308ee1bf437781090de20bbc167813d06a20d0c1af8d810e1104661818283023110e623484888867017c305805900ba2dcc02d8b35086610e405a80a709222d540d181a7070e2e740b5814f16892d3602e805f00b22dcc02d8b350212056c0a985b5168a16fc2ae807301de0cbc5d882fd050a36fa5a1c51b0132101a2e5c5cb07a1182e21b860b07ba3bec41385ad0d96175459cc49102552cbe2768223043a131c5c28b650f1706ac76f460b8c160f7402c867387b22ea2305c43908660f7478a85bf0aba))) (q (ReplayFast.packedGroup 6 0x132c3f58703102a1ba40c9811a82b702e405b85510a9e14242ae815b0ad216d21d9c05f00b20e565a98b5907b22d521c9c05f00b22ebc5d483d917710e1e008847900b602d405381a7070e068c0a78ef500be115c2c78342860b01c413b80c90bf50aae2d7840684c30ecc0c841f780be01742d084de835f016c02c8b3302d70f6459b41139cf2155a032c01108f2017c02e811302d60f7c0328c9f196603cc65a406583ee06bc089801108f202e4053805f088e019413080f3170a31c2130c11300be178c5d08c5c80cb02e40fb80a7088e154c0d7816b0076044c008805f009e061c066816704c2178c7738df50ae6019467882ab0bb6106c14286e50cd9098605c80a7088e11e402f805b01e6307409186ff00be016c0ad86f508ae063c2d286ef02120cba0fbc1af02d60f7c089801108f202dc05a805f00b633ac60d8d19043a088c66a83c908ae130c2d085a509da056c5c2837718de34140fac3030c4106be08981f703ea06bc0d58305016e017c00c80271982324c13082f90492142c0f74305816e017c013821d0a3614341248c8083ef05ac1ef805f1de6209a0fac16b07be044c02f81f51de634620fac21d044605ac1ef811300be3bcc6488cd502d60f7c02d811300be3bcc60d803b002211e406782770a2639d426384e703ea18746c985e903ee15fc209839307fa36f45f341f78dda1b9c2d686c30a1a1a7c71286ea82d7044c008805f19c207dc02f8d0b081a034402d8c1302d6018c24781230dfd05ae02f805d1956016c60980b5014e069c0d18387029e05aa0fbc05f02263384008847901e6017c68641b38d9216b2089c1b307ba0f6c008847900b607dc0898123182a03cc60b4113816a029c089839518d2323418281a707320be477841138172029c2238ef3022603ce05c80a701e6111a0fbc05f00b6209c2f18c0717422d920d9c3dd07b6004420b80b9014e017c02e8059009e06cc0b881f7104e178c64e84471bea15cc75c8cc50996033c40283b483ef00441ed83dd036605c420b84790a4e1b8402e804f03ee32b468783b50446333a0fbc6e100be017402780f3195e0ed4668856709ba07dc68940f380be016c22b80f30d0216942b4c2f7065d149e1ed83dd0172029c00884471a1e11e41e4852700be016c2d08456836702e4053805b182a305c223805b00ba2ffc2af8c19099606cc381452789da087472944cd80b601640b3817116550e3e1cb838e8977170c2204433835607ca1f0c525099d0f2602f805b0b1a115a1e3c52506c23a2a1e0c58f08ad0ed606782770cda18042ed800500c90ece012801906b20d740864305804a006417b8159021907de26587028323029c00c86f082df166c093cd4d0d7903ce2b4815a81e3317c1ee8c5c80c7319c1ee8c68802303cc02d87f700c600443f585990b4e1b0c34780f107ba0f6c09386ff16ea2db2093c05b0dfe049c10e816f182a3234091839482df02e405380250032111c34084eb05ee1f943ac810d092e0ecc25d41278172029c02d8d0f182e111c779812302272e1463540f181e6018c00887eb0172029c02e805901e22e5c5bd8ba909960f640b78bc081e303cc3fb80110fd616642d386cb0baa018c37280b9014e017402c80250032064437f812702560c141ec80f10e022dda078c3d907920f1c02c84cb03ee01040788df502262eda078c1ab02c602e405380591776111c2b98b8d01a603c2089c0591bea044a182c7f70fd616642d386c11a66171426585b90ff9064607980110fd6018c02e805916de132c5cc8df501433c145ca401181e6018c0c880110172029c02c80a1171e0f645d38b94814303cc031819100221fdc372805b00b21bfc05085c5166606cc5d2840b09d21fcc21d85ad0d961754095816309ce2cba0d9c0b9014e2e9a050c05f00b6168422b80f30dfe018c0c880110fee13a42d686cb0baa04ac27387f70fe616b436485d30172029c22383ab07b21b9402c87e5078208742ad80a116d1064600880b9014e017c02e805909ba2e5c5d483d902df2ee4343844680230f7400883db07ba02e4053805f00b613a42238827182a1bfc0918527043a3232031c19101e6017c02d86ff00c61f940b7851109d62e146ce416f8dfe0ed43fb80b9014e111c3f985ad0d92174c1f080b9014e111c37f80b500be016c1ef8c130246145c633840702ae068a031c6ff076a018c3fb86e5017202d4053805f00ba016c18284470fe616b436186c90d1e174c1f083df086a34346558c13096e088c0918497036633346338edf034e05bc1c38cfe87c302d4053805f00ba016c60d8d191966156c091821d18de2fec0d181a7028a055c1bc85fe876b017c7808b751dcd0c1637f805f00b60c1460e8d0d02460f7c6388ce31a310c163fb84e90fd616642d386c11a66144c0ad879d060a1ff21d9c1cd06ba1cda182c05d00b616f41af83610f061694774419181e6017c02d805917222cd437f8baf060a0ecc2898b8502b62d54266879d02c6064434085b503122eb4203855d0e322ec42078b4c8767017c02c8baf00ba2dcc02d8b3517221fdc37280b9014e111c3f984ed175a10ec21a84c7043a088c2d68b67170e1b2c0d58edf0baa058c095430580be01643fb8b91175e02e405384eb088e1fcc5d685ad0d92145c34b821d0446139c2618b870fd612542aa8599099d) (q (ReplayFast.packedGroup 6 0xdf42978d9381a61e2a6c8c3611a622db4360848d1a6635ca6bec18f1d7935e62968c451b223a2a37ac6f50491353623d8ce0850b145414245d18ba216a2687c511083a305c1fc44e58a22127c27284be9a1b388c6224d0b86ee0d02679c4f31b222d42674c07f017e02f41f4803506ee0b9c1a04ce39cfa3b3236bc6d7188933866228d911999335657b8cd188e62b62626c5111899333e2c784e909b1245e23989168deb129437a4ccd8a5a16742dc411985a20462613c201184d33061af8609059e0d0265fc2bd1d7d324e0c78b26989b305c62683f8992309241a04be585be0d1c5f2814297cf050c5f383448d071a0c3604c8d892e166469d4ba79af61a7c5d382ee990f0d7c6bc4c85858e0e7a640cdd50b0131ee2c884be98f307345e6cbcd1a6131a61688dba98cf06f4195843885930b246f44c57831e31560c48852989b107421484eb0aed311624d852d09e5310e1a582df06da0d0a613c5a308712c9e1b08b26984b0eec2584c178776301e27584be97ff05042364bfb8b4213625fcc2df1cd12fce6be8d7697e3078c13545718ae209942624be7828638225f2c2df06ea0d023d5c0110f552f4e1a783fb0ada09ba5e6c2d11af92f2e16180351777025c1374bb7858609ac137809703ae00d25d9c41d088d2eb60c7888d83122232271c5a109c51bbe1aa86ee97531e742d54ba78b0e13e25d2c101006905de04c807f00520d3c11d8d591686107422280c1026a05dc0ae47a38f46175a5c7ca03140a281c59789fc8dff2e9411d86ff171d2e96010809717430fe420e84068d0f1a1c47a4b8f971e04325c9c021012e0fe42218406971f356401882e70e860fe476d8b8b817a0dda41ac18f10692e260c48b6c970f08f41a7807f01ee00d41dd84c3097e097c1e04b8586560c6a5c0c0110f812dee00887bc8f2b00443ca4b75831e2db61b08e768e0700443da4607828208f41a78607006a024420380eb0e052da605f83f896cf0b441784b5388620ed2014c02916a52d9615e827296bf27fc4f74b578b3e0d842dd4b55826a05725a9c0b907f12d3604c835d16860f0420e84bf16970eec1fc4b498862155a59dc3bb097d2cde2cc8e231d811ba634d835f0dd12cbe29285d6863f0c7c596c17d01f6050a595c0e9088d2ca66be85ac964f18fc35e4aa989ce12fa4ffc47313c521c635086c50b59209e34f86af0aad1a8e15c86a29037167429285b8902b1a84402c2cb05e51fce290852d15551fae290852d15dd1e8e290852d13fd013e02783808f3b138436147838caa0df23a9c47313b91d0e08e8e448e3311ec6c343c18d02101a0bbc177088a101a0bbc23b01823b1c0bb83c11db517c606b85f08e0f0e046e785a88e07013413947018a42046a37fc3551c751bd60db84c28de310c420346ef857209ca18ac31515611bb627384c08dd714842eb46e98dba16ea373c1ed09851b962928e8a850b0b0414246e38a4a046a370c0110e991b5e7108d828d57165c69d46a785720e72351c1e304e51a1e0c588708cd7004438b46699c4213da326c4eb098918ae0ca882a8c530a4c2bc4619857609ca303c23b027e0302300c9ff0a5a282a2a6c2930a9917fe2cb859b136d17ee06886d68bc7143440d40ff83ca03fa1f0c59d07c117661d68ed88b9701c432645c980aa3a322e2c40f0d4d006621880188323143c0c845c3807a36f22bfc0cb0109098e20482628473060411c457d86c235ca2b4c14f1b4509f6062827c87cb0b641f245678a1639022a4c3591d6d12ee2a4807100ea1ce43f384bb0fe1133603880750e421c34266871c8ac313a41eb45498e7207343f342218442089c29a4009899600222a3c2930181149e23987d289e3073412c44cd9c4a073471686a4897709643158e2488730b7c18e43fd88e61d4a1f2c34d06810f36250850b09810ed62ad8e790b590ece16c834d068500261e68008872710bc0c28488870f33cc67e84f1197d00661ee801886330c54557851f15690c56292852115510c160d5828303e50bde065840f0d550a3e25580348237165c08d42858b7e15f2131c3ad07c9098626a8ed6837b06f41474239884e10e20e9c50d095a0fc427f41b580fe016c18c8315037e164c1dd8034835f06d410241938a8e02fc2a44191848209aa0adc5c90c39055630c81d2823717642dc40f3846e18a474b40a780e201dc5e940a187b6343a032c38d1da1013e6e785ac804b0a841c040199a1a0f7c68c4011802211e403280a10236006407985ca803301640ad8ba902b6105c05c80a71de6111c02e805b00b2013c012801907562cec5c2817116b62dec0c885670ac62e2c13b85b505ee09840868b2902aa01c401f8db71695064602f805d00b213745e0804f050a132c3f587030dd20f4433281930be9056e23c80f2823702e405380a1088e0194008805f00ba016c02c804f17222dbc5988b8f082e2e5c0b883ab1bea15cc2b08eb91706132c1e88669060a2c941fd86811726064411c826317010286032805f00b2046c0508b90823701941c9801108f2017c02e805b00b2013c1c384cd0766115c2d085a502b6046c5d88b73175a106c14280d5091e1b943f587fd0a4a12ea08dc0650726004423c805f00b6115c2d085a502b60e1c1d984cd00ba016420b81af02360f642478b711756132c3f5411b80ba01640278b771776) (ReplayFast.packedGroup 6 0x150427986e91ad52ede6678290974f35641f1841d0d02158c1fc83bb0dae2fec5a6c9c113d236444d74ad593ca11cc4f84a6586a2144c16f88f3122a0a42497c095080d24560a9840685230d1c1a18291049123ce20e83f907763b3a3a1c3511e0e144c0148d0f182e2da43a1840707f20b7c04a8ce88f3b276c23989e68e870d442898d0f182e2da420383f9068e025409c81ba8e3706d409686278c4e233423a89d88c4f11cc23b88ca836b3c1c0da43c1946e11cc51641cf8b2e07345d441b5839e04b4313871b036a0f04239892f0b2e1d0a1e0c92f0b2e1e720dac499036a23cc2398a6b07822582479c49914ee258c1e0c5970e1506d647989151ab20f8c2398a650b2e144c7258351020e2e9c11a8101164e36445d48407078207342b184dd12aa16840da845694cb1b5c2cb84990e1625fa48ac8f30a2612cc25d83e30dae165c24c8ba7046a2c9c1848ba9080e073420e898b12ae2fe41fc48f3893223cc2398987039a34ec3a1cd590b32166c56a8743146923ce24c8993039a34ec3cecd590b32166c5798a3f0e870b7c5fc87431d9e041c1fc84ab03751c6e479871b0b2e12641f189150f3923ce24c871b0b2e23cc239870b116923ce38588b68e3724a4239891c839f189c09681ce8c0b23c423988f2839f073c302871b169a11cc5328ad0969b1c6c5758a658b2e24be28983e316862f4c48ac235174d1c6e2898b4c8c0b0f8c30284731226247427285971a1a2452302c3e3123e24a427285971a1a24820e7c3e30e360d440e7860508e6298c53584e50b2e343453246058a260f8c5368a7714c213945b4859714de126c6228ce11af21a8422d8cc0839f073c239851307c6181411a8b69125e2b425d3c5ab174e1b0a5b4cc1716d21bd2302c4730c0a165c2398513164e101c6c8841d1a1e0fe451683bb0b8d18162898ad11a1e13942038ad50b322c9a0e7c3e30c0a08d40e78aeb125f2e9c726460586a224bc5db8604925f144c203892f0b2e2c9e1a881530b560d1c36182cf1ddd24be0e78aea911b076c261460587c6107468783f909762bac30284c717f22f2a38dc4cd122611cc48f46278c4e04b438d481586be0d1238dc49908ea11dc56385970e3612641f1879d046a388c333479d857a144c1a7826b0e47072469d471b92f61c2e0e68d3a8c4f04b4385460595c614b431386c11a66175c5ab835f0c0a1c3e2c883408e170f8c23a8477158e2af42cb84e51a1a2afa313cd8315c5181651b85c785be3b3a266c513189a343c60b85b1080e0fe405f80ad017a1bd404d801d17cd04b6783812c846f0b2c178412d846e38f446b8237099a04b22dbca7508ee23f2266ce3d07c613342728477126e14444a28c450d420b2c2e344cd89ca0f8c26688150a5d133628885b6846f04b426684e51c7a073c23b86050d8616ac2cb8236839f139430286c30b56165c0e746058a2235ec2e3c2f30b6f072432644cd89ca38f41f184cd08ee23446c186c30d3e311446c44cd93d21334361869f188a27c2260c4a503b61302266cd8313d10efe2c68595098616ac0e4879c846f166449c41cf8b322bca096ce3d0e3604b446b81cf046e38f41f188c1039a12641df881509e50efe71e807f128a38f42968937124e23040e6872311fa2ffc270864f034a20e42d0819506fe3af42db88eb188e0b7c0268dfe846f1c6c0968e3d11ae073c23b899114ea073424c83e3100a1a84279847715fe14b457881cd08ee1384302864f112a16840c48125164e0dfc0878a3d06be0b7c38741cf9c7a072e497847715d104b638d8e3d025a22340e588f5116212640e684b90d261b246bb88fe83971c6c0968e3d111a13341f18c551b3a12643478d7b0d3e138433384f3039607340e782810e1622cc11b86271d9a0efc2e34c559c7a247c71e8c550b56165c4984c559c7a22e41f186c30d9a35ec34f865509c231542c382ee98ab13e41268381032a20c2446c477111a36f4536488d88ee1c6c09683e318aa22326dec71b025a0f8c62a4db78b42164a62ac4bb18aa368e0e68b289b3b1b0c2d64c5589321cd44b685ad0d861a3c6bd869f097212dc33384f30396073c1df8281046e189c2e3c2ef05aa171a446c71b111a04b25e5c309146d223623b8989165222345dbc5830b0e35fa446c3e30b5a1b0c366869f0caa13e4126888d07012ca63ce85ac8e1f0804192469d8b0a2ca2096ce3d025a231c71e846d11b20fbc09f8bff119a233c24c870f0a2601fc1f18d770dae364436188d1118a1a3c34f82df0b4612e427985930392147425584e9040200d426e8045009208b420382b50d3904b623b89e7137a11b4096894b13e212641f18d770d861a3c307869f0972199c1288c55029907f60fe84ab038d1c6e236813f17fe38f403f8515069e0fbc1f5871b179611dc3918bb697970fac1f78515069e04fc03f87f7176d235e4f7847711ad1c6e2368bff1c7a0fac1f78515069e04fc03f8d9d08ee19ac30382c317961c6c13584991b4536761f583ef0a2a0d3c09f807f1b3a12643d5860705862f2c1358da3839206e42ca8d3a9b3b0fac1f78515027e01fc3f286071b39367e463847713792ede3038bb68e3714541a7807f0e362eda6cec515069e01fc3f28bb68a5f2bfc6228af086130d841688d3116da0c2436186c10d9a058c6bd869f0c8e19545b384f31abe)))) (q (q (ReplayFast.packedGroup 6 0x2bb42ab41dd812a01e43ea8463122a077451847c5812a01e43e88463122a077451745898b120bba304c51106a235942028681097e13142c881531ab9117e22f8aff005218243fe88010a2e0efc20285c1012a118c48a8a3f09861f0e1688dca88bf245c22f8609158614844bd80290f851b7e36f85ba8f871f0c3e285171aca10142188081012a245426181c90aae1abc316825b04b20a8411a8a611cbe28ac0ee8ac4922b12942518ba488bf245c48a86090052359428b840501be2bbc57d852102a6117a577c423088d118e0a98c4288bf118c690845f1879118e22e8463187d2bb670f86b0922b182401485971aca10c42d586c30d921b0434f85d31a662454554c5210aad245628b89150fd62bbc5a8845d1889293673d8d76922f18240148af715ea165c28b8d650b5610c436485d3102a2bb448ac49f1551205629285568c1300a430447ef9aee1b04699845d1999182628882e9080a01e43d5851106a23594304868118f5182628883511aca10143408095097e13142c68d5d027237fa014c35100fe00a421382390912127605d81851ad500a61748028822710dc0898d76877f145c7254029825a00a4304849d1c7a0d441df847315c2293451a43f9846a20521dfc35108e61fbc29083510a2e0fe426181c9077e0b4448b82f115221c0c32043bf877e28ca3f7ca31122e2b7224ec9150fdd03ce290859f1aee175c36186c90d820d9c1b4869f0ba634cc27b84f30ab2155c72e849d01ae03ca304c12d1c7a1fbc48a83510c122bfc51f8a4d8b36145c1fc82d1098607246dd4609825a38f43f78a4d122a0d443048ac5122e28aa304c0291c7a0d441f1851707f212fc59382d10b3e07743048af8964f0efc51e4af989ce2bc2304cec109363384350845b0c1129361a88afd15f6245451d891787f2077248ac5171886397c37a80ab017e111c48a47ef8a2e1704725470b86da397c2d28c6682ef0a8421b83b4805300a471e81770c471c2c57b4177805238f40bb84cd08ee2dd449f4177825a00a471e8bff00fe0fbc0bb84770a2e24fc49d86231266360c29289090d921c0e21b8ea68c47127c1df41778a2e1fbc57a8af90b2e05dc01a80491daa101c24f843115da16a4292811282ef145c25283be805300a46688af7005305dc01486228dd3165c2cd8a4c8c4711cc4c08da31595181e15081cd1b1d0fe628b8591094a0eec14883f901ee02f420e8915028500a628b802907f20eec1dfc4c303922ca2014c517083a101c1f480ad005201fc02483bf0c46026c08081531d3600d20bbc177099915c66bb8d3b0d86161c78444cd931a368c5724177825a05dc28b8af9099a0fe401883bb098612fc0ee8a3904320874621836d073a05d40a78142899b145c57c8597017e02b420e86f5080e2c9c024809a83bb0b4428b84c303922fca0bbcaf5131a29c41508b530a2e2b0420381dd07f20eec261847502ee361449141dd8a2e02fc05686f502ee130c24f8aed08ea1664593892282ef012c2e08622825b181c09684cd0c0e05dc09687030c0e05dc09686e882ef0774303817683bb077409686070ae11d0e374870388ee245a374cac108ea248a2b8c5711b9a2b6a2b8ccd50b2e15c42398acb08e6073c4c04571931a2b940e68702899b277c23989ea83bb144c3038d0f080e3c1c01484cd069e2e4c5a18e2f0ae21ba41358b4d03ba33a41fc8031021913362898f07099a2d7c3a14b0188ee27aa4d8c47711cd1c2e23b893c8c0f38f45ff86070a26101c024810c8e072bdc5d489ea8c0f11b40968e3d0e06181c38584e513622c045c3847711a52e1e23b8b75925622f40e7893c960311dc49f49b197ce2be2303c3eb07de144c03f860717a51c2e0968e3d08da2ffc5808b691e0e1c0c03f83eb07f60fbc289810d003e01346128b8717ce171c3858a051362270c5ba88d28e1711dc499892b117a24f424b859d0e152f9e57b89eb15ca073c4c64b87869e181c1384b69927e11dc57c4b5f894a301a580ce3d0a262ffc086864d809a1932479c47711b118ce23b896c836b054c703412d836a04b45af8b870c6604b40bbcb430a2605da319cb87036a04b431946a5946629a41b08ae08c673c1c31986a5179612644794a6588f615f2479c8f308e629d44c88aff147a0d840e682d10b3e08dc5b386db0c7616f422d858a91e728cc4c28ac514d22b84168859f039a0d8411b86510db63af424685bc8d4b343c3a182e516d118ce28983e305be2994479803307f202fc5b48be516020d4403f83e3080e02040a983471ad608d41af86670d4a18cc5f3847309e226425f3cad31af22b82580cacf161a2ba46a68b0097cb168c255859296d30d442898b69080e054c1a34bcb959e11cc5744b87836a04b437f475380921c6e06e809a8dff1bfc5628475124d1bfe239847712351ba62898b9300522e1c37f41b59e0e04b4374802f00660fe405f80bd036a0d3c11e8cbf17cd06d609686e9036a1d4c38d4ba7837a0d023a9c03307f2110c78385131c96101c56a835100660fe405e80bf00fe0f8c0a986d71ad63a6c1bb85a30ea627a2374c12d0a261ba438d8099080e05de0bb8bd2969b0b7c5f280f7068d1ba60da812d0e361d0c3ce8ad51e0e0d442898e4b14ca2e9c2cb849907c61b5c5a6810706a2144c0148d5900fe0f8c203810102a600d41dd8bb70a3a) (q (ReplayFast.packedGroup 6 0x12741a886d51302165c34e897b0e6e35fc1688957020e1fbc6df898a930312744c9869d8ea2126434e83be8ea30efc24e8991039a1fdc57e83510daa201435086db020e2bfc3ea8af10e6316842c9828f89520a3a1dfc49d077e04244f543bf893a042439887510b2e0d442d586c30d821a7c69987d513d216842c984a90956041c1df475986a204f463385a519811d4624e810913e11cc624e810913dd127623987510eb2009c24e873113022b6c0e6859718d21c2c51747318eb21c2c39841b3836612e2398c7510eb2009c1a8849d0daa34ec2cb8be512aa1cc469886c30d821a7c69987d516ea25fa69dc987146a166c5f247518eb21c2c0848759004e277c1a889e50ea2127436a89a91a621b0c360869f1a661f544ee8b758b42164c25584a9020e2dd2667c27901ae3632642c32b06da2d7a421c32b10852f960e68e7e908716fc64246d389321b4a3acc49d02120d4436a8ccf0b4a319c09e8be51a76165c0e7898112c2210c2d586c30d821b3434f8d330caa041c3ea8d710eb225fa69dc351199e1694633813d021212745f28ecf092a261c34ec1cd0d3a34ea5f2c3510b4a319c09e86d51376277c428819513ca165c2d581070d861b04366869f1a6619543ea837f13ba1d661af8e6917ca1d641a04dbf9cd22f945ba4ccf893a333c6df8cc1039e372a2b8c1cd0ae1372e4b08d9112a936fe667849d021233046dec9bb1b2226a2667c49d199e33044c38cc118f228d2667c10913ca33061a88e3d027a36f2528c2a11a5612441c0449d88e6042424e802713c6261456c81cd174e1c2c519402786a21b5409e8d5d05220d1c0de8026893b04241a8849d0b4a319c09e89e3130a2b644dac1cd199e0bca48ac2370db512765288109093a04f44f1898514d2222c35281cd032a245224ec35106860d1c60b8c6706be08d424e85a11c7a2b4c4f18ad90a5a26d2528c35114a216946608c66971f0b445c74a51821228341a88a51198304f45704a5186860d7c5428a51198222aa6dec487182d2c260ec81e5006929060e48d56890b29045828e3d08f22fe46b58b08804f0d4409e8347038a0d0c1b88e3d090a359c0134d8f8a26101a6b6c4a91b6d35ae2df8c7a9a9b36c421e4d438cae179a0d9c6930365348669085ac9a7309ec31a41198b360462690cd391d5131ee2898e4a974f0b4434a46ad827a31ec238810719a9196e75986ac8907028c32d848296bf0b7c5d384388da70b443694afd86a200bc5af4af3935627c45fc89ec8fd71fac5798afc9a1f15f46b68b66971f07345c749b5936a343624c84f4936b1a8434d82cb0dba26d41774cc185a23302674c47313bd173629685cc99ab0fbc5944ccf9d5a3aa2660cd711cc20bba63dc35118cf3a6414846538ba6194a62ac35f046a0f92626c3e31a69311e2908a4c8fdf1fbc36b4c3f87c60ffa61ec52116ad305e1a38e570685301e150855895e7147c5794bfb8b5e0e9a5fcc5210b3e16e25f9c3771ad52f9e40a8e791b052f4e28884c497430a842e84b8f9bf60bb2593c5170042025457c430785a2166c1834a478b3228024dac5850b7524561bf864f1af62d9c519847314791276057849c884310841f583fe911b01e403f80a501663a8a3d1c0110df1008e03d802317251dce5948340804f009c0e382430181044e29081128eb32e845ba46d580f600ac148447f81d23612231c5970b36166452343e9894a22321dfc75d0eb22dd20ddc49b0a3e13d205ac47313c100a60148351016a3a8471e813d08f211c4080810702121134231829107de2ca43ba86d50ee503c623989c8816b06ec084802901e202d42e383bf141228144f18a0d136a275423d85210b3e396a1dfc1bb0a2e0efc2e083e9016a12fc26180290212139c10c821d08fe0d7c1ce43e99b4a0684202840715f20fa4223447f971e1e8c56a40b5820e2c9c01180b481e306ec1df85c106f2145c0148109028a1d744ec89eb0eae27c44f789ed0eb6272c05a85970a42130c2e384bf0b4e046c2eb821f13561b240b9847f06ce174c526855701ae10c433683ff080e1844273821d1ab236940cd819301e22e620ddc3510a2230ec5c08609016b041c08084a5094624540dd80b509120f225d0c0b704912e4e1a1834500fa2ca25c3c07b00fa0d125c0c0a5015e069c74f4b7586a22ca401a8b5f82720a425a9c47313092ca617282e700692c9e28b84a3122a01e457ccba10809245e150837c85130a2412447db877a00d2014c0291c7a04f4238844d0202041c23187db1d422e043f047db805204f42388e3d020e0d44750844d08c604043ed880196f61f861f780348fb70a44167845e8dab0fbc01a80b71aee35ac360835f0da918262888c0688bf165c6bf41dd8a422d42014c02908be0772231c2e5094a164a22fcd650c12350a0eec1dd08be118c2398ae088c7145c01484050fb60efc2e0809500f2145c23987e1122a118c26187c314691f6e01486088fab126c2968e651d1507763ea81dd0fb6117a3fec21909851f6e01486090a2e0efc6b2840508622b6456e85210fb617042318a330b3e35823edc0290c122b6456e8521091a00a46b28517080a023c577809500f21f6c48a84c3097e369410e8c628fab11cc22f47c58b46080424f84e709b50776014845f0c12145c1df8d65080a170421884730f8a07743e8c5970a42) (ReplayFast.packedGroup 6 0x17ba354c9211066065447b400f801e0054354483b907629dc43d818b11fd20ee41d89290312225a41dc195031e20ea599c50b16651bb624f86ec8617014c02a830a98ff010c1144c6986960dbc1f28de1073d305623c846a89bf12a41e984de9827166429685b897e7129c26d4be5881a05cc667432786a60c9a5eac2b903212ede0ef8d4a974f1b946dc8e58864f0c9c70a49ff81ae10346c6469b89321a4c34d89ff0971209e41384f2825f145461d400580e60004002812e96eb091411d8026887f035c21f4b5380a237621e5c41107620f2a2a6c4fb0a992cce250850086130a741844b0d819e01a2582c4a712292bf609e8af386a20d0a574c5bf1ca91c5e23b87168b2b122c2ab412796f6169437080110b2a049c3c04ae38b7e376a56dc4791b0d2b565768558948f16442c683208b1716242c549ff9a1a072411a826a93f314542df82c10af126761a78e2893032454120870e922b143c71546a386aa1a8a39bc5090e6d1b9e04c8e048b87146c3734191869e0642064c0c90b85208e2868ec290430f7c01d8066902701cc78642bf857e0abc060480b808a01b2404c51d0aad20061ac8d368ff703a46e147f786ba34da146c28d1d1115de64085768fdf11ec6b947598a221d641ae809903c62d923f2c07900fe10123f0cda707160ffa3e4c5b10b011dd608e83208ebf0ad429e85348eb314442758e0f004d008e1a8807b00fa02bc0588e0700451d4625184be8c9b144432647498b46137a3a3c03502722e4a17bc03f05ed1cde29c85008e6b01ec03e83468e0732f45ea8c7e8dd3122411c86d5830a0d0a31fc13b08d915fe1af85d682fb00fc2bf40fb82fa03ec09045518c7e0bb2215c2990aa10f5e21583d68da7167c40946ad87de0ffa350ca0f08f6284209bc13708d91a762d1856b0b251a5622681b885bb0b6c16e80348ad70b8417180348a5f16941718592899b11e408d40f981f2164a25dc5a91aee291a24ec50f04820d7404c81e304e10dbe1b78dee890b0d7404682bf04dd11961b085d688c3305459983dd18250efe083813d077d117e008872e888308d4220445b8a3e2672220c3e309f10fe605580a906ed0efe7508cd508e10c260e4822885f7126427942f184623a0c115423788c6169a089cb0905f503ce1b0837c816f10c42ad40299b621102013c0f3005202dc5748027059e0b6416f89e71b9228da013c0f3005202dc5728ae90fca1fa457e8027157a2bac08387ef0e622b8a05bc0f3005202dc2398acb005203cc05b8b05021227d434e8027804e1d6205bc0b705be0b64167823701e600a417882d905be0b3c09e8ea108e2041c08985971afe1d7c66a411393f6372452140b781e600a405b802708e63c1c56682371512044c56840b7846e03cc01483bf016e0c221dfc23701e600a41a886d508e61d645318ad10f92041c2cb8d910b5628b436186c10d3e34cc3ea8dbf15910c2616f82d9059e0bc63ce8dc9078108de01480f3021227e411b82f1059e0b7c5e580f300522c342428eef0db10bc611b80f30052009c5e54237805203cc5e5802901e62024405849d0eb103ce1df82d905be0fe407989eb15ee263463c8a3881e70bc411b83f9077e0b7c014845b0612117c39a895712f6264c0798f07131d03ce24c81190e0211940794309893212ec22f895712f6264c4b1811906c211846bc830888bf126439b445b85e208dc1fc83bf05be0b3c1a8813d1c7a11c423c83e30d2a117a178c23709320fe41df82df05b20b3c4d589f10b360bc44ec84cd0b561b0c36086bb1a66116c7838af2899b26ac2cd89bd0b560d8436186c10d7634cc22d8d8085e30fe41df82d9046e0b7c4d5859b13e20d4409e8e3d08e211e41f186ac846f0fe41df82d913de26441678499039a08dc36d82df147a2bfc2cf84cd158a0bc431d86d30b1629d422d857c899b0fe41df82df147a0b3c24c82d913de264457f859f039a08dc36d86a10fee1fec09e8e3d08e211e405b83e31d8a2fe4297851d0ad62bea22fc9571326166c35643f987f20efc266845f0d3b0b7c16786e91afd117e1fc8cd107f22084411845f077d13361fc83bf05b233a41df82d907f21d9c3b5845f85ce0b9409e8471020e1f821fcc3bf05be0b3c26683f90d3a11cc22f8d3a8d3b0efc16c82df099a1a741fc847315aa26a47838d3113c2272436485210e050fe634e84cd077e0b9c17282cf020e0fe409e847107c638f423c83510d2a1d4475087470fc11a560e6869487f30d4471e813d08e2041c1f184791d42126416c82e705ca1dd46798ce107f21c0428e8d3105be0b643a489af0ad626ca3bacea10eea1f823a8c5970d5b16ac1fcc6c30d821a7c699866707f2360234ec4cd077e0b7c16780b70d3a11cc35681cd18f20bb46e38a348d5b25544b08d91130d1a7616f82d908e636f456a44cd8d3a13341df82df16a607342398ba714651a761df82d9099a27fa2b5c5bf18760b9c17285910b1e0d44083803507a62edc26c833b029e15ac1d144cd877e0b9c172813d08e2041c7508800816f0d445c082df05ce0b9471e813d08e2121c5f98107016e1f8224ec58f0d590efe1df849d099a1a743858751093212741df873702de255a39bc1cd18f21aac51f46d3839a2b1416886d3122a116c7838bf915f51a761df849d0d3a133657b802909991a763a88759077e))) (q (ReplayFast.packedGroup 6 0x30bc6118c2b17d6188459f427f850609fc64b476b8ed629c44918189112120de4498877031e20da501c4eb03c62f4a4fec59d1e2d12de75784b6814701d405141a782f6069a4fac4111e1d27ae2058e6089b3168426c49df818a32022a6c03719e5137e2d084de805b10a42a64023805a008a4e8c14f1dd1225e2858e0e8e8f01c444b46e9884e1ba22a3c3510e8d008e00d8022885b13fc282842d0a8d270e1a58b92835f06bc11848d3809a35d2077c16901dd21d62348d4890b30a4c27d8e26906b3c0c67547f7820e0404147476b8ed6062c0ca88f88ed720d443a4769825a11aa3b3c51d0f891d962e08e30816f0a7405b452b8a2a34fa25bc7f7004d080e50289eb04062c044698e3d19d10ade28d833f17762ca2101c479140e165c42c852b040616fc4f584771bb60d5c4694203840614ac4f58a07138628140ca8bf1032a35dc08d86cb0a3a1a2429a84310925080e29584e9140a27444f58a0713fa360c36586890baa1b0c3478d8706be1d9c3b5847308ee277c469848705461d644fa8859092e12dc1018493030e065415b89c2840727ac1ef8b38838f080c0e3452b940627ac50389d1086e3584294852b140627ac4e884370eca1da423b88d310b228146c38d770d921b2c2e986890ab6124c0ca816501a6363412580269d87127c7294b1d87b22c725f8c29d0e0d2c7624b84ce963714641aa82b917e12c5e1aa85bf1d852c4e7858d2906812c465888b130a5a2c5a588c5210a4a2c4258acb15163a147c58d4f1998c630440918b989e2f126c29684d09e2b121c09b4f138a0a13fc149854e8cb7196c2ab439182b20e440d24f11848e071a786cc4b17fa048c5b74f0b852a0812784c17f06ed3bfe23a896a8c6718cc4594eaf8a1a392a1e8c50b07a13a266c3848d1c6520ce01f83c3106602126efc1cd0d1e35ec6ef84b88b0712542c18eaf0a0104a6029805102510ade15b85bf1d11366668a8d988fb7041c3ed4ef580222dec2eb87c08333058c0cc4d699da212c46b4801f02193a6e2508e9f0a2e0f4441181b70096097c74d4dbb8b3236ea624c081049e1c0a620c5211a192f266208bc904a23122739c4131ce539d673a840b1dfd3bce024815c885717dc215834083d738e40f58eb29de303dc0a14ee981ee05d40a146fd8a1a1bf2629c4af1d3d0a06140828718a53b9e2878ee384823b861a7827096cb14540f08b648a7314e4582453b8a7a14ea76fc04d064d3b660c48e3289b312a41e984d89daf165c5634ed386b2077c6b94ed180620084086439f8b5e16cc1cf4ec587da009a761c2c1073d3b064b6847312d53ade28f855685d7161c24a82eb1ca53ace28c84c29d5b14745994eab81a618d2753c3e30dcd3a962878dcb04d6147475d4ea38a1e09042824e9f87e6384274dc09b0156037c6b182489d33143428d80269d2f16bc74ac3ff1d271014747c0df01350c762c8858d06391bb628c81e30dd93a3620681730cd93a261ab83a29c2703547094e878326153c21485049b2f01e41a880950e8d362e1f68e1a822b04546cb8d8a9cfb36840f94e7b898e0f3a73cc6790879395e01d83df1cad39d61ee8e569cdf030c03443d18942130a007c1671d1d0036006800f07a1386e2868e1a9ccb3b6c0de83489cc30f646d64e5d81a22d4a204c409075a0f9a2f8c5550be10aa62aa82a89cb7059413c866c9caf03440344c658a2a0af46f741af835e08ca627c34f189d00ae015827097e714e45f94c4f9aa605fc1a04bf797ee31946274e55857a39360e481909c8f122475080c09c830394405467387ba19ca71dc5170fc938b603c807b199d1cde0e486ec8d47146435145079d5601f471580270b221cdc283402b803600ac716487b81ae21ea716c2bd03dd38ae1a587349b6b143c6da4e2980f201f47524e239bae140a5b1c41116a52c8e16f87349643144461d4b1f96422d8c58f824d16452d8e127825116c51fb62df87ec8a0f02cc058807f00fa141a325c07d00f6192a70ec07d00f62dfe1a5834496c301f403d834d1c8d2c865908b6104a62dfa1c5cda70716100a704c8fb11fe1b9447b425d869e0974145834702fe0302703c91d08ee2b1a302c60508ee11d45304e05869e380c11e87729c0700d40a08b929c030fbc7024dff827a0efc6678065068537ee03e807f1a3d37c65a186e7083a37c45a58df583c6394a6f8cb4301320d3c71e813d02ba05ec6d7812f1c0537be1ac81df04d537a614c85008da310a43684de19ba209f20d8c4791c7d06ae0d581b105d9377e2c382ec9bb3090472f4dd58cc21962410c0d1104115062a085789b9b168c1924dcb8a1e3726253850099bb329c607830319b9371e0ba8dde9b870a7434d4dbf81f200d26dec23d1aa536e627386d5893e39c2146c42f051906060c086d497eb05a40b0816d17e92d660678b5885a70b4c1774b5981a6035c5ac419b891e066a051c051019e09d40514b5188f62d426d8c52109e9366e43d8d0c8e6f129c39b443f881e10fa6c0c61d0bd203226bcc517098935ce1948e148ff701f414987fa9a772e9c455400988320022679c0c500d10f3627583cc84570cac100822a95db2bb42ad4cd5805e0432077c0ef022d334607c810c826303bc0984ccf86ae057265ec2791b35320601b806697870f8c235489780ea01cc5e1487b835a093415348338cbe) (q (ReplayFast.packedGroup 6 0x34cc2cd836116ae15f420d89a70f761edc54789d3090215c42e88a0504f63aaa4d3cd770d8234cc5ab851d06c21b3432a859b078e205c4e689a718d2251a4e7c13d06a2166c6bb86c30d3e273c52d89b9039e257c512835f1c920d141f182350482199c52c4a259aee1b0469985d70dca205c28e8a57160a29624e7c6c11a6615f423c8e3c939b35dc3618d7b0d79269e4e78b05040514a616c81050a511ebe0ef8b788a53390c09c86f8860f288c4a98a5506c20c1c5448adb1c790c1e4a98a23134e2a8c52a89cd06c21ebc2cd8ba51aee175c6c385d1140a1b0429485250902364c3238306934f288c4a98a5506c2269c5448cad1b0d288e4a98c6f0d8635ec08486bd13ad254e46e8a1f144a254c51449a785b233024a9c109134e35dc76481cf0d9207244a985d316f23aec28e85250a4228845828a229a2f0d7468b4d15921e11dc54e4cad88f62a4a63cc4a71d3d156e290855a89b3147426c4c6f8b5235dc2cd8a2898d30a840794c0d8a8615140604c099cca0c924e5cb2d0649135e1dc84d690fb11dc4e5468d88ea21f2342c68d0d0a34325f6c1030e612fae54c84771215294e0c48024901310c440448ef91de11dc52948dd91ba11dc50e4bb9921a2a6a5d2caa5139a2f3450f40b7816e2d0a08cc58902312e162398a8e96f7272c6d1896c81e303c44e54b319a42080a548c4731521194e1ae8652940f038c03649d593aa32344e745d988ba1762486c477121900260048a0691a7002446949238012248a4e1c00913852ca60048bea885b002421647f780121fda15bc009056d0b2600482c8961300246cc47db80121f6a0f5c00903d50a3e004828e8e630024398453b801214ea3fdc0091b2d1fb60048da884bb002412e47c18012381234ec0090d391ef60048e028f7300246ff47b5801238e23d9c0091c8d1eb600487fa8ee700243b942bf80120afa3d5c00918d10a36004828c8a8f00242a347a380122e921b7c00906dd0b7600482dc8ad700242b543bf80120efa3cac00916111e060048b288e9b0024763472f801239b2161c00905851c3e0048de68e1300246f540ff801203fa382c0091bd9030600480c0806b002401a45239d52072429146f9822a2452370c235053a3afa349c473152518c6318869304aa12e411a84950a01194e28d809904e1156e2e98dc30ab1148e5a186e716f203ac5d9422989421bf4114855d112d117e1a78bb8871f00243b1813f1c7e0fcc2848d63088a148c29d82450a0506a60048763028238fc1f98509067a366428181a9088a022e0458402870b09043878ea286030c0419e8762860314341f98e9f0a06129c6d542298a16392c74d41f7822a164a093c2e705b2043208ac0091a29044e0048112817300943298c0680bf0234640405d846a3ab202dc50f0b690166067811480230f6c656400996f6049c11482b900120cb4195838f0022117c370878118f207da004cb7b0452049c163829d00121c1437c8efb0ab61ac43628d770e1100260088229024e1e545bd82b90e5e00241c281090e9a145c6d187ac80132dec3ca805d00b60c6c3c0859b0012301464d8301021235fc370400996f6016c02e831b0f02166c1148127058e1ee405c8b15053a017c02c87a318122ff45988c0d050603440048ad48f47016c02e831b0f0208a4093879500b20c0c786839b096d1e566c687aa8e2f0eac1e1470793fe155a114c127045200445bd832b065a1e040b786e084532dec00887ab00ba016411481c90e0e1e0469886c31af62d9c37081090e2d1c1e093805d00b62e14383835f15b61f02335c5130fd916ae1ed8c6e89c7147c60343c99b42176c586430980ee01cc5f64127861200443ca87a3024e0ca43c087bd079219ac0c48b6d0f810f26084812683ef145c3d64127861200440fb87b30f7a1e542cc85ab0d9a19543618d7b065e1b843d1805d00b60bbc16787ab024e3be46b841f796f600440fb84e90f72017c02e87c11bc6147429084e3094e1ed20fbc01100be017426e851d03ee0f2423c811b0f81378e008879500ba016c3e08ef508ca0d7c3c082df1b99373e0ca849297df16645f74dbf857a2de25f7c51f15a92de61ae80990a3609ca383c05f00b63912184c79500ba016c02c801116f62de418481090cd61e8c0c48f0d17de1c1c3c083031ced0c263ca86e116f60044776870706121e026c6c4770cd51c1e02e805b06360d7c71943098b3616ac3618d7b00ba016416882ed06121c1a68cc59b15a9342612383469773090472183450b220b7c0c286b91229028619f8592803300645dc80a11a3119ce5888d08803300643398bae8a47110c2228e46886b148c21a8556979f09345e74bc780e201dc5e34d75869e0d026b0c5a90d861a7c56a824d09e933ce7518429122933ae14e8e4c99d3296c485818f153132061a782410d7d30be05480bd088d30ae1a583409847360c71081ba97e301640228dbe8be3103c2f84beb9652305a5e9c07504ea17d258ac0eb088d2c465888b1493eb27d46f183ca977709045994b938132146c57c4b3f87e6386a59cc59d08f616f2580c47513c12a1e48f8475157924864908475157d240e4818475150d281e2b58035095e3b3a502c37f1b9e35da479c8f311b1248e0eb81e1006923ce23a89e49127106c13d8167031a18d2448c47714ed21de47989f08c43) (ReplayFast.packedGroup 6 0x1b0c6bd868f065e365c6c686e10a4629e26cbcd7f1b2707247548b67137d36362918a7a9aff0af428a826a9aaf13ac54a4d39888239fa690ca1108ee009c46d4d1b918a11dc4d54d1988ea283a68ac8db08ee2842431c8630b4d110624c844094df062c53743e98a32078c75983e9094631fe08387a28dc3308c3708bee84d709ac1398d2918fd34462758d78975b079c1c4ce531c760e22536c477147124961f1868107fd20c647d8195124909a624d8c230a3e2fbc11a84d1053a09a40f88c7e83d7040c08581ea82332f3425a81188d0f20c45d6868714d92c7628f8b1d1d6d14a65b08528833703540cd4385869e0e120d3c0e9034d2f1e0398bc6856f0cd415b45f184f617c212ec07904b91eae5b087aa98930f7473a4b87853a31223e0c0d31cb51ef60b38e128a933a843de419b82ce066a0f5c54903d5192e32587c08ee72e1c3b94c578b5a218e361869f0d1e194e24c8ea90883072432984410dcd20c647a8831032a247a430c82d10c2236c0c58a10905b20b423b8862905b23840ca882c919b367c315cc570c562332685ced91a070d844fd4ceb99ca33bc1ec8cf699d30d3c67446198a36024430c47bb80421eea674cc4f1a152ef66888d1b07b62ef25d1cd0717460f6c6814cc187a60ef251dcd770ab61b22089cb61022528c6518847314752fb65b082d917d930f61b08c3d1a5622f476c8848995b11d451a4a7188ee29c2637cb6105b212a46db49299c0e11cc23a8928895312a4255857e98d311cc62ac477122531064c684771179255e457847712ad26c64d88a388df3148462386f91b6130f6079855508c9302629084649787080c4e08c3d14012e962d785b104d52dfe296846496f7207c71288068c0318041014b4988ee28ea502ca3b08ee23a2471c47711c51ae60bf86b886b727ec50289f285bb04fc238410582021ed207fc0ff06b6041416e48638312218a56dc2d9069a352c5558f091ab92aae16c834d1a96389c1a04a9f809a00d21b8c0bb04920dc41f2470786961c1a54ac3590a2a31940ef82bd1a522a3e54682728f6f07743db84f6951b010c1164a8b865e010c1194a5988ee29b252bc8e308ee28da29fc5970b75136e14784da864314fc1ea84dc8413082410d83209483128c7384a258f6a3b3a511c47713d9281629685d693ab079c6b949cf85be1f524d3c1e903b600d2252c7b718890e2625184a50afd0e0e1c18388930303d407b8c088a5f1284297488f8d5206240c7888e92df11dc537495f888a110c0604953859208b2483c2bd032123be23b88ce90870af41208ebe8f930d2c1b688428b6716cc3e4487b86e60dd406047bb812e2be22bfc10b0afd1ede23c8bc28e0311dc48746d388ee24c22ecca6d08ee23d218fc2df06da0c7c621457f820600d22b8c36d0656309a242c2791d190c1e1a7898082270b646ab81e517d903c624286d30ae231bc36186c90d1e1a7c2e98113060e03c42bf8973039e080a183c975039e274a078c1130ae2121436980f1060e11dc5bd40f18bb2073c3e780f08bb32dec23987cf12d50c1e46481cf1165044e63786c30d1e1b4c0c682d9022617641838ab08bb3044c2b88c6f090a1b4c2cb80270e021b0469986c30d3e310462a88168227044c0848bea822712140c685d90a1a0d2c2da8b6105b2355c19681e50206044c3d8c3f11d2d17660c68c6f0d92174c2868b6105b2355c07f81d307e214745a483fe890b12142ec8bea8f2f11dc54c45d9890a15c463786c90da606341a585d90a36156c380c90908ee2a5a2ecc6c90ba61764380890708ee2a52380c2410c4a143c1a58b051b6a14742a185451bae15641b783f1053a30ac15b8b7e8bb31b242e986c30d1e149472c8ceb0ab1121663786c30d1e1b4c0c684850f2e148c55844858ae231bc36485d30d861a7c34786d3031a0d2c242857f152e11cc28d80990f722a322bfc5970a421c046718ea90aae0bec02085d8890b06342b886d3090a0904287888d0ca615fc0e48ec913a91e5e2428aab191a1e4e0e48bd48df321ec2ab44859b6a1212369c6f9031a15c450f86d30f26009a383c36f0ee51b4e36986f9920a11dc54946d395461b4c6bb44858a1e090458284850df11b4e36086d31a662a842908bf908f21c1a3c9ca9308e61f3c544470795262d4471e8a888da71ec42878241090a1b4c54f8b050df3150c2a2836f018204d45bf46d38d8234cc40d84791c7a32b4544457f8a52090428e857f07c915c60c68aa71452166c2b889d705a2368c63789790d861b046bd8ec903920ae40c88ab50932162a2b8c1091a290c1e5208ea8831b254c18386f91a2a166c6bb86c10d9a34cc32386550e0e1e4c3dd87b714b6274c485836116ae15f42b886d31d7a0df420d8171031a34e23c9c9a711dd1c1e551879314a91be618388ef12a60c1c3838d770d9a195437c8ce91d791be66bb86cd0caa0d846c384790bae14742928521140a03cc24682a10f2e2ffc23586f907e625ca37cc10b16c21be454b47978f2e3bfc45947978f2e11d45458b0515191e5e4838b0512111e4e1b08d770bae1b3428e85250a42195454f8aa101e62c14150896e8e0f3454183c109060e288c4a9859b139e295c52d87970f2626e40e7895f144a0da41b3870714b2090476481c90ca51c1e0e78d770d92174c29087010e0e346252bcd770d82))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc08a462b8c56317a375ccc7198a0f6c5c1401180221baa40ec0ab0176068a400c41f16291bae5bb8b7107b22dca008c01107be0f746554011802232ca18cc3190dd50676066819c8fe70f7c1ed8c1a8e371c6c20047af99ee2e5c1ef8ce48ef7042c036465b8a42196a36ac8350daa20745ca476b88ee2392375c7f315711b8628f899a8daf2c5459583a68dab3c04782468380fe1002315c3df18b50c5618a8ab48c331ed42b58ece8c031a0c2d442fb8d3e30fc17d45cf8b2e148e2908d6089b339a4147869c88b7145415e820109d22a3a224c1c904b10f964708475145509c603e807904e100ae28a807d00f200ac13743af960223521c0c87d11910d660c5896285ff127c6db426b831220c2126ca2311a907ae6a4812c820b041c08241d79ca604a60838119820238ec3da4017802e046409489b0816f02dc5bc4129802e046450a8867147216b436686551ae20d7c2398a2f077e2bf208cc1d7175a005c09481191a2a16b4366865510c207ac4ab8025140907ae0eb8119002e04a468a85ad0d861b34347869f10c2195452b89570a263aa41c0824d0cce042c1f1840507fe111404d41d78232005c09481a5065e16b436586cd0baa19540eb886118c213ac273895711ba145c62d8ed10fc2317469083db004a04ac43441d794ae255c6d18d1a823304640f581d70232077c637834f002e04a468a85ad0d9a1954416851b07020a746f782731a5213b454641d78b5a005c094811918de355c361869f18ca08d41a7851514ae199c4928a9482330d3c00b8129034a0cbc2d686c30d9a1a3c6bd865505fe04640eb86ed1a2a295c416851b0c323b341c080f1053a13641398043169d075e094834f002e16b4361868f1af60bfc08c86cd0caa0cbc1ac81d70a320d3c4168381053a09aa0ebc5ad0d8234cc36485d30496075a1acc017065e04a40d28d15105a13b463042ff8392078c75482f31359075e3bd877d03ae285a094c109004e0d3c5c083e9069e2e0400b81290b5a1b3432a8c5710ca28dc0ca83c107020a7404c8b791c02040449141298496005c3bd877d0252285c2d686c90d82174c69981d79436148462386eb03ba2f942ab41b384f227fa094c34f1406284c24c81b30392046653c8118802f005c09481d706b20bfc2cd85a70d9a195436485d3075e30f44d0893f14a6229a1d7c8a312762e2458c42ff85fe077c1c480170252075c1ac82ff0ed60694637859b0b4e1b3432a837f06be0ecc1f280fb1a5213b45fb435b87563122094c01703ae0d6c094802683af005c0eb835982120bfa094c3590252005c1adc76b16da2da21acc2bd0f5e0bfe2cd80170b4e1b0c6bd82698d7a080a094c0170252075e53888f88253005c2cd85a70d8604a4637820305a20d3c2e78a788253005c15e834f14fe1ebc101811905a207246dd4017802e2eb4094801705fe075c1ac8db90b36169c36686550d8234cc361832f032609a460481a51076009422d8c6286b3005c27586d5002e04a417f84eb065e0694630888f16fe20ea0ebc59b002e169c364869705fe0d3c0f186ed02321b0469986c31af60cbc35e81d684d335ec35e826885ff04a42cd85a70d8635ec1ad41d78b36075c134c60116ae282a0ebc269178504a60948026837b139c7384129802e146409485c11a7d04a63ac801682330cbc6bf4017802e31bc08c82ff0252075c69886cd0caa1b0469986c30d3e042c0de834d06b106f62cd8ce3034a34c43608d3301e213b40c981bd08ee1fac5ab883b18e906f669886c90ba61a5c2cd81bd18122c7449c435985b2376c74b83e30cce08d41f2835f06fe223c3ea883a85ff046463781290bb2166c2d386c30d1e1b2434b85d31d9a042c1a682ff01e20d6447b8b1d11f50d664b78477163a29ca17fcddb1d2e0f8c17f88f70dae23fa17fc96f08ee1b5c53b4129804e046609481190212075e3438b6d126211dc575411982321704400411998de166c2d386c30d3e0d6408c41bd92862dfc49a41298b3604a408485d88253169c3b286c30d3e0d64637811998ca145454a8235124a199a00bc1d7065e148c013801702de233c6858854802f166c2d386cb0baa1b0c34f8d7b0d1e12647128ecd1d52046431581a50c4e38cc22c80170223214c23b882a802f0104092812b0252043c088830305fe018478686bb037a0ebc2248c51035a005a291c59b0b4e1b0c6bd802706b71af46cf41d78b36169c36686550d8635ec29181d706b61af4467885503123af44fd435b869e166c2d386c31af61a3c1978ecd1d5204640e4862b034a318430c835b14f203c426c880b169d13661ed83df18ba317c1ea844686b735fc27641d78a46166c2d386cb0d121b0c6bd886306b6075c07884d90d7a215226cc6bd13ee279c21b8dcf08f238f43ce41d7820e0d3c2cd85a70d8635ec15e84e914f238a40eb86bd13f61e8c26c846486b7218c1a7859b0b4e1b0c6bd832f06b61af44f986e113ed0d6e6bf81c9179a340c1ad48638b36218a291c523069e166c2d386c31af61a3c53d8ea903922a2c53c8cef8a3637f2545c6c30d1e3aa40e48ecd069e0cbc28d8d7f1da203c427687e119d633bc72083db172d29ee35e89be8a47148c2cd85a70d8635ec3478d93069e169c361869f16f229e414e8d3914f6311c53e4a79857a14542748a8b04e5148e1a7859b0b4e) (q (ReplayFast.packedGroup 6 0x18ae4ce8c8703210b1e253869c84570b1c274822a8b6712bc788449d893a37c20e3c4ab038d16ae08087da89c70d443dc44a985ce2602180c379111d06a60d483011c7d0ade03d82b684bb037412e445584823a92215c50f048224546278c0d106910a63f78b5106be147418343f9846a1eda0fdc1fb1e210f5e16f834b06da2d7c2c68ece838f0b840e343b9806a0f4c22b43a7869632121cac2470f450d36071827286533784705432388460ffa0f2c9cb1db507664af85b282170fb406041038d0a3aa205dcc69150d00466378109069a00446b981e503b20b6476783290b4a07244ea8ed3017603fc085839516be3094151835f1d2e10ac2da8513162216dc0d284a9020613b463a410b80220d347698d7303b2042a18cc8c108ee264217cc0a500d9060e3158940817702ec769801082272be40248e8f01360ffc0568b4a81772eb4089818300220b5c17c8b61069a352c6ae81d903ca03dc01a80bb0b4a15ec5af83730a26257c1ff42fb8a7614020ffc03507ee2c22089cc6f0022060c08482d7069a352c0ec811302160e52089c18316c2352c0ec857f0392004408480ff05f207fc1af81130b32165c54089391db22282089c5a70d92174c089831905f629f218ccd8707de30520ffc2d7155607fc19142fb96062c2c4cb84e3160d044e2d386cd0caa1b0c3478e7f0226396458789991266294c53f42f98306352c0ec8109021505ae0ca816a85eb3a840fb42219d6e313459b41e78a4a301a0efc557031b10c417d4183865200420bfca511231042e1a68b61021615fc28682f482d7062445b4143908a11dc4144103832a062449340bf88ee23b2031c3b902fe06544934011821200440ef8b610afe03fc3678017031a0d3428a8c6f152a1a0435686fe8023042463780ff0022018c16c834d085602f405f8429085e00bc0a1406381fe0634284834d00220b6429e837709f616d42b183fe8023079c17c81e701fe018c0c68103002231bc16c834d16c205ac0c1822d0ea615b46c741839a5219ca0b5cb13017e02ec4a941039c820882031c103031900460f380ff031a31bc108822702060e9c16c83d7069a1a0408581a5002e060c6c7809b07f20d4c5dc801102d6018c18c8303077223aa1ebcda708d611541eb43a781fe063408183a6872b0a4405d8ef0820714245b08103021620b408a824709fe0fc42bf417f90f20ee447e4063872a018c1ef85aa817702ec124817e83bf08f40ef42ad85460fcc789418d975a06320efc1df05b203fc67482ad1bf11b3e16c80ff03be09040c882ad19d119ce0fc8376830703ec60b8183068518ae23b8afa828711ac0a1437786820ddc0bfc34102fe0d1a05fc0bf03a232421b8cc19183e0f6c59e418d81fe31bc1b880430b820d340228e4100da0fe431e84ed0d8e100400b8b110c56369c6898d251a3a0f640c6437181fe170425b80ff18de0b641a684ed0b820b6c1b886c7034a064c5888c75178230840918389871220e20f3c34d03cd19ae5d98404865b2d3c1968c5a8c9331b463983db16b9075609e83f708e1074605f8b8a800f074400381d483cf04240f3463d815602b42a7462b89da19ca254c8a9113e34ec44d43b98316062453a43a7802e1bfa1c4c895031e21e21c3caf108ee24da1b8c6c7002d06360c68a5d144e0d8455d432d87b631720f3cb61176e079c19680ff05b22b6c6a581e50156026c3bd82b503b231bc58982310d02363a1a9c83908ee2252196c1e701fe0b646a58adb03b20794081857f015602ec05f809b0286111c1f7840083cf2edc6a581e503b215fc0f3850905eb1ec42da42cd8c562d3a0f3c0ff1a9607642bf803105b2079c3bd804301520bd20f3c0ff1a9607640f381e505b22fb42bf84ed162600c41188753059a0bd64118142859b02ec05482cc8287050c60b42db81f61b3c1a142c5911e21ca102c4ad07e238420d7c1570809044e73f8e59113903fe19681af01fe0c9c10b863d06da0e7207fc66b040a2d8407f8021006219ac0d78353008618f403680ab058a0e9c1ce85af1a9605740ef802702260cf408a8834840b08140d783530c92079c2c8863d008a01b41628bfb098508160d78d4b043e085c0e4863d073a08142d0835f1c82114467580f1156e2ab455d8ba7154908160d78d4b008e2d840ec82f506a639042bf857b040906be08481ae85670fc468f41af835e3b4c1a98ae3022606bc1a989d509da0c9c0ec82d71dbe0cb476781030566309474b82050f561b5c151874303260e1a159c50d045f223408a420587fe10042d7851b0e3637120d7c22f0cd62d84228810306e206bc46982f5077106be1968d5507120b6c27681af056608121b8c3d3095108be335832d16c2040c089822f03ce077c0ec879509da06bc15982c504ca0dc46178d4702421fb422b858d07790dc620083f107de0dc2117c32d1a9508166aa822f05b60812254c4a91b6e0b6c2bf43dd889a164a18cc3dd06320f6c1ef8d0487bb34045cd83dd19fd219e2538db680330ffc6d3801890c30c5478c437185b20d4c14883711de10c665ce83d9173d06be11881af1e160c623f9c50d080911864308b6e82d711843f9816a8f57092405580bb017e1eaa0b5c16b16690c6640e839c862b0c6418a48659cba2d4c0628bde90c703c44424861993e0f7465148359d0e1402416c5010a06) (ReplayFast.packedGroup 6 0x290401a45a38a620022216c4250859162e4df819510a9151e02681ee8857257c6c742fb83262c4466c42bb9d4e209a049c547180d023616f82bd0a2a32044ce8e43048202341ba809305f5017e16f899d1c860dcc049842b0576017a049c4ad0272045449180931dcd162617187748b070b7c4ce45398b46080429c456592f207344eb404b80963a3a2a3c51d0c6107ee16f81fa89b30b7c26c453989d22fca222c56d080510e66ea871680f301f403c826e83bf14840ef4377840a0fc412f840486af0db421c42958aea08ca11fc0bf031a008c1a88011047e0ddc2228017065e1a0425b856d0ac60bc408381d3050a0a541ab442986a21434497853105090dde05f818d002e14c4286892f047e10a41bb45318a1a0fc41ff4429831a005c11f80bf0a1a24bc63d80230aba0f960e987a3072a12bc73543778ebe0d5e1a880230f020e541bb432387e200d2160cdd10a990afe09c882c847f06342e080170a1a392c05f418d80220062085c521102e196c0c686d880cb14341f68322803302fc03281a1033e006428d86e716861f9420e87ed057e2dd475f4065817e006408081071c5a16b436186e700ca0fc401a823f07c901965a186e7083a0f8c04c8ccf1c5a1a7c09a82bf1d7e2de411a81c90cce13841014019817e0d5c57180bf00320d5c0138e9900ca387408584ad020e0a12085ce9900ca38740d0819f06ae042c160802d07e2041c3b943af883e2caa00cc0bf06ae041c71684b308522ba4078850d075e040408a83070032219c3c083f11981006600c863d15dd115628682ac803313b400c43af875e01b2214c027017d0f9615c8ebe875f03946c2430783a639ac12380348583143470887ad07fd0ade25784ad0b22143461587fb09fa1012085c50d1cd613fc5ba810a850b0b042a3425d81f604841738af283a3311410140bf802202fc00b82b7060e05bc1424191869e09040c88ee7040a01e404b87810ee6074412e42858b3616a436686550d8234cc1f283af14161de44e38285129e06a447942858b521b242e9850d050a34ac1f98d34875f166c2d486cd0caa1b04699850d075e090422a8475085203cc1b0829d0b061c8c0c84455849627143b7876d0afa03cc5ab88931d790ebe2cd85a90d9a19543608d33075e11d4214857d01e611e41508e3f129110a64dd83f308d6133423c84a7103627021d7c9c50afa11e471f83ae87cb231c46c88d501e62d5c1e382a10a3a234458288ac860f02fc00b83071b460f94214895d0f2206a46564429817e0c1c6d183e50852005c6bb86c30d9a35ec32a845505de0bcc1678481839218aa22ac2b7017e005c23a89550dae0fcc23584a708f21bf2214c01712a21dfc0d48d1887cb02fc6d1801711b622bc4768713048235dc76482050d9a072432a8532860f0adc05f80170bfe26dc46285a90d8234cc23a86cf094e1a1215bc455017e005c2c484290a72118c2d486c10d9a34cc32a82b706be0c1c1f28d6f0ba20a740c881c9179a237c4768b3911c90f9622a8589017e10a400b82b706be14e423185a90d8635ec1f2848114350f966c386bd0d410c1e05f8017056e0d7c29c84630a62174414e819103922f341f242b7848208141a78307133a0d142b282b68a63005c50884819caa2f32214c553002e17fc2d486c10d9a34cc29c88770caa12042988017137610a44d24481890226f2299cee70c56025c3c0453188ee231453288ca8903092c4ec87570eb626ac4f48b570afa03cc75e85330a6212047554589817e11542c58016836306c42be452384820dda22ac0bf002e162422a85230509162605f80170b121dac29180168b13073c31385239d420e3a160c2470ee50a166d188f2817f004414282c10b3602fa160c2850a460b0424c85a90d8635ec2c486bb05a202fe05f8a3e8a470a145b48523050a21dc3c98ec88b173a840d4452385820a146d18455932611dc46142c190ee0a160088d770d86115429183550d92146c2ad8d7b05820a145a484770d7a27b2160c59708aa35dc361852306aa1b2428d855b093235ec360828511aa23a4168858a850b0d5428d82c10d361474142868113f1115600884551aee1b0c6bd82030c4a1af4536462588aa080c22a89cd11cd148e0088f071aee1b242e986c30d3e1a3c1bc86250a46126475486f90e35148e312852308aa11dc4c6462588aa3c1c2918d770d861a3c0e784770406126475485cf13d9148e1bc84551e0e00446bb86c90ba61b0c34f868f0a4622f445f84990df23aa2291cd770d861a3c2cb81cf0406235424c85231d510e1628e8b0483530fcc0d483848b7b09044ce8cf30c4a0dba22ac01108a90f961f284770ef511562de84550c4e368c5e681c917aa1dae3a1847308ea22da3a1c97b08ee22d238dc98f08ee22fa22ac5bd1e0e35dc36485d306f21c6c12583551462189c76481c90ed611543a1477b88e6237a3b5cd770d8234cc36485d30d2e125c40a86e50a4a206c1f0848b149a05cc02b878503651d0e3b589208e37255c0e786268b7b16f425384cc8b7b0fcc783850d1aee1b046998597055a12b42578e3f08f216f41af87f3069601242a446fd9aee1b0469986851b46256c40d89588daf1b3c6d184cd12a91b3e4d484cd8dfa38fc28e84cc8d0b26cc4d489af0362206a2a2c241160a15141bb45b385ca16ca339c2010961))) (q (ReplayFast.packedGroup 6 0x153401b85dd0bca17a433f808508ee10f20b0c003032e036406d8161193a03645b78c9f0052030c01d80670bb6003c651866113d5065e2258003815a000c0538c9f194e03be22884d6814f32940538ca1015202ac056800f1946123c625870f17a201c40708b6f00a2039c64c840d005203bc1258253049e31dc64b88591c4e32a4277827b0aaa17c42e2847d0a6e19f2077c0a9015602b40078ca3091e312c3878bd101c22dbc01482c104f9029e0078ca3091e312c0738c99015202ac056870f17a203845b7840d00520ec4053827d0bd619941e540a7805202ac1258253049e31dc64b8e2709de0f9c13186708007329400180a7193d037e07080de814f003c651840d0052030c73c800f194619944f58c9c8007003c6518ca5081a000c5e880d916de065c33c85df01dd000e652800f1946103400185ef0cfe065a001cca5000608c465083b7014a029c5b780e3193209ec13a8ca9192e13ec6ac80c918ee2ffc0db8a9e84c7177c2a64231801e328c2068029032e19e433b85df0cde08c464c80dd01ce038c5e88b6f0922277a118c00f194609e413a8c9b192e32741318467083103be72b8c9c8007003c6518ca5081a03bc5e880d901b6065c5b78c4b001e328c01480c30922000a0cbc029001e328c061843c8007014433c86750bbe1ef4001806681df003c6518ca5081a00a4061807108a62ff402981711a89037e5b780a7806e003c651840d0bf600a665380df001e328c056802909aa3274229844b08be369c5fe8ca501c603640708ca1014e014c64c8bd11896021c2f386570f7a102413a84ef0bee325a014cca9193a03bc652800f1946103c06183df16de038c06c80e119322f446258555010e123c01440ef8896037e0078ca3193e0f6464e40878192087c63b400f81be03945e88b6f0636382c0438ca901ca02b405585db0cae003c0778ca51c9e329c2af84d504c2369c2a583a9194213bc20983e681df112c727400f81de065c650800f0b29065e07580e5010e32a407783b704c208c2007c0e91896104406180eb1932037c5e880e516de0c6c2f086150bb60144007827904ea326c64b8329032e051c20cc33d18590ca60758c99063603945b780df17a20a7c194441182ce058c652844f17f903be64f85db0bfa0c6c20c84110c6232842278bfd01de08e4616431b81ca2dbc06f8bd1006e03a47868453089e327c318831b1cde10662ed86611b5a327218dc0e501d23c342298e4e810f03945b780df17a200dc07480c3063632942e58e4f010e019c0b0c44f1e19021e2e58c9f08320c6c65280eb193209ec0728b6f00a2037c5e8807101d2312c06185db010e19b40b08c2c8b970c6c2cac44b19490c6e0758c9904f614740728b6f00a2037c5e8803700e203a462580c30836059c2e586650bbe0c6c727860301ca03a4248c4531e190c6e5b789df1e1a114c18d8c9e810f17742f485db01d632640728b6f00a2037c5e8803700e203a462580c309221f0464d8087049e0cf464b4491882a32842348d5088bf2dbc65183df193909b61368f0c8577126404c840708620aea1e6c1c907990776290859503b90ed609e845e809f0ed4248804e827704ec3b147098f9e009a382ccf919e20f6467344a59482269c6bc41d985920762180c4a5182509ae1358836858b0c0416246d18a3238ba1dfce8d1bb90e1e1df838688bf117c71e43bf877e2bc423987cf15a50efe0138af106a2206404c847315a604f41df8e01068e08f463f452b847a091c01345298b7e14aa291c23b04dd07fe0a081fe874f0adc1d342998a46267414c85288b7b0f44761819288470eb47398d4301090f3e4de89ed0542252a1d0c01f19a90e6e15b8026863736b41e78ce70996327215bc50d063616f416f8e2b0ae21f2472f824506da0adc27f842308510c6e195836d06360e7c1ce85bd06560b7c71585710f92397c122839b09fe1b4438483a08737108c1d0431b873616f41a582df1c56397c122831b03021c141d0c50d07fd0c6e1958c4306da33ec106831b0e922cb21cdc34b07420e6c36347498b7a0cac2b887c90da211521d0c4790b7a0cac1a585710f92397c122836d074216bc36884ff08460ffa368c58d08d60c7a2dece5f09fa171a0d0c1a1018113861108202858f1e5c4858ab7058e296c07f84e10f2e242c2de85c3893a009a2deca990f2e242c3e78b848a8b0f4459342c786f217043a442b38942170c1a78241122a3a8c15987730f021b442de82c70a891d2625b8bea89c32ae42cb85a90d862a8c4e981cf12ea138455c85970b521b0c34f868f1546274c0e789750ca62ac2270c749039213823a4c0991dcd1c8e7408aac8e2713ac44b458386be160a17cc23505be35d200dc01b05f11bf62d48d770b322aba37ccaad157614b455946a984ee10ca180c6a9060229ba135c831031609ac53946cf9d922cc226ccb2309b11aee35d86d70a261b3c3f287f68daf063400b46cf820e13a410087490a261f9434e83b719811aee29c823e83df06dc00881ee8d430d3c2508bbb0482170c10287730f020a64291468597ba2c941ed8bda8ccf014402b8b908cb7106c20c8cec8c7b3b44086856b0ee9108e211854e8c63327c20b8ca48c4b0a642bc4427877a115c21384888b1316942c442ad8a2e128415645ff8b4e1b242e982208983144427584c10c9a) (q (ReplayFast.packedGroup 6 0x1b0c36486c10d1e1a7c34b85d31a66001c01f88551d52126402888570a5a27f47458ccd099e31141828417076211745df40518406001c41e8d770d861a3c42780170d3e1b242e986c11a6600fc42a8ea90932173c42d80171aee1b0c427869f0d92174c3608d33000e00fc42a86bb022100fe41e803f10ae1f1428e8c0709ca216a01fc203199a311423c83e308ba11ac42840079aee1b0469986c30d3e1a3c00b820305be0d3c01f80071d52215437687d510ad00fe24c849b10aa1bb442b40078392092c1a7801705be35dc36486970d861a7c17e8203109e00fc1af83631aea08d46d8885b008e215c29689fd1a1a10cc0ad8006808f0d3c22d403f9aee1b0469985970406205c2eb885b0a5a116c42b403d8a7e13d401bc35f05f1006601b884d06c20064427403787e60b7c23885a50282208c02482f480330adc42e80190bc62152014c5990c021342010cad715ea11ec58c401380220432001c9eb007e10e2000c021194632740148003000221fc4058b6f007620842ed85dd0bfa185c38b83c3193e004c225888708a6329423e811717f900a600083df10162dba010c021000639045b78c9d007600a401b8c9f1c9e1c5c32f85e513be019c5e880cf1c2e326201bc41f1656376c0ac8f07034900a664e8e4116de000c0008c4b019a00a47278ca7083e111c340855f0ae632a464c827b089603bc652841b066a114c616881317f900860108c4b000239045b78c9d0052393c653841f0ade111a014c0cd0076000c03385db0bba17f430b87170786327c00984530d322ff2010ce410b6216bc010860b1655008620e81af1a9d000e0148c4b000200846518003034606947838c2e800705140148c4b0042328c023814f02b230b464e860b007a2f440238b6f006e03140108ca30002351c2238ca5083a000a023c0211c82328a01ec0291896055c0148c4b0002068c0218b6f00a200846518c9d0052312c0af817502f605e46168ca5193601cc70b8c9907f6033c13c8ca1075a104c2f98e728043011c01e8c9f00ae00840148c4b0002068c0d2815f02ea05ec0bc8379185a329464d807300c236cc706824b03663262030c03d193e00a46258001008e068c0ba8c2d00e605e464d815f1a9e069440e840b00ae00842188b6f08c203446d28267162e32642f88279195217d42a786651cf5011e010802902ae312a01ec021086200a4625800102ae01246f9803d076e369c21285a1034605d474881a5094e03fc668403d9bee3692010cc9d17a2032c000803d07b20f7c64f8b6f194e087c036822518ee008464c8253019209842f68ca90c7209ec154403d97a210c401e80470d062dbc01f80291896018472b85fb0bba17a423b817c808f00f45b78c9917a2098c2f586710cf209f4064843f0496093c63b8ca9192e06dc42c8293049232842778408807b2f4401e8021008e31dc653803f044a326406485eb0bde197433f843f1952098438b8c9e80c3103c2068ca9051a3292014c02916de011401ec00100d900a60c380611e1a114c0308c9d1c9e327c01d80cd0052177403440298c2e1c5a007c5e500d1000e2118ca08003029405480030b1e028c0008bd101b200f40a2800f04da0b5c024863c801f00045e880d916de037464c8087194a028c625800f194600a4061806b0106325a035c05102ce10345e985df00d5020e0008bd101b22dbc02880dd1932021c65280a31896059c0078ca3091e103400185910b1e030c0508339185a326c039837b197900f600080fd17a100060438ca50146312c0078ca3091e103401480c300e210f433b86750cf617a430a808303360214000803d006e1ef463b8b6f042e326414f80888107028c6258083015205140a380e28147020c0438ca513a230b40b68003015202ac056870f17a201c40708b6f006e039c64c800f1946021c652840d0052219413c827502c2326a041c08708b211b40078ca3010e3294206800301520cec64d833f05be05cc64b808317a2036406e80db16de326462580a3091e0dec30a826d0339020e0018083028a0cfc64b80750676326c13f8087194a05cc0538b6f008a049a053c00f1946021c652840d005200dc72e4083801e328c0438ca50052030c07e8bd100e2048462580e101ce2dbc64c8051006e037c0538c9f02e2114c5fe8199026230b411881970106326c24285e68333098c30641978676000a0b8c087014e327c652817108a62ff206fc121189603f45e8808701be3292090c0fd17a2003c6518087194a103401480c3091e32746a6817c81fb003c6518087194a000c06180a901b2037406d8b6f1932312c028848f032e03f464d839d06f609e40cd86110f3e3a3207ec0fd062604820cbc00f1946021c65280db1896123c06c80c317fa3c340cc86130bbe065a118c0030b22163c1278230810f0b04043844b193d021e64e80d9010e2f42160cc9d001e328c5b7844b193e00ec1ad42318142325a0cbcb6f005201aa0b0c339192d038e7788c2c8007000c0cb8c9f02c22f441188c9d010f003c65180e3193200a41608ca90aaa10fc16386770a6a17a404342c180ae003c651840b0636326c16083928637038462580e3193201c43e085e7010e329a160c3ab005211641608c2d08d227d465042c181c2312c01480c3028e20ca118c16117a2065c64f8b6f001e328c20580290186) (ReplayFast.packedGroup 6 0x64c0008b991996339c01d8b0d04ee00562ed85dd1b42185c0f980150789052e25085c6826304a4098808911b904c651484eb09ce0b1c5138a211aee1b8c36485d30261050606b840d077d04c640a848b143904a6094801d028104a60988a1f0252295455382c702822a942cb85a90d861b0434f8d33056e397c1fc8aa082831a4c544413185fa03c4552412986f22a4c23b89050b8212da090c9ef006e042c4f681111406279c3e4818c8217042c101803713de04840c689e7094237d408841218216080c01b8dd90221042e4f7810b13ce044401b83550a3628ec4f8410b82221bb44f4803702222c6c11a8c2313dd00de01b89e9022204a44de89f1024226ac1b0859f0222146c09389ed0262042c101413182221d7409881a90c4d04c601b89e9024e27b409089ab13e226f408882411b963afc28e829d0d662d5a090c9f10242080c09389ed0222146c01b89e90dda279c1a78a3b13dd04864f8812113de00dc4f48111070a175a094c6ed13cd049e4f78037024e27a201bc4c7137a27c44f784bb0d8234cc01b89ab16ae14740888017177604a201bc111098e27bc25d86cd0caa1b0c34f89f1137a00dc10181210bae147408882df1776279c2408c8c806f126c29684f5006e175a090c583022303bc4f740fd8b521b0c364862d0ba6017612a805d180d03be08889e90b3227c409089ed01de16a437180e10d861b241e7869f0ba604fc40a89e7086211e43ae81051ca6040471e89a713b214c422e81d081df03bc4f381210222189c15680fc81df04444f489f1024227b429280e101de0f3a090c131024104fe1cd818c82631d7409880270277041c08081150b8d04c63ac8129847e279a088cdb913ce08fc08b8111024f36e44f386bb024300743134117894e171a004c02f001104464f682030ae20f3c62389f081fb080c4f88597004e189c28b801d13da17fc6dc89e881df252c24b859913da03bc6468d61040503be06589ee81cf0d3c158852281c7038c0e682a104b60bcc6bd864f02960092071c1cd100a18ba06dc2b918860db4195839f073a1bbc06d815102ea068a070c5251499037e6388c6b07b62d6a068c4731129031600e81ea807b004400340198dde1702003c85d0032216c0038855018a044200cc11110ba1d6442a800781a2001c06886d7007a215c10184990032216c42f86ab039208aa00cc019107a0d5442f80d10406146c51d40198496006442f40d190be214c379847708e620ac0308850819b208c0288762800f217c003885c807b080c24c885d0dae360c36186c10d3e34cc42f80190a5a00f201fc2351cbd006642e8019109e0634385885d0032032c427401990ba00fc6bb86c11a6620f400c885108e6214a00cc597003a015c00c8ba081970adc0c640c9869e273a062c5ad0d92174c28b86f31b72041442b82210986080c0f48101134e0c1c404853081530b7c0f240a78b3a1b7a045c4a30985007600880a905be022c750838f0b6200742898769014e007c024829108d21012054c011011616fc0538049008a01346c7832f0ade0a52053cea1071e007438485131d2a022c2df85b1003a04b4750848707e60fbc43a878118ce169460b409799ae32d460e8c711a0e07d45d7408b812e0074053808b045201340f740a78152007405380970a263bac34a85468153144c7758768814f029c75a8bff0981029e289801d012e076c27580a909d6290404b81e91d62144c750878109820504238834907d60614164862503b1025e68880970116029a05ac44f08d5022e28983f31d421d8c629850303fe04fc29e853b12be022a053c0a70a263a8405a82b507fe0b744af40b5803a144c01380a7016a3a842bc858105ba257c14b822d1b66101205ac0a70a260ffc05380970abe15cc2748ea1003a1c242898eeb0ed216d416e847112be0cd4198829b03f23b4425883dc814f025c2898eeb1c9602d405382e503fa35a42c940b5889a04b2053c5131dd604b42da83eb00fe029c24384e90a2607641648540814f30942898eeb025a0fbc1f5807f07c6392c61d859305be02d46128017070e11e41f783eb00fe0f8c289857707f60e2c05340b5802e11e42b08387014f005c5f881a5065e029c670893d04062a0c57b8c931495029e55d80a70659025e04b83f307de03146ed833309d202d42c98e9d096102d604b83f30a26113405a40c5803a025c1f9851301520fac0628577038a070c6db40c5803a025c1f98513016a02a4121807d090e257a05aceeb025902a612482890c51025e28985b5066e11c200ec011069e024400e8ea101520b7404b82c30c6e11c40a0892301323b42053ca8515fe063c4a240978a2610840534091803a3a84054809708e2050416e8513047a08ec01a895f0d5900761a785130b6a0af400e83ef00fe144c491834f04e62e9404b823d0069007605383ef07d611a403f834f005e0074173854903020d1c397823b012210aa053ceb5014e11aa054c34f05ba144c20184450a46257a053c1a9002204b2051c5210a360aea044c1291ce1021e16f8c430282289428b81ed012e1bba041c49d0e1101ae671820280cf0adc101405780ae09343b88a0b13da02d4030c13b099a041c08a4057849a282c6bb86c30d3e1a3c10185c313ee194c0134051809203dc0a9810c807f0de4003c01705fa080c42785971aee)))) (q (q (ReplayFast.packedGroup 6 0x20b415782391d0e16840dc80a681530d3c02d80550b82053c19e86a680ab0af408085150212054c083834f00da015411c809182ae04b202ac51502a60d3c139806d04de04bc0098d3f049609040bc833d020e040403d8035029e054c07d833f1ada2c4c00080551c3215741784055802e05e42a9809100aa304463183030169015600b81790df20154630821f0d020b3202ac05502f2154c0b280b5180633746058303043e1a0403b8415015102d650c886b032a28f2048c055180a2f6466d8cc318b2337c0b18071018e09dc20a863480db374c139401f806a1e046de4013805a007c009801905be04dc2d28ecf03723094373402d803e006416f81371d9e00446b4401f80260784100801f0b4a0b7c08e83250a3616241c18013069e34dc73481370b8200b412f809115f100b607b8d52803f0d3c28d82df0e62379403c856d1119004e28d8013069e01242da8b6501b61702009c01905be04dc2d28ecf005a004c0df8672802700b416f8ecf069e01b400c81370026007c258845b05be3b3c09b801909620f54269834f04e200d407b80b507fe112c74840b5900208b200fc01305be3b3c01684ab0fc1004e00f85a505be0c947678a47005a0d3c00c813708ae06142da83830b8202d40178e9d1dc22e9414581b5002502d622d84b081532d6431a827704f63002016c2df0b4a15ec008816a803f0b7c7678145003e04741a78271003204dc0168e15074204346b480491dc208ec1a78273023e09c409b85a50b6a113c0548ef1063e3b742e0831706420b0a054c46d067a309a016c2df1d9e047400c81370b4a0c446e080a91aea02d474e84530af630942bf80c5005a13720a2c1070dce026408e8019026e0d3c77085c709b208f4612401f803e2d0c3738b79083a15cc58a401f826e007c3dd811d0025007e08e82df0b4a0d3c227846b0af6007c086864b061e385200fc5a505be11ac2bd846d0b26006409b834f003e01242588ee104e60cf41118c2680330d3c0f180191dfa0cac68885c0803314641a781e3028a193477e80490031051616f8ecf09460d3c28c81e304e2186408e8e370b1201b477e8145041a35e20a2c1e3046613ac1b685c0826f004409b859105c20b8c0a2817c83030e742e0417d8a1e055c282807d006a05ae3738ed082af01fc19141458a1e01340248ee280db010c1a6806c826f16940088ecf095a143c1a787351c86090407b805111a63b82031c0630711046e1b783428227004402b409d80220542042ced1022500ee00881208037006c414883f031e211200dc16b06b222c2007cea90405000e0078d251a26000c68e844b08a200ec5e080430036202c0228407080202b467e850d1b4e0edc1078e9101ee136a01dcd13001e34940018d1d08a63084029844b007a048c63a8cfd0076101c5f484011b1e146c286851700e20edc21282c71d2204a40a78dc70ad233640088c9504a615944b988b3023625da01dc3911b4a055c69b83990349000e1d5800313d62fa433180430c2e2f0401d83c2801f344c01e8e41178200ec04e8d1d0e2e021432f80c3001d02767208bc108a6112c610812318ea33f41d783910a26376c2df8daf02f2069409b8157080a369c29c8d58810b00ec38b86590cba19842f58dad0796027420b8d231a4e0fec2278be91842021409181451be631d20bdc139040a045428687730d7214020bcc011065d05d62cd8e1e82e300740a0ced1018a044c76a8e94807b05c41638141110600f43898128807b22140b88175007a221c0e482c70282220c0e78907108105d60088ec9000d05c601e88850aa605c409488871aee1b3432a81cf1082218c76481c9110a050444180cb05be18ac43641718282220c250817102e707247294171896622145e680148283050401e416d8392036a0a0c14102da0b1c3ac814109de221409488871aee126436b86ab1b461b240e4884106ba145415e845b0d3614b4440416d910a221c6bb86c90d82174c69981dd10fd050644286fb0dee20bc0b682c7110e046e6bb8521188e1b2423b85d7023609e42e981410aad05b6417801d0d19000e1ec800282c334442de415f856e0f5a0adc51b06ed056625781fa82a3015c50440cf8a86362a053c5a1077101a603e83948083166c1b085d0802b04a4098814b05d2145c0a884a3002a13ac3ac8d110c9a0314501804104ca1012020ce970a2e3a4c7284015825204c40a58151093e145c16383150326056426280a7002a084c1088b9919ce322c067804100d2177430b83c507560eb46788da719e90056094849f002a056c113800119161aa46c0804317c5056e5b58bab16fa1aa4020861d0c2e0f141d583ad1762369c5da4015819e00546588c7d008201a42ee8617078a0eac1d68cb71b4e32e200ac27702b6323c01d80151619056e01c83c90d51029e094849f092a056c1958223044e334c6448b8d0082156435786b10d6e1a7c36286910caa1bf43df8abb14ba2acc1c380a7110a13cc1f0836506c60a945b1415b8b1a332c106831d06ae0d7c05386fd0bae1b343c18a5e814f2aec52e80a7070d056624f814b03260c540f184bd02b233f410a8cd882b3064c18a82c719fa0cac10d820702b21bf46898bc119761b0c01d8b0d04ee35ec2ed81ab1cf9056652e82a112ed054609485170c12130c25f84e704320874105821f062a) (q (ReplayFast.packedGroup 6 0x41c316807100ea00c202cc05500921fca018c03109e21ccc23a870c80631f2c23a871c801701bc6bd808d00aa002c01883f1095a0ef422881f6801735ec0438eef00de0154046807b048e00d4168800b013e01cc03b810101ee03d4179809b1b4a36cc3a980c118520c245a38c3502460162060c05509fa394c07c85a5018d026e0378055048e00d407b805b06f201cc0388bc7178a13f42e3817880f70b442c3805500de026c03d874701ee045401a8e530182031a04dc05500de01cc03b80751866384407b811480f7015403783ed07a2031c0608035020203dc04d8d89069202ac03d40c7803e08fc3c340c1803e0154037802f0b6612bc0e3830703e21c7c28e802881231c7423b87e6811b0b3c177408780b61b3432a8d7b00aa01bc12082050a6601b60e482f280ab015400f806d10e23892036c06d010e207a036c8250aa6007c02d837900e201d46bb86c30c5a095c39f851b0fe2170423b8e4b0e41015600f805b06f201b440188251aee1b0c316808d01221cfc24e8054811b01b4043c01d018101b600f8871003e016c1bc801700da12542e3406d80ee01d427c406b9aee203a033cd830e3d016e063806d0d861a7c02d80671e0e007c40380cb16f5019e00886c30d3e35ec316806716421dbc35e878e80cf0adc3e4881f00ce1d0403787f5010e01aa033c07700e201d427c825909360724761871e80b701b403386c3011a016c00f818d01b2200c03787e7035211cc3e540d9811a1b0c02d855300de004406c82b30405036606c808d0d86016c3618d7b01da03743c640ed8aa601bc15940dd82e62d9a06cc08d00221b0c02d83550d8234cc2c884a1093e209438f86e506be0d0c02886a280b7007c0c6869f00ee01d427b880f0ffe127402d408d803e0634361869f00ee01d404684f7101e1a7c03a81bb0e3e145c07f87371af618b405480d90e5502a6038807504b102363618d7b011a1e340088268811b007c0c6808d0e7a02a439984730e7103665b387288153020c74d408d8152004404640a98d8618b403a807104b2072400f818d1af60f4435e8786811b007c0c686c30c5a01c403a876108920f42033c01f0d861a7c036808d1c4a02a46d1801100cd030629387f0815301b4361868f011a1a7c71280a90182007c15b820302da3b22060c2d7064e072472c84b90e3e125473340a9803e032c39f408d8d860234054808d056e030439f87f1056e01bc23980870fa503160f180da8183092c05ac32b02bd02a634f801f00ea308c71a87670e3d023615b88030182203a036c06d011a1e9c05a872d003e01c403a8da30f4202a4361862d04b20724761871f18460f443d240a981520b7c00f85a90b320bfc38f40c1803e01dc03a86691aed02d600980a980da1df400f801700e201d405a872d01521e8425081750c5e05cc12c40b5803e005c03780b50d421e8205ac23f003d023600f80c1018a0f343d0823f00121cb405a871500de0232062c7a5018e1b0c34f8e2501b1030606087a5018a03663d080b50b861c52063c5ad003d0316754868b1c4903063cf80b50e2a007c06087a1047e002439682df076a26743d4879906be1c62060c0b50eb21c5205ac01d08ea1e62054c07100ea2e3a053c011024d015639084770fe1007e00f80550e49007e3fc806f014e1d1423987dd0132380409e81070202007a053c24b0ff2009c23987cf0fb9025e09e81d506a2041c78a8b28812301c403a881f04ae1e9203dc06f01820bf403980750e8e30c438780d901ba0c3c186862080db00443a5406b88e61f5a02dc4770e4d015623b87f880670b6414c40099b4600cc004824b00220484239870913c900ce00480331b46004446c4009802201540048033019635dc361868f039e165c035800f040612d42e78f0711a90156004824b027d014e0ee8202801300cc00481cf1aee1b2436685d30caa004446381210c4e294400e88d48013092c0138009095a171c11f40098046092c013823f020e002463f403d96ea257a01dc50d07fe101c04a81568067368c23b803a805716fc2848d3c804311dc388400d80fa01fc05880b31c45000e001834f020e0404084800d0a521d64015801f0066345c5a186e7034e0242006c0030a36345c23f80990019000e001807b020e040414780131b6e01ec0838101051e168407d813d026a1e041e984268007000c02d8055029e054c083801301f601ec125819300da008401e8a0719fa303c5f08cc918c2339467b805302c609ec17b403d8042000c02d8055029e004c07d8097007900860018055029e054c1a780211d7e34dc19e8180812f01ec02a806d00061eba036c3e909d900f60c9886100790086075851b0cd5000e009817905723afc009817902a61a8c15c805b00aa053c08080fb00f60d3c11a833d074616bc377806d1246081c10d821d027a04d419f823b00421b9c1dd80030af500860a980ad00aa00363358b428007137c0c980c10912030c076843108a216ac1f1800d000603c43918aba801b025c5d180df177a059405382370d861b2434f85d3001a3b94657400d882e0a0c00684c9099613e42ab8020814f064c58882fb06e232ec0fa8bc080b7015408481530202041c03d834f0a1e016c08a85c1014e0e5c036817c814f040403d8107022a0d3c02d850f00aa054c00980fb0b8202a435f85051dc2) (ReplayFast.packedGroup 6 0x11c55f4061813e2b1476b85a90022027c0908ac500c2128472981c90d8635ec5b385c71455018655e8061001225ec120834f1699027e37f80a7013e0182053c06b0e26004403580a70a22280c0a040bf940614440b840a78102005c04fc4770176002400988b480d701ac48d806b08ee2b12035c0810022170403580a7017e019c04f86050ed6038c05d40bf81021d92053c0111196244c6d18e31116901ae04085c10da21d0c2d686cd0caa1b242e9808100d623c40bf891080d711dc2d686cd0caa2984561806b0049027e4a4800913b5020604f82b70101027e00886270dfe016404080130ed6027c0e780ba813f1bfc02c859700222ea40e4808481031bfc008808102de189a040c8df08ee28aa030c0bf18aa2af2027c2fd017e1764008804f0d8634c2027c06105fa02fc4fd804f002e35ec5b381c90321013e17e80bf00c224c40408475009d02062cd82fd017e005c0308931132e00742868b0b054216a45768ad50d8610c428e862d08ea013c1f98503080608d4040825680c30bf400b80bf0b36018400885a90d821b346998075119e11d40d889da80c30bf405f83610b36005c2d48d870d821b34699865500c235f423d81b1122501861b08b2f02de029c573405d86be10c4214405381d21d3200ac061025200540088053093a0e02029c0610252005424e80d502de005400988dc802b018402982fd002a004402e80270701014e02e80610252035400b80ff0262166c2d486c30d921b046bd85d31a66027c3ac82c702de042c02989d6813f1af41c0406181aa01742d686c90ba61b0c00880db058e027c28d806103be1b3c54b81c908ee02dc484409f8b5a1b0469986c90ba612cc0048973013e07744b640db81aa002402e80db004e18ca06dc0d500ba16b436180110d9e072406d8a9708ee36fc48440db8d3e1a3c32980db003a240a06dc47708e6007448040618b5a1b0c34f868f153a2ad423b8653121d017606a805d0252036c163801101c23b240e480ed0b820b1c09480090b5a1b242e9850d111a1b1c07780f100c20d7476040f1869e18ca077c979153a02dc38040ed819604a2070c74f13ae042c1c0847300c2272206dc05d0252035411f805d01aa036c07080d5002204a41c08ec90392241c31940e181aa017406d80d502521aec2d686c11a66142406582df0f9e008c01e835f06ea0dcc4af8531125e01a465f897912da25c459c896a807b0d441a18341085204d401e40db801204a202ec0d50966004406d82fd01da01741638759002a0e0202ec5ad0d92174c361862d01de0f440e4805d01c103be25080871ca503b606d82fd0966005400884a11bea251a070c2b71371036e38980da81bb0f1c03a40db858e004425084b30262036c3618d7b1ca607245b3810b08e636e422a89c881b703542598d31026103667298101134d035654d890d01aa0b1c06c81291576036c02d8ab281b7036c54d40d99536036455980db8f9e2a4206cc4ef0b85035654d801d152101f603e807f1c21034e1728d0880ab1c0c02a8bcf17ad021628b80851ca5034628587fd112d031e00e86e9025901de090847708e6234438489dc80eb2d5c2be841b06c20b4432a864503820df41bf8b671abe034c0b380768053149424b82fd0b5a00a437180e1191a175c36486a90d2e174c30f83e1102a102c06b807481830d4414240a992d2264c6b788c280e7059420780d506d60e94039409f825200244bc409b8e7600243f440918a2e101a043c1c9010618bc2858dfb1b46024411a82590102026c218852f134e021c201409b83d2076c0e480830d62155c28e85670a5e055a048c1c901061ac46fd8da31666347c28e85570862021c29789a6810f142c17e83b71676087410f86d50029020e1658e848017002c241407b801627fa03bc00b0f1501d600585c880e7002c2fc4071987230dc1ed8b408037006c004868680df37241c3406b80d6062c0c48a6080d721bc0c7888880cf27844c18da315990166570804f80b224a4027898700d62b7c0338ad1158e01940e485ad179a1b243668a350ba619541cd8a5114d501ae033875915a1019e0278da3130d013e0278ad1158e1274033404f958e3b240358a6b039224a45bc829d057a013c56f406b9d92072406d818c80cf11dc48e40658a8a046472940598022279202ac703170e09446414021804221e402a8d6b06a501561a980591136015445488ab114a016e051802680b301542e1835280ab004444a8473019a222a010c02101a2222a010c01d0022001c010889b1152015441c80e310960d3c1bc8cee80ab0d4400e83790b821f3c69b80268043020c1a9401f86960a42005c01f1b3a00440108055026e002c0e4802100aa016c1bc81908017002c6bd801f1aee16a46968776804300440328021001618b402a801f00b2019c6c185a90e3e166c25385c70e55019e02d807100ea095c3b781cd100d0166316805880cb18b402a84a11ca6072400880598152002c6bd801f1a5e1ca2010c00b003e019c02c801f00420024272809080b31d64005801f00d6007c6c186bb0e3d008639c84770e19002e0088059001618b402d807100ea1ca412b876f0e52007c077800900421d643b040598016015402d8379002200dc01083b507f9002e6bd806d001500c628683ed00ca13fa005c055010e002c1e8805907e6))) (q (ReplayFast.packedGroup 6 0x51c75c865b000a1ad2023c02b011200f402384e7009f38ec08280310a2e01ba023c5c30055010601581d700560f440158ec308c6169c3608d330a2e022c3f0803d1ca616342c8801700220054020815102de29245228a4f199a0d2c16d847908ad01060208ec3008e1b8423b87ea808f011c10140419d86118c2d386c90ba6064c28b808b002e01042ab404782de26c2020c4310e0a101c1c1804900a2270a01ec02b09d63c1c44b8016805708fc0158011007a284c0b789be807b00ac02080471022013c00b803d15d5011e020802b002205bc01b858b16d901060158017146e238c51b8789007b025c01e402b805601040b7818d078101060c68041005605bc51b870911c5010615c818d049600ac1bc8041146e2bac3f18f0715ce01ec5e68e4d15c9010601e851b00a60d5415c807900820634097804680a701040c686d2808f005423b892d086e1f440d4892a808300ac15c851b01322de40e48041008e11cc2718032808f0ae4125818d06f228dc3f1812f19022b9c03d8ae4808306345e68a428057063407f89ad0b36005401589f70b4e1b242e989fb021610dc3e88be70aae080c4f9851d167e1e72015c0ff031a04bc090802b08ee009c467402b805623ba01ec4730067016402380330eb2010455e80470066014c02d803d0eb201045318d9114590106029823f007b023401e84ef00d500f6020806500d6014c019804706a2002402d896112f60b7c591803d1d110196023803306a22c8c3ac813b1595017e2568c7e807b0d7c01e4041808e00cc1ae801110860b7c06386e68067011c02f849d00ca017c02980330b5a1b0c34f868f008e004410180410882276a032c04700be014c01985ad0d861a7c347806515ae194c566406580a6011c02f80330b5a1b242e9806515963b240e480b680cb014c2d6804700be016436485d3155210c45a1405f806601aa020c00f13b500ce0298011008200cc03380330fb2011c02f803300822b3411f80528067014c019823f008e016c029803300da368c03289610f36017a032c053006601b46d180591aee1b0469986cd01ba01944aa8029022e25fa032c05300b235dc36485d300ca02dc023406d80a601646bb86c11a66004402d89bb00da02044d48465078e147403a408180b201b4008875500be011a036c05b002226ec0298d770d9a195436485d312920a840f380f313ba045c4d4403380b201043e68053008e35dc36086cd1a6601b402f803280db014c6bb86cd0caa1b242e9805b14c625f415081e701e62b2408b8a2c80cb0724029804100b601940368ec914c501b60298041008e2f3476487cd145a16b404186c30c5e19446bd82ed059e0d4402f897d04aa398c48b40658392014c020801100b6276c4dd8755191a2774253850d00ca16b4364806d03c2056c34e406d8ba6276c049894880cb014c11f8a2d179a276a020c01100b6014c023849d0082299c4dd8961010207240438bcd141d0106023806500a601042d686c31af6004403689e0808302040e48053008201642cb80fd0942011c24e85c712a902060328046808301640298011008227845e681c907a10106029804100a60d845978047093a0044150894912fe1f0c7614075960a2772019c04706ba28b402d8a6300b200cc1e3807513b5016e040805b011b000c023405b80b6014c03580cb159201646bb86c90ba62af40468acd0dc6122c40a408d80d600ac0234081810201ac0298571031a016c0408acb145a1f1c02c8379049601ec0978acc80f735dc3608d330d92174c2cb8817188e2aa45fc836906ce01ea040c0530ae2063402d801113b601646bb86c31af60234433406b804e011a02dc053008e0044035875913c2016c02c406b80a6011c02c8d770d8635ec036806480b700540088121086e2f9c6dc89dc80a70164023805b15ba144c6b587df0eb22b3c0298843130a00444f181cd00d60b7c01e837506e6257c298892f005f1e8c01785a280d7278c53480811589014e023805900b62b743ac8acf00d61f7c56c80271726009c289809901ce2d0c2ba844312be2de475f8135039208d468b810300a635042968af3076604b41c385911981020651986a505a2343c246855080b7016c56780810b86011a040c04700b62b3c25080310fbe06f425085170aa601be78983f101b1016e02d806b0b5e011c2a9806f130a02645a18c8101d619aa037c08100dd016e023805900b62b62040c0111bbe278a037c6af0102011c02c87df016e2614013806f0a56091404a851d0a4a074c1c380cf1c36027c21883fb1a5629a405187ed1ace04e4083803481470d440cf8b54813f01ac2d787df008e0aac6c287fb10f60d7c1b78a33002229a430389e2812b01ac2d787df008e155c603843114d20aac6c283ff012a0fc41f6836f018101be03585af00b21f7c023820500de155c603843114d20aac6c283ff012a0fb4383406f8a3a14940374081809a01ac2d7804706a21b6435784b300b21f7c0408985004e07bc10280c10f020d7c1a386e502720e1c416851d0b76301c2cf8a690ae228ca040c06b0b5e01643ef80470132028c56c82411902081414e87810ab2390c28e82be80d712dc02340618bd6183413e814d02d204ca023c09f158a018402c8081002e2b0400885ad0d861b04699869f0d1e01ac05f8abd00123aa44bd80c90392) (q (ReplayFast.packedGroup 6 0xb40ae801907f6023c1a880d300160b9c01d40198006009c0158351001a00b4779815d011e000c0068027001616443c08cc11e2500360118507001a009a00ac01500fe029405780b101661ecc00f40158006009c015801500320072015c35116ea0d1c1a285911bd100560018027002a0d44069802b1de61e0401a8347006e007427e844d01f100ae0018027005600b60cf81a0802b005400e402b86a22e04009801d01a6041c00a87a2803f004c00f4021817a02b4059842c803f11bc019401d88e200ca00cc3f5006500561fb8032802704f4019400b8696046a004c07d060d001e090800708f211ec71f8032800f05440908015086e3bdc02084a708e600cc63c87630b420282002c01f008a004c0168e9b000a00242908553002a1164008803f003a002c0038019008e36e4195819319cd0066009802d08b200540048e9b000a1484008803f0016001c00c803d0b4a02e41d3803880171484168859f0d7a190431d85d31a66191c21a8aa90ab216ec2dc830b086e10ec13c83690015007601680131d36001400485210a2e0054174801d05d60bbc167858505fe010401086dd0b7211e4235846d07c60144378882680431a5c2e983e107b22aa200eced1005a004c15180211d36001400480150c82190c2e985d5155210c421b83df07b202446b2802b0256010c0288e910292112c5a24013801200b4000801d008a004401f80cd000a012401e851b00260d3c003855b0c821af2024c02d00220334002803f136a0002003c01b08ee001a004c01708ee002200fc01d00590006000801e8043000401040478002018a022c001030501060008386807f000446b403d80020c6201cc0010b6d00b600086fe80570004493402980022642012c00115f5006e0008a3c802f000457f400f80022832004c0011289001e00088ea800b001c0018004800f000431140058002009c3114001800e000468880050011000600280010013001c015800e800300042d686c31af6001c28884eb0ea219340e4802b0036004471d8db9094a1f8400a856b0b4a04740d2820901be0bcc46640078056006c00880170b5a1b0c3648d7b0ba6001c0e482f3001200cc74d8028800f005c7298db91c7600ac00d80390f6a01240488431000e09ac41d8be70589001e00b8db91af238ec72980390f6a0124012802b005a0f4400880850546024458a8517088e02ac37a80550422163400082df007a0c940878045163e030c00d81a501161f840b080150b5a1b2c2ea86c31af60bf43248bc9024a0a040038d9505e500f600b8e3b1ca600e43da8049004a00ac01683d1002202141518091162a145c22380ab0dea0154218858d003636e400085ad0d9a1954365868906be0c3c76584791b0e20ec1bf849314ed00e600b8e530b1a00ac01683d10022021400d8db9000216b436686550d8234cc2548bff06be11e46c3883b06fe22447044025802e00040a5802d002e16b43608d330d92174c361869f1af600ac0088517004a0bcc0e48085007a00e41808221134500e60158017005a00442d686c31af6009417981c9010a116417782d505a636e436585d50c1e006c0028965108e00e445d403d8056005c01680110b5a1b0c6bd802505e60724042845905de0b5416986cb0baa183c00d800512ce22f44248039831204ac092803902aa0182012c0171b72145c01685ad0d92174c008805709c2253200bc01500360014016802b002e23d445c892d02ee247a00bc01b000a11d4019802514b2001400b847715cd0096016800508ee262200bc0010b5a1b3432a86c90ba600141508d2b004a10c40c48d63007a203400b403d800a311c44c40299b72145c0168011005100b6015802d000100de31f8032805700042d28107020200dc28687e5005500de001802680570b7c0fb402980ae080c11080768037006c000832b018a057a00dc02b002602d4000401785fa16b436486cd0ba619546038d2b004a245c1438072801f007405d400988e600da002c23f002600240c687c9001206342b88005001206342d686c3002e003c4d1869f0b9a00fc6864017801e002400280cb133d00160078009031a12cc01480170ae2001200bc009001e06342d686c90ba600a400b801b0aae15c430d40178012003c0c685ad0d861a3c1bc84b3098e396400b80048037003c004818d003615c44c540298196002200dc4370029003e004818d0b5a1b0c6ef800f0036004415b82030a42147c2b88a00803716b43618ddf0225003e2d686c31bbe02740048011031a16b436485d30ab2155c06b86c31bbe1a7c3478379056e080c6cd800e8013002400d803d00521daa01ec4b3047e006c01e809b0022044476481c902b2017c2e3403d88e600cc014c0110199006e01380091882009c004876b096600440a18015003a1c6c00d823f0b5a1b3432a86cb0baa1b0c34782df1d9a049409585c7021e0f7c6b487d1040237341af80a8803f072c00180270f9e2f2a00bc5ad0d92174c6118eb717de06b406b82a6800b26644cf899500522682000c001008200ac0218e8301ca0242000c047008200f4008802b000201341d08d5b021a03dc00b81e3003d00067688e3b0a2e00542508897043a07a40f18db901a2082c4d38e950fc21bac00080f901ee03d41f686d50cce09dc038804b0cd61a1459580ab018611341968bf50a9e) (ReplayFast.packedGroup 3 0xa00040018759003a009a000c001096e3a642e08003001a009c08380070ac60054298802e800f041c1f2400180060e6c01380111ad63a640058139020e08bc004851d0002001c007400180063a640068013004e006400081cd100a11cc35886db002e009400d859f0aae01742dd401d9b72013a00cc003005212dc2d78473002500561a8892f0a621e8c034817b01a5004e00980148017000c0138351001a002c00c8ef302020454018401980060d442da8019017a310c013838d068609742c78591004213fc21784568033000c762400b8006009c0158351001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24435 : (runProg 6 (evenMask 217) (s24435,get4 s24435 0) p24435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h98 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u100 := (R u108 (R u107 (R u106 Z2270 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2272 106) 107) 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u74 := (R (R (R u106 (R (R Z2187 u98 98) u105 105) 106) u110 110) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s24435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4672 u112 112) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R Z5411 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z7226,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,Z3425⟩,⟨⟨Z247,(R (R Z4844 u76 76) u100 100),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5646 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2417,Z7505,Z2417,Z2417⟩,Z3703⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4994 u100 100),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1355,(R Z5855 u124 124),Z1355,Z1355⟩,⟨(R Z2767 u125 125),(R Z7771 u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u71 Z746 71),Z5288,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6819 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2930,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4714 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),(R Z5449 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2012 71),(R Z7292 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3505⟩,⟨⟨(R u7 Z310 7),(R (R Z4897 u76 76) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1197,(R Z5694 u100 100),Z1197,Z1197⟩,⟨(R u121 Z2538 121),(R Z7591 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩,⟨⟨(R Z540 u76 76),(R Z5037 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,Z6719,Z1391,Z1391⟩,⟨Z2827,Z7841,Z2827,Z2827⟩,Z4107⟩,⟨⟨Z798,(R Z5309 u127 127),Z798,Z798⟩,⟨Z1655,Z6853,Z1655,Z1655⟩,(R u121 (R u107 Z3058 107) 121),Z4447⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4772 u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1058 93),(R Z5497 u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2054 u38 38),Z7398,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3568⟩,⟨⟨(R u71 Z333 71),(R Z4935 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1223,(R Z5819 u112 112),Z1223,Z1223⟩,⟨(R Z2608 u122 122),(R Z7671 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3858⟩,⟨⟨(R u93 Z644 93),(R Z5054 u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6769 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2858,Z4243⟩,⟨⟨(R u65 Z853 65),Z5347,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1728,(R Z6883 u52 52),Z1728,Z1728⟩,(R (R (R Z3315 u112 112) u124 124) u127 127),(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4800 u76 76),Z141,Z141⟩,⟨Z1109,(R Z5625 u112 112),Z1109,Z1109⟩,⟨(R u46 Z2300 46),(R (R Z7451 u28 28) u52 52),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3642⟩,⟨⟨(R u71 Z365 71),(R Z4959 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R (R Z5837 u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2664,(R (R Z7741 u28 28) u98 98),Z2664,Z2664⟩,(R Z3895 u76 76)⟩,⟨⟨(R u7 Z707 7),Z5239,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1560,Z6794,Z1560,Z1560⟩,Z2911,Z4291⟩,⟨⟨(R u84 Z902 84),Z5394,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6999 u28 28) u52 52),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3355,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4686 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z999 84),(R Z5415 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1981 7),(R Z7250 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3437⟩,⟨⟨(R Z271 u38 38),(R (R Z4876 u76 76) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1158 71),(R Z5681 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7521,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3762⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4998 u100 100),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R Z1364 u28 28),(R Z5860 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2800 126),(R Z7796 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z770,(R Z5292 u112 112),Z770,Z770⟩,⟨Z1639,Z6834,Z1639,Z1639⟩,(R u57 Z2947 57),Z4348⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4734 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R (R Z5453 u100 100) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),Z7301,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3524⟩,⟨⟨(R u71 Z320 71),(R (R Z4901 u76 76) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1205 u20 20),(R Z5698 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2547 121),(R Z7596 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3824⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5041 u112 112) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z6729 u52 52),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2833,Z4191⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5319,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1659,(R (R Z6861 u52 52) u98 98),Z1659,Z1659⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4780 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1072,Z5503,Z1072,Z1072⟩,⟨(R (R Z2105 u42 42) u43 43),Z7411,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3579⟩,⟨⟨(R u7 Z337 7),(R Z4940 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),Z5823,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2629,(R (R Z7695 u28 28) u52 52),Z2629,Z2629⟩,Z3862⟩,⟨⟨(R u46 Z656 46),Z5200,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6774,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2873 u127 127),Z4254⟩,⟨⟨Z864,(R Z5355 u100 100),Z864,Z864⟩,⟨Z1771,Z6933,Z1771,Z1771⟩,Z3323,Z4626⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4810 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1123,(R Z5630 u124 124),Z1123,Z1123⟩,⟨Z2336,(R Z7463 u98 98),Z2336,Z2336⟩,Z3651⟩,⟨⟨(R u71 Z369 71),Z4963,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R (R Z5841 u112 112) u124 124),Z1288,Z1288⟩,⟨(R u84 Z2699 84),(R Z7748 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3955⟩,⟨⟨(R u7 Z716 7),(R Z5246 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1572,Z6801,Z1572,Z1572⟩,Z2916,Z4299⟩,⟨⟨(R u84 Z906 84),(R Z5398 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1898 102),(R Z7036 u52 52),(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3373,(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4692 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1005 84),(R Z5436 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1990 7),(R Z7256 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3469⟩,⟨⟨(R u102 Z289 102),(R (R Z4885 u76 76) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1169 71),(R (R Z5685 u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2469 46),Z7547,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3778⟩,⟨⟨Z496,(R Z5029 u112 112),Z496,Z496⟩,⟨Z1375,(R Z5864 u124 124),Z1375,Z1375⟩,⟨(R u126 Z2809 126),(R (R Z7815 u52 52) u98 98),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4059⟩,⟨⟨Z775,(R (R Z5296 u112 112) u124 124),Z775,Z775⟩,⟨Z1644,(R Z6841 u28 28),Z1644,Z1644⟩,(R u121 Z2962 121),(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4745 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1021 84),Z5485,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2030,(R Z7333 u28 28),Z2030,Z2030⟩,Z3531⟩,⟨⟨(R u71 Z325 71),Z4924,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R Z5702 u100 100),Z1212,Z1212⟩,⟨Z2556,(R Z7611 u98 98),Z2556,Z2556⟩,Z3828⟩,⟨⟨Z621,(R Z5046 u127 127),Z621,Z621⟩,⟨(R u93 Z1476 93),(R Z6754 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2842,Z4222⟩,⟨⟨(R u1 Z825 1),Z5323,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z6868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3203 126),(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4791 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5508 u124 124) u127 127),Z1082,Z1082⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7424 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3616⟩,⟨⟨(R u7 Z341 7),Z4947,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5827 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2635 u52 52),(R (R Z7710 u52 52) u98 98),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868⟩,⟨⟨Z680,Z5209,Z680,Z680⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6784,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R Z2877 u127 127),Z4282⟩,⟨⟨(R Z886 u20 20),(R Z5359 u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1791 u43 43),(R Z6961 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3333,Z4634⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z5634 u112 112),Z1127,Z1127⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7472 u52 52),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3665⟩,⟨⟨(R u1 Z401 1),Z4983,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5845 u112 112) u124 124),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2735,(R Z7753 u28 28),Z2735,Z2735⟩,(R Z3986 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5253 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1582 93),(R Z6810 u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2922,Z4304⟩,⟨⟨Z917,(R (R Z5402 u112 112) u127 127),Z917,Z917⟩,⟨(R u102 Z1903 102),(R Z7194 u98 98),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3382,(R Z4659 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4704 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1009 84),(R Z5441 u124 124),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1996 7),(R Z7271 u98 98),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3491⟩,⟨⟨(R u102 Z293 102),(R Z4890 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1175 71),(R (R Z5690 u100 100) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2512 57),(R Z7578 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨(R Z518 u43 43),Z5033,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1387,(R Z5870 u127 127),Z1387,Z1387⟩,⟨(R u126 Z2816 126),(R Z7825 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4094 u112 112)⟩,⟨⟨Z780,Z5303,Z780,Z780⟩,⟨Z1651,(R Z6847 u28 28),Z1651,Z1651⟩,(R u57 Z3020 57),Z4439⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4749 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5490 u112 112),Z1046,Z1046⟩,⟨Z2048,(R Z7355 u28 28),Z2048,Z2048⟩,Z3550⟩,⟨⟨(R u71 Z329 71),Z4931,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R (R Z5706 u100 100) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7622,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u93 Z631 93),(R Z5050 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1484 93),Z6761,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2852,(R Z4227 u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5340 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z6876 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z3232 u61 61) u64 64),(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4795 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5594 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2295,(R Z7444 u28 28),Z2295,Z2295⟩,Z3632⟩,⟨⟨(R u71 Z361 71),(R Z4951 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5833 u124 124),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2660,(R Z7732 u52 52),Z2660,Z2660⟩,Z3882⟩,⟨⟨(R u74 Z690 74),Z5217,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u126 Z1544 126),Z6788,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4286 u112 112)⟩,⟨⟨(R u84 Z892 84),(R Z5390 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z6992 u28 28),Z1819,Z1819⟩,Z3341,Z4640⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4836 u76 76) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5638,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2401,(R Z7493 u98 98),Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4987,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u74 Z1328 74),(R (R Z5849 u112 112) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7762 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u71 Z739 71),(R (R Z5257 u100 100) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1606,Z6815,Z1606,Z1606⟩,Z2926,(R Z4312 u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z5406 u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1923,(R Z7207 u98 98),Z1923,Z1923⟩,Z3388,(R (R Z4667 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4679,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,Z5412,Z958,Z958⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7238 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3428⟩,⟨⟨Z268,(R (R Z4845 u76 76) u100 100),Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5648 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2423 u43 43),(R Z7512 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3754⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R (R Z4995 u100 100) u112 112),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1358,(R Z5856 u127 127),Z1358,Z1358⟩,⟨(R Z2769 u125 125),(R (R Z7774 u52 52) u98 98),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5289,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,(R Z6829 u28 28),Z1633,Z1633⟩,(R u57 Z2939 57),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4716 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1014 84),(R Z5450 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2013 71),Z7295,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3506⟩,⟨⟨(R u7 Z317 7),(R Z4898 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,(R Z5695 u100 100),Z1198,Z1198⟩,⟨(R u121 Z2541 121),(R Z7592 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨Z551,(R Z5038 u112 112),Z551,Z551⟩,⟨Z1392,Z6720,Z1392,Z1392⟩,⟨Z2828,(R Z7842 u52 52),Z2828,Z2828⟩,(R Z4114 u124 124)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5311 u127 127),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1656,(R Z6854 u52 52),Z1656,Z1656⟩,(R u121 Z3059 121),Z4450⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4776 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1060 93),(R Z5498 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z2059 102),(R Z7403 u98 98),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3569⟩,⟨⟨Z334,(R Z4936 u127 127),Z334,Z334⟩,⟨Z1224,(R Z5820 u112 112),Z1224,Z1224⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z7688 u28 28),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3859⟩,⟨⟨Z647,(R Z5055 u127 127),Z647,Z647⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6771 u98 98),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2863,(R Z4246 u124 124)⟩,⟨⟨(R u65 Z854 65),Z5348,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6920,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z3318,(R Z4622 u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z4806 u76 76) u112 112),Z159,Z159⟩,⟨Z1110,Z5626,Z1110,Z1110⟩,⟨(R u46 Z2304 46),(R Z7452 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3644⟩,⟨⟨(R u71 Z366 71),Z4960,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5838 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2665,(R (R Z7743 u28 28) u98 98),Z2665,Z2665⟩,Z3899⟩,⟨⟨(R u7 Z710 7),(R Z5240 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,Z6795,Z1562,Z1562⟩,Z2912,Z4295⟩,⟨⟨(R u84 Z903 84),(R Z5395 u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R Z7000 u28 28),Z1871,Z1871⟩,Z3357,(R Z4649 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4688 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1000 84),(R Z5416 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1984 7),(R Z7251 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3443⟩,⟨⟨(R u102 Z286 102),(R (R Z4881 u76 76) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1163 71),(R Z5682 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2456 46),(R Z7530 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3763⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R Z4999 u100 100),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R Z1365 u28 28),(R Z5861 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2803 126),(R Z7798 u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4053⟩,⟨⟨Z771,(R Z5293 u112 112),Z771,Z771⟩,⟨Z1641,(R Z6837 u52 52),Z1641,Z1641⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4350⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4735 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1018 84),(R Z5481 u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2021 71),Z7320,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3527⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4903 u76 76) u124 124) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R Z5699 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2548 121),(R Z7605 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3825⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z5043,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u84 Z1425 84),Z6749,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2834,Z4195⟩,⟨⟨(R u1 Z814 1),(R Z5320 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z6862 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4782 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5504 u124 124),Z1076,Z1076⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7413 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3611⟩,⟨⟨(R u7 Z338 7),Z4944,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,Z5824,Z1228,Z1228⟩,⟨Z2632,(R Z7696 u28 28),Z2632,Z2632⟩,Z3863⟩,⟨⟨(R u46 Z667 46),(R Z5201 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6777 u52 52),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2874,Z4263⟩,⟨⟨Z873,(R (R Z5356 u100 100) u112 112),Z873,Z873⟩,⟨(R Z1787 u43 43),(R Z6938 u98 98),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3326,Z4627⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4811 u76 76) u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1124,(R Z5631 u127 127),Z1124,Z1124⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z7466 u52 52) u98 98),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3656⟩,⟨⟨(R u71 Z370 71),(R Z4964 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R Z5842 u112 112) u127 127),(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R (R Z1309 u10 10) u28 28) u30 30)⟩,⟨(R u84 Z2705 84),(R Z7749 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3959⟩,⟨⟨(R u7 Z719 7),(R Z5250 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1579 u29 29),Z6805,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2917,Z4300⟩,⟨⟨Z908,(R Z5399 u112 112),Z908,Z908⟩,⟨(R u102 Z1899 102),Z7176,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3375,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4695,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1006 84),Z5437,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1992 7),(R Z7265 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3471⟩,⟨⟨Z290,(R (R Z4886 u76 76) u112 112),Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5687 u100 100) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7550 u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3780⟩,⟨⟨Z499,Z5030,Z499,Z499⟩,⟨Z1379,(R Z5866 u124 124),Z1379,Z1379⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7817 u52 52) u98 98),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z4064⟩,⟨⟨Z776,(R (R Z5297 u112 112) u127 127),Z776,Z776⟩,⟨Z1646,(R Z6842 u28 28),Z1646,Z1646⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4746 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1022 84),(R Z5486 u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2035,Z7337,Z2035,Z2035⟩,Z3534⟩,⟨⟨(R u71 Z326 71),(R Z4925 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),(R (R Z5703 u100 100) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2560,Z7613,Z2560,Z2560⟩,Z3829⟩,⟨⟨(R Z625 u29 29),Z5047,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1478 93),(R Z6756 u98 98),(R u93 Z1478 93),(R u93 Z1478 93)⟩,Z2843,Z4223⟩,⟨⟨(R u1 Z827 1),Z5324,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1674 1),Z6869,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u126 Z3208 126),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4792 u76 76) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5591 u100 100) u112 112),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7425,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3617⟩,⟨⟨(R u7 Z342 7),Z4948,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R Z5830 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2642,(R Z7711 u98 98),Z2642,Z2642⟩,Z3875⟩,⟨⟨(R u74 Z683 74),(R Z5210 u100 100),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u126 Z1539 126),(R Z6785 u98 98),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2878,Z4283⟩,⟨⟨(R Z887 u20 20),(R Z5360 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),Z6965,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3335,Z4635⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5635 u112 112),Z1128,Z1128⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7473,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3670⟩,⟨⟨(R u1 Z402 1),(R Z4984 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R Z5846 u112 112) u127 127),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7757 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3988 u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5254 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1590 93),Z6811,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2923,(R Z4306 u124 124)⟩,⟨⟨(R Z938 u20 20),Z5403,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1905 102),Z7195,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3384,(R Z4662 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4707 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),(R Z5442 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1997 7),Z7273,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3498⟩,⟨⟨Z294,(R (R Z4892 u76 76) u124 124),Z294,Z294⟩,⟨Z1177,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1177,Z1177⟩,⟨(R u57 Z2518 57),(R Z7588 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R Z519 u43 43),(R Z5034 u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,(R (R Z5871 u124 124) u127 127),Z1388,Z1388⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7830 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z4098⟩,⟨⟨Z782,Z5304,Z782,Z782⟩,⟨Z1652,(R Z6848 u98 98),Z1652,Z1652⟩,(R u57 Z3022 57),Z4440⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4750 u76 76) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1051 93),(R Z5491 u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2049,(R Z7370 u98 98),Z2049,Z2049⟩,Z3563⟩,⟨⟨(R u71 Z330 71),Z4932,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7632 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3835⟩,⟨⟨Z632,Z5051,Z632,Z632⟩,⟨(R u93 Z1485 93),(R Z6762 u52 52),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2854,(R Z4228 u112 112)⟩,⟨⟨(R u65 Z847 65),Z5344,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6877,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z3233 u61 61) u64 64),(R Z4503 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4796 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5595 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2296 46),(R (R Z7445 u28 28) u98 98),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3633⟩,⟨⟨(R u71 Z362 71),Z4953,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R Z5834 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2661,(R Z7735 u28 28),Z2661,Z2661⟩,Z3883⟩,⟨⟨(R u74 Z695 74),Z5219,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u126 Z1545 126),(R Z6791 u52 52),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4287 u112 112)⟩,⟨⟨(R u84 Z894 84),Z5391,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R (R Z6993 u28 28) u98 98),Z1822,Z1822⟩,Z3351,(R Z4642 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4837 u76 76) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5640,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2404,Z7494,Z2404,Z2404⟩,Z3692⟩,⟨⟨(R u65 Z424 65),Z4988,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u122 122),(R (R Z5850 u112 112) u124 124),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2761,(R (R Z7766 u28 28) u52 52),Z2761,Z2761⟩,(R (R Z4003 u76 76) u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5285 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R Z6816 u52 52),Z1614,Z1614⟩,Z2927,Z4317⟩,⟨⟨(R u84 Z945 84),(R Z5407 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1954 102),Z7208,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3390,(R (R Z4668 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5413 u124 124),Z969,Z969⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R Z7248 u28 28),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,Z3433⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1148 7),(R (R Z5652 u124 124) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2438 107),(R Z7514 u98 98),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3756⟩,⟨⟨(R u74 Z483 74),(R Z4996 u100 100),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1361,(R Z5858 u124 124),Z1361,Z1361⟩,⟨(R Z2770 u125 125),Z7777,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5290 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1634,(R Z6831 u98 98),Z1634,Z1634⟩,(R u57 Z2941 57),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4719 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1015 84),(R Z5451 u100 100),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2016 71),(R Z7299 u98 98),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3519⟩,⟨⟨(R u71 Z318 71),(R (R Z4899 u76 76) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1202,(R (R Z5696 u100 100) u124 124),Z1202,Z1202⟩,⟨(R u121 Z2542 121),(R Z7594 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3809⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z5039 u112 112),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1393,(R Z6721 u28 28),Z1393,Z1393⟩,⟨Z2830,(R Z7848 u52 52),Z2830,Z2830⟩,(R Z4115 u124 124)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5314,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1657,(R Z6858 u98 98),Z1657,Z1657⟩,(R u121 (R u107 Z3060 107) 121),Z4455⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4777 u76 76) u112 112),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u93 Z1064 93),Z5500,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z2072 102),Z7404,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3570⟩,⟨⟨(R u7 Z335 7),Z4937,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),(R (R Z5821 u112 112) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R Z7689 u28 28) u98 98),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3860⟩,⟨⟨Z652,(R (R Z5056 u124 124) u127 127),Z652,Z652⟩,⟨(R (R u93 Z1497 93) u125 125),Z6772,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2864,(R Z4247 u124 124)⟩,⟨⟨(R u65 Z856 65),Z5349,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u38 38),(R Z6922 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3319,(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4807 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,Z5627,Z1114,Z1114⟩,⟨Z2306,(R Z7459 u52 52),Z2306,Z2306⟩,Z3645⟩,⟨⟨(R u71 Z367 71),Z4961,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5839 u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2693,(R (R (R Z7746 u28 28) u52 52) u98 98),Z2693,Z2693⟩,(R Z3947 u112 112)⟩,⟨⟨(R u7 Z713 7),Z5242,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,(R Z6798 u98 98),Z1563,Z1563⟩,Z2913,Z4297⟩,⟨⟨(R u84 Z904 84),(R Z5396 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1893 u38 38),(R Z7011 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3359,(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4689 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1003 84),(R (R Z5417 u124 124) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),(R Z7252 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3445⟩,⟨⟨Z287,(R (R Z4883 u76 76) u112 112),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5683 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2458 46),(R Z7541 u98 98),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3775⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z5000 u100 100) u124 124),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1372,(R (R Z5862 u124 124) u127 127),Z1372,Z1372⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7801 u52 52) u98 98),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z4055⟩,⟨⟨Z772,(R Z5294 u112 112),Z772,Z772⟩,⟨Z1642,Z6838,Z1642,Z1642⟩,(R u121 Z2955 121),Z4355⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4736 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),Z5482,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2022 71),(R Z7322 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3528⟩,⟨⟨(R u71 Z322 71),Z4921,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R (R Z5700 u100 100) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2550 121),(R Z7607 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826⟩,⟨⟨Z599,Z5044,Z599,Z599⟩,⟨(R u84 Z1431 84),Z6750,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2836,Z4203⟩,⟨⟨(R u1 Z817 1),Z5321,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6864,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4784 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1077,(R Z5505 u127 127),Z1077,Z1077⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7415 u98 98),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3613⟩,⟨⟨(R u7 Z339 7),(R Z4945 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,Z5825,Z1232,Z1232⟩,⟨Z2633,(R Z7705 u98 98),Z2633,Z2633⟩,Z3864⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z5203,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6780,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R Z2875 u127 127),(R Z4266 u100 100)⟩,⟨⟨Z882,(R Z5357 u100 100),Z882,Z882⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,Z3328,Z4628⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4826 u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1125,(R Z5632 u112 112),Z1125,Z1125⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7467 u98 98),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3661⟩,⟨⟨Z386,(R Z4965 u127 127),Z386,Z386⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5843 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7751 u28 28),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,(R Z3967 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5251 u100 100) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1580 93),Z6807,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2920,Z4301⟩,⟨⟨Z909,(R Z5400 u112 112),Z909,Z909⟩,⟨(R u102 Z1900 102),Z7182,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3378,(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4702 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1007 84),Z5439,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1993 7),(R Z7267 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3472⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1172 71),(R (R Z5688 u100 100) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2507,(R Z7566 u52 52),Z2507,Z2507⟩,Z3783⟩,⟨⟨Z514,Z5031,Z514,Z514⟩,⟨Z1381,(R (R Z5868 u124 124) u127 127),Z1381,Z1381⟩,⟨(R u126 Z2813 126),Z7818,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4071⟩,⟨⟨Z777,Z5299,Z777,Z777⟩,⟨Z1649,(R Z6843 u28 28),Z1649,Z1649⟩,Z3018,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4747 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5487 u127 127),Z1023,Z1023⟩,⟨Z2036,Z7347,Z2036,Z2036⟩,Z3545⟩,⟨⟨(R u71 Z327 71),Z4929,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1215 84),(R (R Z5704 u100 100) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2570,(R Z7616 u52 52),Z2570,Z2570⟩,Z3830⟩,⟨⟨(R u93 Z628 93),Z5048,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1479 93),Z6757,(R u93 Z1479 93),(R u93 Z1479 93)⟩,Z2848,(R Z4225 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5325 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1675 1),Z6873,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4793 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5592 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u107 Z2232 107),(R Z7436 u98 98),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3619⟩,⟨⟨(R u7 Z343 7),Z4949,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1245 57),(R Z5831 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2645,Z7713,Z2645,Z2645⟩,Z3880⟩,⟨⟨(R u74 Z684 74),Z5214,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R u126 Z1541 126),Z6786,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2888,Z4284⟩,⟨⟨(R Z890 u20 20),(R (R Z5361 u100 100) u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u107 Z1808 107),(R Z6972 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3337,Z4638⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4834 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5636 u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7488 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3689⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4985,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u74 Z1322 74),(R Z5847 u112 112),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7758 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5255 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1591 93),Z6812,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2924,(R Z4310 u127 127)⟩,⟨⟨(R Z940 u20 20),Z5404,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z7199,Z1911,Z1911⟩,Z3385,(R Z4663 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1011 84),(R (R Z5447 u100 100) u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2007 71),(R Z7276 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3500⟩,⟨⟨(R u7 Z306 7),(R Z4894 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R (R Z5692 u100 100) u112 112) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2525 57),(R (R Z7589 u28 28) u98 98),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3801⟩,⟨⟨(R u107 Z535 107),(R Z5035 u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1389,(R (R Z5872 u124 124) u127 127),Z1389,Z1389⟩,⟨Z2825,(R Z7832 u52 52),Z2825,Z2825⟩,Z4099⟩,⟨⟨Z783,(R Z5306 u127 127),Z783,Z783⟩,⟨Z1653,Z6849,Z1653,Z1653⟩,(R u57 Z3029 57),(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4768 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R (R Z5492 u112 112) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2052 u38 38),Z7387,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3564⟩,⟨⟨(R u71 Z331 71),Z4933,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),(R Z5817 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2590,(R Z7633 u28 28),Z2590,Z2590⟩,Z3837⟩,⟨⟨(R u93 Z635 93),(R Z5052 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1487 93),Z6763,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2855,Z4231⟩,⟨⟨(R u65 Z849 65),(R Z5345 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1706 u98 98) u105 105),(R Z6881 u52 52),(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4797 u76 76) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R (R Z5596 u100 100) u124 124),Z1105,Z1105⟩,⟨(R u46 Z2297 46),(R Z7446 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3635⟩,⟨⟨(R u71 Z363 71),(R Z4954 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R Z5835 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2662,(R (R Z7739 u28 28) u52 52),Z2662,Z2662⟩,Z3884⟩,⟨⟨(R Z702 u110 110),(R Z5221 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1546 126),Z6792,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2909,(R Z4288 u112 112)⟩,⟨⟨Z897,Z5392,Z897,Z897⟩,⟨Z1825,(R Z6994 u28 28),Z1825,Z1825⟩,Z3352,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4841 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5642 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2411,Z7500,Z2411,Z2411⟩,Z3694⟩,⟨⟨(R u65 Z427 65),(R Z4989 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5851 u112 112) u127 127),Z1341,Z1341⟩,⟨Z2764,(R (R Z7768 u28 28) u52 52),Z2764,Z2764⟩,(R Z4018 u76 76)⟩,⟨⟨(R u71 Z742 71),Z5286,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6817,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2928,Z4319⟩,⟨⟨(R u84 Z947 84),Z5408,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1960 102),(R Z7217 u28 28),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3422,(R (R Z4670 u112 112) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4683,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R Z5414 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R Z7249 u28 28) u98 98),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,Z3434⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4848 u76 76) u100 100) u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1149 7),(R (R Z5680 u100 100) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2440 107),Z7515,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3760⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4997 u100 100),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R Z1363 u28 28),(R Z5859 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2771 u125 125),(R Z7780 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨Z758,(R Z5291 u127 127),Z758,Z758⟩,⟨Z1638,Z6832,Z1638,Z1638⟩,(R u57 Z2946 57),Z4347⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4722 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),(R (R Z5452 u100 100) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2018 71),Z7300,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3521⟩,⟨⟨(R u71 Z319 71),(R (R Z4900 u76 76) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R (R Z5697 u100 100) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2544 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3823⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z5040 u112 112) u124 124),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1421,Z6726,Z1421,Z1421⟩,⟨Z2831,(R Z7852 u52 52),Z2831,Z2831⟩,(R Z4119 u127 127)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5315 u100 100),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1658,(R Z6860 u98 98),Z1658,Z1658⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4459⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4779 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1067 93),(R Z5502 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2081 u100 100) u112 112),Z7408,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3572⟩,⟨⟨(R u7 Z336 7),Z4939,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),(R (R Z5822 u112 112) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2613,(R Z7690 u28 28),Z2613,Z2613⟩,Z3861⟩,⟨⟨Z654,(R Z5196 u100 100),Z654,Z654⟩,⟨(R (R u93 Z1498 93) u125 125),Z6773,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R Z2872 u127 127),(R Z4250 u127 127)⟩,⟨⟨Z859,(R Z5351 u127 127),Z859,Z859⟩,⟨Z1768,Z6926,Z1768,Z1768⟩,Z3321,Z4625⟩⟩,⟨⟨⟨Z163,(R Z4809 u76 76),Z163,Z163⟩,⟨Z1118,Z5629,Z1118,Z1118⟩,⟨Z2310,(R Z7461 u98 98),Z2310,Z2310⟩,Z3649⟩,⟨⟨(R u71 Z368 71),Z4962,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5840 u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u84 Z2696 84),(R (R Z7747 u28 28) u98 98),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3951⟩,⟨⟨(R u7 Z714 7),Z5243,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1571,Z6799,Z1571,Z1571⟩,Z2914,Z4298⟩,⟨⟨(R u84 Z905 84),(R Z5397 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1894 u38 38),Z7017,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3372,(R Z4651 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4691 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1004 84),Z5435,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),(R (R Z7255 u28 28) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3452⟩,⟨⟨(R u102 Z288 102),(R (R Z4884 u76 76) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1167 71),(R Z5684 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2463,(R Z7545 u98 98),Z2463,Z2463⟩,Z3776⟩,⟨⟨Z493,(R (R Z5001 u100 100) u127 127),Z493,Z493⟩,⟨Z1373,Z5863,Z1373,Z1373⟩,⟨(R u126 Z2807 126),(R (R Z7810 u52 52) u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4058⟩,⟨⟨Z774,(R Z5295 u112 112),Z774,Z774⟩,⟨Z1643,(R (R Z6840 u28 28) u98 98),Z1643,Z1643⟩,(R u121 Z2957 121),Z4359⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4739 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1020 84),Z5484,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2023 71),Z7332,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3530⟩,⟨⟨(R u71 Z324 71),Z4922,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5701 u100 100) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2551 121),(R (R Z7610 u52 52) u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨(R Z620 u29 29),(R Z5045 u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6751,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2839,(R Z4206 u100 100)⟩,⟨⟨(R u1 Z823 1),Z5322,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1668 1),(R Z6867 u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u126 Z3201 126),(R Z4491 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4786 u76 76),Z88,Z88⟩,⟨Z1079,(R Z5507 u127 127),Z1079,Z1079⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7421 u52 52),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3615⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5826 u124 124),Z1235,Z1235⟩,⟨(R Z2634 u52 52),(R Z7707 u98 98),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3866⟩,⟨⟨(R u74 Z679 74),(R Z5207 u127 127),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6783 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2876 u127 127),(R Z4268 u100 100)⟩,⟨⟨Z884,(R Z5358 u100 100),Z884,Z884⟩,⟨(R Z1790 u43 43),(R Z6949 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3331,Z4631⟩⟩,⟨⟨⟨Z194,(R Z4830 u76 76),Z194,Z194⟩,⟨Z1126,(R Z5633 u112 112),Z1126,Z1126⟩,⟨(R (R Z2345 u110 110) u125 125),Z7469,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R u1 Z398 1),(R Z4979 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5844 u112 112),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2719,(R (R Z7752 u28 28) u52 52),Z2719,Z2719⟩,(R Z3974 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5252 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1581 93),(R Z6808 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2921,Z4303⟩,⟨⟨Z915,(R (R Z5401 u112 112) u124 124),Z915,Z915⟩,⟨(R u102 Z1902 102),(R Z7192 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3380,(R Z4658 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4703 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),Z5440,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1995 7),(R (R Z7270 u52 52) u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3489⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4888 u76 76) u112 112) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1174 71),(R (R Z5689 u100 100) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2509 57),(R Z7568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R Z515 u43 43),Z5032,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,(R Z5869 u124 124),Z1384,Z1384⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7820,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,(R Z4074 u100 100)⟩,⟨⟨Z779,(R Z5302 u127 127),Z779,Z779⟩,⟨Z1650,(R (R Z6846 u28 28) u52 52),Z1650,Z1650⟩,(R u57 Z3019 57),(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4748 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),(R Z5488 u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2047,(R (R Z7354 u28 28) u98 98),Z2047,Z2047⟩,Z3546⟩,⟨⟨(R u71 Z328 71),(R Z4930 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,(R (R Z5705 u100 100) u124 124),Z1217,Z1217⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7617,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3832⟩,⟨⟨Z629,(R Z5049 u124 124),Z629,Z629⟩,⟨(R u93 Z1481 93),Z6759,(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2849,(R Z4226 u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5326 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6875,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3231,(R Z4501 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4794 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5593 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7437,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3620⟩,⟨⟨(R u7 Z344 7),(R Z4950 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),Z5832,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2647,(R Z7716 u52 52),Z2647,Z2647⟩,Z3881⟩,⟨⟨(R u74 Z689 74),(R Z5215 u112 112),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u126 Z1542 126),Z6787,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4285 u112 112)⟩,⟨⟨(R u84 Z891 84),(R (R Z5362 u100 100) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),(R Z6982 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3339,Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4835 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5637 u112 112) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7491 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3690⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4986,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u74 Z1326 74),(R (R Z5848 u112 112) u124 124),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7761 u28 28) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4001 u76 76) u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5256 u100 100) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),Z6813,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2925,(R Z4311 u127 127)⟩,⟨⟨(R Z942 u20 20),Z5405,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,(R Z7200 u52 52),Z1914,Z1914⟩,Z3386,(R (R Z4666 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4711,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1012 84),(R Z5448 u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2010 71),Z7277,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3501⟩,⟨⟨(R u7 Z308 7),(R (R Z4896 u76 76) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R Z5693 u100 100),Z1184,Z1184⟩,⟨(R u121 Z2535 121),(R Z7590 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R u107 Z538 107),(R Z5036 u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1390,Z6717,Z1390,Z1390⟩,⟨Z2826,Z7834,Z2826,Z2826⟩,Z4103⟩,⟨⟨Z787,Z5307,Z787,Z787⟩,⟨Z1654,Z6851,Z1654,Z1654⟩,(R u57 Z3031 57),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4771 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R (R Z5493 u112 112) u127 127),Z1056,Z1056⟩,⟨(R Z2053 u38 38),Z7396,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3566⟩,⟨⟨(R u71 Z332 71),Z4934,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5818 u112 112),Z1222,Z1222⟩,⟨(R (R Z2607 u98 98) u122 122),(R (R Z7650 u28 28) u52 52),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3854⟩,⟨⟨(R u93 Z641 93),(R Z5053 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1490 93),Z6767,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2857,Z4239⟩,⟨⟨(R u65 Z851 65),Z5346,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1715,Z6882,Z1715,Z1715⟩,(R u126 Z3305 126),(R (R Z4507 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4798 u76 76) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,(R (R Z5597 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u46 Z2299 46),(R Z7448 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3641⟩,⟨⟨(R u71 Z364 71),Z4958,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5836 u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2663,(R Z7740 u28 28),Z2663,Z2663⟩,Z3886⟩,⟨⟨Z705,(R Z5235 u100 100),Z705,Z705⟩,⟨Z1553,Z6793,Z1553,Z1553⟩,Z2910,Z4290⟩,⟨⟨(R u84 Z901 84),Z5393,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z6996 u28 28),Z1831,Z1831⟩,Z3353,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5643,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2415,(R Z7502 u28 28),Z2415,Z2415⟩,Z3696⟩,⟨⟨(R u74 Z472 74),(R Z4990 u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1353,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1353,Z1353⟩,⟨(R Z2766 u125 125),(R Z7769 u98 98),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u71 Z745 71),Z5287,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6818,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2929,Z4320⟩,⟨⟨(R u84 Z948 84),Z5409,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),(R Z7219 u98 98),(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,Z3424,(R (R Z4671 u112 112) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24435 ok24435)
