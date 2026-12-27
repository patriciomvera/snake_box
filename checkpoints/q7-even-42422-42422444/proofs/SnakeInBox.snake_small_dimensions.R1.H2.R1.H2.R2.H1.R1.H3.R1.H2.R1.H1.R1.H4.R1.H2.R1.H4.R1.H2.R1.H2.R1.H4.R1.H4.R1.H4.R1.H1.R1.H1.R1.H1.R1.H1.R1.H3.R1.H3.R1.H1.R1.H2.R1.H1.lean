import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s15764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1130493676355878932) (lf 90117) (lf 90117)) (node (lf 1387172460461703188) (lf 999917870841004102) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 8523800663) (lf 116559775957036)) (node (node (lf 1269899) (lf 1130507971483648042) (lf 1269899) (lf 1269899)) (lf 13624713411) (lf 3244321) (lf 15033417824)) (node (node (lf 48930482233367) (lf 7453205256490795139080) (lf 48930482233367) (lf 48930482233367)) (lf 121510599237829) (lf 3285391) (lf 119854821228596)) (node (node (lf 55528894308389) (lf 82468070014998) (lf 55528894308389) (lf 55528894308389)) (lf 69825364451415) (lf 105561572507659) (lf 1008922871877861460))) (node (node (node (lf 1597575) (lf 1130525562327777302) (lf 1597575) (lf 1597575)) (lf 1531963) (lf 1711434936395595868) (lf 868404)) (node (node (lf 1302673) (lf 134702925742142) (lf 1302673) (lf 1302673)) (lf 40136939708425) (lf 3391797) (lf 116556286296104)) (node (node (lf 8043618172539877081226) (lf 999900281473581064) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 48934106603545) (lf 3391869) (lf 100062269603894)) (node (node (lf 22542605918217) (lf 972878685319921696) (lf 22542605918217) (lf 22542605918217)) (lf 12986944728738332016672) (lf 119853479051275) (lf 1008926170010091610))) (node (node (node (lf 10000343173) (lf 137999447277600) (lf 10000343173) (lf 10000343173)) (lf 12953559213) (lf 3318163) (lf 12483231802)) (node (node (lf 10805715081) (lf 5460866824533992112136) (lf 10805715081) (lf 10805715081)) (lf 14765605060) (lf 3293511) (lf 981879283478380588)) (node (node (lf 12819095707) (lf 76971183226892) (lf 12819095707) (lf 12819095707)) (lf 15034163412) (lf 9060286488) (lf 102263037689914)) (node (node (lf 26941055131661) (lf 12348604454) (lf 26941055131661) (lf 26941055131661)) (lf 58830516477995) (lf 116553870114840) (lf 1130480481410842632))) (node (node (node (lf 1122313) (lf 137999715713060) (lf 1122313) (lf 1122313)) (lf 105565935550622) (lf 3244303) (lf 14227947604)) (node (node (lf 116558232961156) (lf 6051207670890045292552) (lf 116558232961156) (lf 116558232961156)) (lf 6107619411) (lf 3342685) (lf 105560230330420)) (node (node (lf 1008911880453079184) (lf 101165002522644) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9224362949183415074970) (lf 868363) (lf 8456421448)) (node (node (lf 35737416605737) (lf 118753161953328) (lf 35737416605737) (lf 35737416605737)) (lf 111830139851395718072385586) (lf 7114244120) (lf 134699301781512)))) (node (node (node (node (lf 286731) (lf 81372115501076) (lf 286731) (lf 286731)) (lf 34638307581975) (lf 1693419988264583256) (lf 11543593004)) (node (node (lf 9887652990688889487364) (lf 1130525563669954602) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 55530236715075) (lf 3227943) (lf 983146)) (node (node (lf 10330573015638421438472) (lf 6272631650169745866760) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 9003002017000365523092) (lf 3424627) (lf 8053882932)) (node (node (lf 11544076450) (lf 101165136658454) (lf 11544076450) (lf 11544076450)) (lf 123160269373598) (lf 9060565064) (lf 116556689080404))) (node (node (node (lf 1597603) (lf 137999044444186) (lf 1597603) (lf 1597603)) (lf 11585104751532957909018) (lf 2007229) (lf 12214517814)) (node (node (lf 1187857) (lf 138001863278660) (lf 1187857) (lf 1187857)) (lf 44535120437257) (lf 3359031) (lf 94564711301164)) (node (node (lf 6375612447) (lf 74772159971336) (lf 6375612447) (lf 6375612447)) (lf 66526426882121) (lf 3539325) (lf 1008906378532274230)) (node (node (lf 1333091880732491784) (lf 7969876233336327274528) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 123709958095008) (lf 8456536075) (lf 119853881786458))) (node (node (node (lf 11074117765) (lf 1103500666699710496) (lf 11074117765) (lf 11074117765)) (lf 69823350956087) (lf 3449251) (lf 12885721152)) (node (node (lf 5570207763) (lf 5534689829625983565832) (lf 5570207763) (lf 5570207763)) (lf 5436465223) (lf 3178833) (lf 94566053871660)) (node (node (lf 14966841503) (lf 675621312663830548) (lf 14966841503) (lf 14966841503)) (lf 15034163412) (lf 9060515864) (lf 981886981804605498)) (node (node (lf 103915460059277) (lf 111055641034790) (lf 103915460059277) (lf 103915460059277)) (lf 109412288167125515646877738) (lf 102263037575192) (lf 1130485978969063432))) (node (node (node (lf 79791760533807327459983364) (lf 1130525563267301412) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 175926223028272) (lf 3195157) (lf 15033172054)) (node (node (lf 84022336846697872777953286) (lf 7231799291609604079624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14295916739) (lf 3440993) (lf 116554004594740)) (node (node (lf 2617548835) (lf 81369229738004) (lf 2617548835) (lf 2617548835)) (lf 6510321749) (lf 9060401192) (lf 123153356161096)) (node (node (lf 11215908654132681310224) (lf 999903583229689918) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 2056371) (lf 12214255656) (lf 137997836746760)))) (node (node (node (node (lf 77978150488493595035746308) (lf 137998775926806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101167352135830) (lf 1007723) (lf 12482723892)) (node (node (lf 11611021453) (lf 16442327088) (lf 11611021453) (lf 11611021453)) (lf 116561454579844) (lf 3195179) (lf 94566053412904)) (node (node (lf 10404224882845061103626) (lf 101164196872200) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 52232641372183) (lf 3424633) (lf 7084387493895012302902)) (node (node (lf 30239321546787) (lf 82468741365782) (lf 30239321546787) (lf 30239321546787)) (lf 1843297) (lf 116554944118795) (lf 123152013983830))) (node (node (node (lf 1409359877) (lf 1130514567479771162) (lf 1409359877) (lf 1409359877)) (lf 103916399648923) (lf 1720444884832141374) (lf 12214796342)) (node (node (lf 2214731785) (lf 16844980294) (lf 2214731785) (lf 2214731785)) (lf 1663051) (lf 3244351) (lf 8043618180232095678508)) (node (node (lf 4228112407) (lf 999873890375827464) (lf 4228112407) (lf 4228112407)) (lf 66526963769429) (lf 3441023) (lf 100064014827574)) (node (node (lf 90067113590792198824411146) (lf 909815091028377632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 59930162520101) (lf 12214255640) (lf 123152416669792))) (node (node (node (lf 13221798021) (lf 137999715450916) (lf 13221798021) (lf 13221798021)) (lf 96114251527134608588390430) (lf 3211529) (lf 819272)) (node (node (lf 12013723795) (lf 828743704423596040) (lf 12013723795) (lf 12013723795)) (lf 6375989319) (lf 3473749) (lf 100060390408244)) (node (node (lf 10625612834976808763408) (lf 720657309608706068) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 104576584816600607743361050) (lf 1105972) (lf 116554004594760)) (node (node (lf 103365704188044) (lf 118753162035238) (lf 103365704188044) (lf 103365704188044)) (lf 7315693613) (lf 6711476248) (lf 738665113934135304))) (node (node (node (lf 79174032212100) (lf 138001460477990) (lf 79174032212100) (lf 79174032212100)) (lf 106115691389089) (lf 3227927) (lf 123159932829786)) (node (node (lf 86871553228934) (lf 693629114103578632) (lf 86871553228934) (lf 86871553228934)) (lf 48933972369429) (lf 3391845) (lf 116556286296116)) (node (node (lf 6644097059) (lf 972858889278717972) (lf 6644097059) (lf 6644097059)) (lf 1810651) (lf 116557292929076) (lf 8456699976)) (node (node (lf 3959873587) (lf 122058139484230) (lf 3959873587) (lf 3959873587)) (lf 991349) (lf 14630469672) (lf 1130491476795719692)))) (node (node (node (node (lf 1597573) (lf 137998776188950) (lf 1597573) (lf 1597573)) (lf 12886417590) (lf 2056379) (lf 704564)) (node (node (lf 385055) (lf 138003608961118) (lf 385055) (lf 385055)) (lf 12027628456416746422278) (lf 3244337) (lf 100060390408232)) (node (node (lf 837756402512576650) (lf 855785093397463048) (lf 837756402512576650) (lf 837756402512576650)) (lf 1777753) (lf 3539321) (lf 837769594302578742)) (node (node (lf 10846928731713944436742) (lf 87965628153888) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 53332690018337) (lf 123154362794070) (lf 8053882966))) (node (node (node (lf 2483134469) (lf 137999447015456) (lf 2483134469) (lf 2483134469)) (lf 9224227824150620029082) (lf 3195139) (lf 119859250413626)) (node (node (lf 5436088337) (lf 1130525565817438282) (lf 5436088337) (lf 5436088337)) (lf 119860392116362) (lf 3547567) (lf 954857686116761644)) (node (node (lf 10805829783) (lf 675616914617319436) (lf 10805829783) (lf 10805829783)) (lf 66526963769417) (lf 1105944) (lf 864793391090106426)) (node (node (lf 837764100167843978) (lf 101166076264484) (lf 837764100167843978) (lf 837764100167843978)) (lf 13134604253569890156580) (lf 983064) (lf 8053932132))) (node (node (node (lf 319495) (lf 138001058660388) (lf 319495) (lf 319495)) (lf 105015911309471) (lf 3195149) (lf 14227783764)) (node (node (lf 10182981044251920580612) (lf 666607517010395144) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12396644407632502259728) (lf 3359067) (lf 1008908577555300404)) (node (node (lf 123708011454609) (lf 81368558387220) (lf 123708011454609) (lf 123708011454609)) (lf 122610245001371) (lf 14228185172) (lf 123151745466440)) (node (node (lf 3154468903) (lf 12348686384) (lf 3154468903) (lf 3154468903)) (lf 1007715) (lf 116554004594712) (lf 137997836484616))) (node (node (node (lf 221195) (lf 16442327078) (lf 221195) (lf 221195)) (lf 106115490054304) (lf 3522841) (lf 14630764634)) (node (node (lf 18143619768341) (lf 720650710391455752) (lf 18143619768341) (lf 18143619768341)) (lf 102762974726248130400632900) (lf 3359083) (lf 8456421428)) (node (node (lf 1351717) (lf 720658408449245206) (lf 1351717) (lf 1351717)) (lf 1826911) (lf 864793387331960843) (lf 116556286312532)) (node (node (lf 12550824099) (lf 972885277557702724) (lf 12550824099) (lf 12550824099)) (lf 2007253) (lf 983080) (lf 1130514566540247052))))) (node (node (node (node (node (lf 155653) (lf 137998641709076) (lf 155653) (lf 155653)) (lf 11363716796102272647188) (lf 7986667575) (lf 119858310889516)) (node (node (lf 1400971) (lf 138000118366250) (lf 1400971) (lf 1400971)) (lf 14161584323) (lf 3277089) (lf 868452)) (node (node (lf 18143619751945) (lf 720650712538939400) (lf 18143619751945) (lf 18143619751945)) (lf 119311307415701) (lf 3482023) (lf 123152013983796)) (node (node (lf 55528894341157) (lf 82468741103638) (lf 55528894341157) (lf 55528894341157)) (lf 105784551419033653416149022) (lf 9060401224) (lf 1008922872817385556))) (node (node (node (lf 1204363) (lf 1130491477735243802) (lf 1204363) (lf 1204363)) (lf 34638576050203) (lf 2056413) (lf 983092)) (node (node (lf 1302667) (lf 138001460625470) (lf 1302667) (lf 1302667)) (lf 48933703852103) (lf 3424565) (lf 1008926169741606952)) (node (node (lf 1302559) (lf 855758700689211400) (lf 1302559) (lf 1302559)) (lf 53332287348809) (lf 3416479) (lf 100064014434358)) (node (node (lf 26940786663433) (lf 999900283084193824) (lf 26940786663433) (lf 26940786663433)) (lf 123710025179297) (lf 119853881704459) (lf 1008926170412744794))) (node (node (node (lf 11074084997) (lf 1130514567882424352) (lf 11074084997) (lf 11074084997)) (lf 1564735) (lf 3326211) (lf 116561118134336)) (node (node (lf 1204243) (lf 5903588682303826657288) (lf 1204243) (lf 1204243)) (lf 14765605004) (lf 3457353) (lf 981879283881033772)) (node (node (lf 14966579355) (lf 972854491232124940) (lf 14966579355) (lf 14966579355)) (lf 15034163412) (lf 116557292929048) (lf 102263037804602)) (node (node (lf 26941055082509) (lf 12348686374) (lf 26941055082509) (lf 26941055082509)) (lf 13355992207901063921738) (lf 5771788312) (lf 666607519493423112))) (node (node (node (lf 40133852274697) (lf 1130514568150859812) (lf 40133852274697) (lf 40133852274697)) (lf 105015844192414) (lf 3260687) (lf 14228062292)) (node (node (lf 14228299908) (lf 675614713446580232) (lf 14228299908) (lf 14228299908)) (lf 5839151171) (lf 3277151) (lf 105561169854516)) (node (node (lf 1008911880453079184) (lf 882786895523250196) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1810525) (lf 1106040) (lf 119853479051336)) (node (node (lf 91880723694654925561987088) (lf 122052099489840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 2007251) (lf 8456421400) (lf 137997836664840)))) (node (node (node (node (lf 286739) (lf 1130488178931875862) (lf 286739) (lf 286739)) (lf 11437512784544503578646) (lf 206716307144792) (lf 11543707692)) (node (node (lf 1206973497100812292) (lf 138001460478000) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 55531042054213) (lf 3260711) (lf 1032298)) (node (node (lf 1269787) (lf 738665108900970504) (lf 1269787) (lf 1269787)) (lf 9003002018649834291348) (lf 3252619) (lf 8456536116)) (node (node (lf 94569074278532) (lf 101165136740374) (lf 94569074278532) (lf 94569074278532)) (lf 123160269373598) (lf 9060679752) (lf 116556286476372))) (node (node (node (lf 7158066364012550996100) (lf 1130507970409906202) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104749883086422042) (lf 1810621) (lf 123157516910646)) (node (node (lf 1140957193) (lf 1130525565414785092) (lf 1140957193) (lf 1140957193)) (lf 48933166948361) (lf 3522871) (lf 94566053478444)) (node (node (lf 2080595991) (lf 972852292208869384) (lf 2080595991) (lf 2080595991)) (lf 48934106505241) (lf 3359103) (lf 8265123229802647207990)) (node (node (lf 1400875) (lf 8191237162221244547104) (lf 1400875) (lf 1400875)) (lf 123709823844512) (lf 8456585227) (lf 119854821310554))) (node (node (node (lf 13221601413) (lf 1103503965234642976) (lf 13221601413) (lf 13221601413)) (lf 34638576148527) (lf 3514795) (lf 12885770304)) (node (node (lf 1812127763) (lf 5903624711100845686792) (lf 1812127763) (lf 1812127763)) (lf 6376005711) (lf 3211601) (lf 94566456524844)) (node (node (lf 8191210140627843104918) (lf 675621313334919188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1794139) (lf 9060679704) (lf 102263038083130)) (node (node (lf 103365704237220) (lf 5369282598) (lf 103365704237220) (lf 103365704237220)) (lf 13355992207350703931434) (lf 116553870278680) (lf 1130488177992351752))) (node (node (node (lf 79791760605864921497911300) (lf 138000118136870) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 175926223028256) (lf 3277077) (lf 819286)) (node (node (lf 84023517438318590189256710) (lf 675614715594063880) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14698569923) (lf 3490145) (lf 1008922871206674484)) (node (node (lf 2885984291) (lf 972858889278636052) (lf 2885984291) (lf 2885984291)) (lf 1567305453124927572) (lf 123154362794024) (lf 8053882952)) (node (node (lf 1466419) (lf 107764488208452) (lf 1466419) (lf 1466419)) (lf 1728691) (lf 12482723880) (lf 1103500665089097736)))) (node (node (node (node (lf 1106053) (lf 1130496975025029142) (lf 1106053) (lf 1106053)) (lf 104465887019158) (lf 1007707) (lf 12885426228)) (node (node (lf 11610988677) (lf 16844980272) (lf 11610988677) (lf 11610988677)) (lf 47833655337027) (lf 3522861) (lf 8053489704)) (node (node (lf 85232590957989897410068490) (lf 74771488620552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 65426780905495) (lf 3449251) (lf 837769591081353270)) (node (node (lf 30239724216359) (lf 972859988790263830) (lf 30239724216359) (lf 30239724216359)) (lf 53332690051161) (lf 116557293109332) (lf 123152416637014))) (node (node (node (lf 2483101701) (lf 137999044706330) (lf 2483101701) (lf 2483101701)) (lf 103916399583387) (lf 14093884496544902398014) (lf 12214845494)) (node (node (lf 3288473609) (lf 134704670638150) (lf 3288473609) (lf 3288473609)) (lf 58829979639883) (lf 3350935) (lf 1008900880974020652)) (node (node (lf 6375596055) (lf 8191327221019652587528) (lf 6375596055) (lf 6375596055)) (lf 66526426865737) (lf 9059893259) (lf 864793388808405050)) (node (node (lf 102815948431523) (lf 90164651409444) (lf 102815948431523) (lf 102815948431523)) (lf 55531981545509) (lf 589848) (lf 123153356193888))) (node (node (node (lf 1105927) (lf 1130496975964553252) (lf 1105927) (lf 1105927)) (lf 106115691405495) (lf 3227913) (lf 868424)) (node (node (lf 14161240211) (lf 7231790284410349322248) (lf 14161240211) (lf 14161240211)) (lf 12396644407632502259728) (lf 3490133) (lf 100062269456436)) (node (node (lf 10625756950164884619280) (lf 7969714097152671875092) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 104576584825607806998102042) (lf 12885426187) (lf 1008922871206674504)) (node (node (lf 3288719403) (lf 122052099571750) (lf 3288719403) (lf 3288719403)) (lf 1007735) (lf 7114129432) (lf 1130493675550572552))) (node (node (node (lf 9195012228) (lf 138001863180326) (lf 9195012228) (lf 9195012228)) (lf 106115557171361) (lf 3277079) (lf 14630551642)) (node (node (lf 100065692762246) (lf 7969687068957837836296) (lf 100065692762246) (lf 100065692762246)) (lf 51132995625029) (lf 3424613) (lf 123151745466420)) (node (node (lf 11476967587) (lf 999880487445594132) (lf 11476967587) (lf 11476967587)) (lf 15101305045) (lf 6711312395) (lf 1008922871206690900)) (node (node (lf 12550856883) (lf 111063023091786) (lf 12550856883) (lf 12550856883)) (lf 958565) (lf 15033172008) (lf 137998104838156)))) (node (node (node (node (lf 1138823) (lf 1130514567211335702) (lf 1138823) (lf 1138823)) (lf 1515702) (lf 1007709) (lf 14630469684)) (node (node (lf 81605370723245044590002182) (lf 1130511271360757822) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12027664488512367419398) (lf 3260721) (lf 100064014286888)) (node (node (lf 981871590588432522) (lf 101164197134344) (lf 981871590588432522) (lf 981871590588432522)) (lf 53332287348821) (lf 3187075) (lf 837769594705231926)) (node (node (lf 10846928735012546469894) (lf 87966299242528) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 53332689952801) (lf 6711590923) (lf 8053932118))) (node (node (node (lf 2483200005) (lf 1130496975696117792) (lf 2483200005) (lf 2483200005)) (lf 9224218816401005428890) (lf 3227907) (lf 123157785346106)) (node (node (lf 5436219409) (lf 134704670638160) (lf 5436219409) (lf 5436219409)) (lf 13624713357) (lf 3162439) (lf 1008900880974135340)) (node (node (lf 12819112095) (lf 720652911562194956) (lf 12819112095) (lf 12819112095)) (lf 53332287234073) (lf 9060024344) (lf 864793391492759610)) (node (node (lf 102266058326154) (lf 972867685371740196) (lf 102266058326154) (lf 102266058326154)) (lf 107598678076771388835266596) (lf 94560953106456) (lf 8456585316))) (node (node (node (lf 581639) (lf 1130507971080994852) (lf 581639) (lf 581639)) (lf 864796144299327646) (lf 3244301) (lf 119860995244116)) (node (node (lf 10000416900) (lf 7969660047360073564168) (lf 10000416900) (lf 10000416900)) (lf 1728595) (lf 3391835) (lf 102261695397940)) (node (node (lf 105563922088080) (lf 81369229475860) (lf 105563922088080) (lf 105563922088080)) (lf 9224371956933029675210) (lf 1106006) (lf 6711590984)) (node (node (lf 4228243499) (lf 104458302767152) (lf 4228243499) (lf 4228243499)) (lf 811091) (lf 1008922871206674456) (lf 138001058430984))) (node (node (node (lf 352267) (lf 16844980262) (lf 352267) (lf 352267)) (lf 1597507) (lf 3195163) (lf 15033204832)) (node (node (lf 13745439023113) (lf 828750301493461000) (lf 13745439023113) (lf 13745439023113)) (lf 102762974708232082422267924) (lf 3391851) (lf 1008926169741606964)) (node (node (lf 55528894275619) (lf 720658409120333846) (lf 55528894275619) (lf 55528894275619)) (lf 53332690034775) (lf 981886982408585274) (lf 981901273710936148)) (node (node (lf 12550824083) (lf 999906875724660804) (lf 12550824083) (lf 12550824083)) (lf 8523817079) (lf 1032232) (lf 1130525561656688652))))) (node (node (node (node (node (lf 286725) (lf 1130507970007253012) (lf 286725) (lf 286725)) (lf 1387172460461588500) (lf 1693419988264583256) (lf 123156845821996)) (node (node (lf 1663115) (lf 1130514568553513002) (lf 1663115) (lf 1663115)) (lf 14161633475) (lf 3162407) (lf 983140)) (node (node (lf 10330573015638421454868) (lf 7969714090555602108424) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 9003002018649834406084) (lf 3359091) (lf 123152416636980)) (node (node (lf 55528894275589) (lf 82468070096918) (lf 55528894275589) (lf 55528894275589)) (lf 123710025195679) (lf 123154362794056) (lf 1008922873220038740))) (node (node (node (lf 1335443) (lf 137999044362266) (lf 1335443) (lf 1335443)) (lf 32439015923739) (lf 2056381) (lf 1032244)) (node (node (lf 1302663) (lf 1130525565012131902) (lf 1302663) (lf 1302663)) (lf 44535120453641) (lf 3473717) (lf 119853881704488)) (node (node (lf 2214846491) (lf 7969849198544423469064) (lf 2214846491) (lf 2214846491)) (lf 66526963769431) (lf 3441021) (lf 8265096208204882935862)) (node (node (lf 26940786647049) (lf 882793492593016864) (lf 26940786647049) (lf 26940786647049)) (lf 123709890961569) (lf 7114358795) (lf 1008926171352268890))) (node (node (node (lf 13221568645) (lf 134700912476192) (lf 13221568645) (lf 13221568645)) (lf 35738356244535) (lf 3350935) (lf 119859653066816)) (node (node (lf 1543675923) (lf 630578717172793352) (lf 1543675923) (lf 1543675923)) (lf 14765555852) (lf 3490121) (lf 1008900881242652716)) (node (node (lf 12819095703) (lf 828744804740546580) (lf 12819095703) (lf 12819095703)) (lf 1777876) (lf 9060401176) (lf 8265123232001670463546)) (node (node (lf 11068532859376786243596) (lf 104458302767142) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 13355992207901063921706) (lf 123151745187864) (lf 666607519896076296))) (node (node (node (lf 40134926082057) (lf 134701180911652) (lf 40134926082057) (lf 40134926082057)) (lf 1581121) (lf 3293455) (lf 14228111444)) (node (node (lf 1237015) (lf 675614714117668872) (lf 1237015) (lf 1237015)) (lf 5839151123) (lf 3318163) (lf 105561572507700)) (node (node (lf 123158188531856) (lf 7969876226739257507860) (lf 123158188531856) (lf 123158188531856)) (lf 6510321755) (lf 983051) (lf 119854821228616)) (node (node (lf 11215841098488869093392) (lf 104465953243198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 2007219) (lf 11543085096) (lf 1130514566271811592)))) (node (node (node (node (lf 548883) (lf 1130491477466808342) (lf 548883) (lf 548883)) (lf 11437512780695877238806) (lf 2056315) (lf 11543756844)) (node (node (lf 1206988890464952324) (lf 16844898352) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 14295802051) (lf 3309863) (lf 981879282806915112)) (node (node (lf 50031738740763) (lf 765686706262556680) (lf 50031738740763) (lf 50031738740763)) (lf 48934106488855) (lf 3375481) (lf 8053932084)) (node (node (lf 11074289796) (lf 972878684648833046) (lf 11074289796) (lf 11074289796)) (lf 15034212510) (lf 1008922873824018516) (lf 116556689129556))) (node (node (node (lf 1089541) (lf 1130511268944838682) (lf 1089541) (lf 1089541)) (lf 105016045559963) (lf 137455329837244) (lf 12214632502)) (node (node (lf 3288473613) (lf 138002265882694) (lf 3288473613) (lf 3288473613)) (lf 48933703852041) (lf 3359035) (lf 94566456131628)) (node (node (lf 4228112411) (lf 7969903241739952013320) (lf 4228112411) (lf 4228112411)) (lf 66526426882073) (lf 3383707) (lf 981884782781349942)) (node (node (lf 58827831877675) (lf 87966299504672) (lf 58827831877675) (lf 58827831877675)) (lf 7181475939) (lf 11543085080) (lf 119854821359706))) (node (node (node (lf 11074183301) (lf 1130525562998865952) (lf 11074183301) (lf 11074183301)) (lf 69823216705591) (lf 3547567) (lf 12885884992)) (node (node (lf 10403094675) (lf 666607514191822856) (lf 10403094675) (lf 10403094675)) (lf 5302214727) (lf 3342673) (lf 94566053920812)) (node (node (lf 1318945) (lf 828750302298767380) (lf 1318945) (lf 1318945)) (lf 52232909840411) (lf 9060728856) (lf 981890280339488832)) (node (node (lf 95119165653132) (lf 118753161953318) (lf 95119165653132) (lf 95119165653132)) (lf 7315742821) (lf 5771952152) (lf 1130491476527284232))) (node (node (node (lf 79791760605869320014209030) (lf 16844718118) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 175926222913568) (lf 3162391) (lf 868438)) (node (node (lf 84023517546408279781031942) (lf 675614716265152520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 14698569875) (lf 3514795) (lf 116554944118836)) (node (node (lf 2886000675) (lf 999880487445512212) (lf 2886000675) (lf 2886000675)) (lf 15101305051) (lf 9060679720) (lf 8053932104)) (node (node (lf 3691421747) (lf 12348686406) (lf 3691421747) (lf 3691421747)) (lf 137455329755314) (lf 589864) (lf 1130522262853320712)))) (node (node (node (node (lf 1204357) (lf 137998776008726) (lf 1204357) (lf 1204357)) (lf 12886417590) (lf 1007675) (lf 589876)) (node (node (lf 774698310208405636) (lf 138003608223792) (lf 774698310208405636) (lf 774698310208405636)) (lf 47834058006599) (lf 3178801) (lf 8456142888)) (node (node (lf 120409073901723) (lf 972852292208607240) (lf 120409073901723) (lf 120409073901723)) (lf 103367511432038939215151174) (lf 3473785) (lf 837769592020877366)) (node (node (lf 88858040197222780681601030) (lf 972859988790345750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53332690051105) (lf 116555346771979) (lf 123153356161110))) (node (node (node (lf 4630585349) (lf 1130525562596212762) (lf 4630585349) (lf 4630585349)) (lf 105015911211163) (lf 3162371) (lf 12482838586)) (node (node (lf 5435957257) (lf 138003608223814) (lf 5435957257) (lf 5435957257)) (lf 12175256455500754599946) (lf 3440961) (lf 94565114118188)) (node (node (lf 6375858207) (lf 666609715362562060) (lf 6375858207) (lf 6375858207)) (lf 48933972287513) (lf 9060024331) (lf 8043645209526441345082)) (node (node (lf 94569476931722) (lf 90164651491364) (lf 94569476931722) (lf 94569476931722)) (lf 13134604257418382426180) (lf 15033171992) (lf 123153356243040))) (node (node (node (lf 73735) (lf 134701180649508) (lf 73735) (lf 73735)) (lf 106115691405471) (lf 3293449) (lf 983112)) (node (node (lf 1220629) (lf 666607516339306504) (lf 1220629) (lf 1220629)) (lf 1513254010252492816) (lf 3539285) (lf 100062672109620)) (node (node (lf 87046201075363972919787536) (lf 8191075026037589147668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 122610245066955) (lf 1105992) (lf 116555346772040)) (node (node (lf 3288719399) (lf 101166478917674) (lf 3288719399) (lf 3288719399)) (lf 974947) (lf 8053653528) (lf 137997836402696))) (node (node (node (lf 9664798854) (lf 16844898342) (lf 9664798854) (lf 9664798854)) (lf 106115624304824) (lf 3293463) (lf 14630600794)) (node (node (lf 100066162565254) (lf 6051252706886319079432) (lf 100066162565254) (lf 100066162565254)) (lf 48933972254741) (lf 3457381) (lf 6711590964)) (node (node (lf 12013887651) (lf 8191327227616722354196) (lf 12013887651) (lf 12013887651)) (lf 1843421) (lf 8456142859) (lf 116554944135252)) (node (node (lf 12282388643) (lf 118759604551760) (lf 12282388643) (lf 12282388643)) (lf 958549) (lf 819240) (lf 1130496974353940492)))) (node (node (node (node (lf 1204359) (lf 134700241387542) (lf 1204359) (lf 1204359)) (lf 12886417590) (lf 958557) (lf 15033172020)) (node (node (lf 1187979) (lf 138001460543550) (lf 1187979) (lf 1187979)) (lf 12027664488512300269574) (lf 3309873) (lf 981886979388424232)) (node (node (lf 981886983952621706) (lf 101164197216264) (lf 981886983952621706) (lf 981886983952621706)) (lf 48934106603593) (lf 3219847) (lf 8043645207327418089526)) (node (node (lf 10846928735012479320070) (lf 87965628235808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 53332287299617) (lf 9060679766) (lf 8456585302))) (node (node (node (lf 4630683653) (lf 137999447097376) (lf 4630683653) (lf 4630683653)) (lf 12953559227) (lf 3252619) (lf 12483067962)) (node (node (lf 9731940489) (lf 138003608223824) (lf 9731940489) (lf 9731940489)) (lf 14832722061) (lf 3227975) (lf 94565114232876)) (node (node (lf 14966595743) (lf 76970511876108) (lf 14966595743) (lf 14966595743)) (lf 66526963769369) (lf 94567060045848) (lf 981886979388538938)) (node (node (lf 1417261) (lf 999889283538616356) (lf 1417261) (lf 1417261)) (lf 13134604257418382180388) (lf 105557411561496) (lf 8456700010))) (node (node (node (lf 1122439) (lf 1103489671851704356) (lf 1122439) (lf 1122439)) (lf 105565935583414) (lf 3162383) (lf 123159530176596)) (node (node (lf 14228299922) (lf 8191020976244990836744) (lf 14228299922) (lf 14228299922)) (lf 5839167571) (lf 3440987) (lf 1008911876090232884)) (node (node (lf 123156108132496) (lf 81368558469140) (lf 123156108132496) (lf 123156108132496)) (lf 9224371956933029675162) (lf 15033491552) (lf 7114244168)) (node (node (lf 4228243495) (lf 107757508788272) (lf 4228243495) (lf 4228243495)) (lf 811059) (lf 116556286296088) (lf 1130507969201946632))) (node (node (node (lf 614411) (lf 138003608223782) (lf 614411) (lf 614411)) (lf 5570601027) (lf 3178785) (lf 15033253984)) (node (node (lf 48929945346069) (lf 7231844327605877866504) (lf 48929945346069) (lf 48929945346069)) (lf 102762974726248130400518164) (lf 3441003) (lf 119853479051316)) (node (node (lf 29140078370853) (lf 738672806958759958) (lf 29140078370853) (lf 29140078370853)) (lf 69825498701915) (lf 102261292744715) (lf 981901274113589332)) (node (node (lf 29140480991253) (lf 8191327254005001420868) (lf 29140480991253) (lf 29140480991253)) (lf 8121147479) (lf 11543150636) (lf 1130491477332590612))))) (node (node (node (node (node (lf 548869) (lf 81371712847892) (lf 548869) (lf 548869)) (lf 1499191) (lf 206716307161204) (lf 11543543852)) (node (node (lf 1155085) (lf 138000118448170) (lf 1155085) (lf 1155085)) (lf 1613893) (lf 3211559) (lf 1032292)) (node (node (lf 10330573015638421454856) (lf 738665108229881864) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9003002018649834406036) (lf 3391859) (lf 123153356161076)) (node (node (lf 94569074278532) (lf 82468741185558) (lf 94569074278532) (lf 94569074278532)) (lf 15034212570) (lf 9060515912) (lf 116556286427220))) (node (node (node (lf 1597587) (lf 1130496975293464602) (lf 1597587) (lf 1597587)) (lf 11585104751532957909034) (lf 2007261) (lf 116560447045686)) (node (node (lf 86871083401350) (lf 134703328313412) (lf 86871083401350) (lf 86871083401350)) (lf 48933166964745) (lf 3522869) (lf 8053882920)) (node (node (lf 2214846487) (lf 7969876220142187741192) (lf 2214846487) (lf 2214846487)) (lf 53332287348761) (lf 3473789) (lf 954863183674900534)) (node (node (lf 1333088032240467976) (lf 882793493264105504) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 123709958095064) (lf 9060679780) (lf 1008926171754922074))) (node (node (node (lf 10000375941) (lf 137999447359520) (lf 10000375941) (lf 10000375941)) (lf 69823350956091) (lf 3416479) (lf 123158187999296)) (node (node (lf 1812111379) (lf 7969624018563054534664) (lf 1812111379) (lf 1812111379)) (lf 5436465227) (lf 3195211) (lf 1008900881645305900)) (node (node (lf 14966579351) (lf 7231799298206673846292) (lf 14966579351) (lf 14966579351)) (lf 1835225) (lf 123154362794008) (lf 981886980462428218)) (node (node (lf 95119232770189) (lf 107757508788262) (lf 95119232770189) (lf 95119232770189)) (lf 13355992207901063725098) (lf 100061329932312) (lf 1130484879457419272))) (node (node (node (lf 79790579942186610048679940) (lf 137999715794980) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35738356162593) (lf 3326223) (lf 14630469718)) (node (node (lf 47832447000599) (lf 828744803935240200) (lf 47832447000599) (lf 47832447000599)) (lf 14698586323) (lf 3408225) (lf 8053653556)) (node (node (lf 1335331) (lf 909808493555925012) (lf 1335331) (lf 1335331)) (lf 6241869909) (lf 94560953106443) (lf 119855223881800)) (node (node (lf 11215908654132681342992) (lf 104465953325118) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2056403) (lf 426024) (lf 134699301863432)))) (node (node (node (node (lf 548899) (lf 1130493676490096662) (lf 548899) (lf 548899)) (lf 105015777091735) (lf 1040507) (lf 12214255668)) (node (node (lf 9731940485) (lf 138002265882672) (lf 9731940485) (lf 9731940485)) (lf 14295801989) (lf 3457321) (lf 94565113888808)) (node (node (lf 50031738707987) (lf 74770012225544) (lf 50031738707987) (lf 50031738707987)) (lf 47834326425623) (lf 3408249) (lf 8456585268)) (node (node (lf 11544076420) (lf 882787995705966614) (lf 11544076420) (lf 11544076420)) (lf 14967062686) (lf 116557293060180) (lf 116556689244244))) (node (node (node (lf 872488965) (lf 137999044624410) (lf 872488965) (lf 872488965)) (lf 103916399648939) (lf 1720444884832141406) (lf 12214681654)) (node (node (lf 5435957261) (lf 16442327110) (lf 5435957261) (lf 5435957261)) (lf 12101460473106039078920) (lf 3391803) (lf 7084387488397454164012)) (node (node (lf 6375596059) (lf 972852292208951304) (lf 6375596059) (lf 6375596059)) (lf 53332287332425) (lf 3408255) (lf 1008906379203444790)) (node (node (lf 58827831894059) (lf 972865486348402720) (lf 58827831894059) (lf 58827831894059)) (lf 6778806339) (lf 426008) (lf 119855224012890))) (node (node (node (lf 13221666949) (lf 134701180567588) (lf 13221666949) (lf 13221666949)) (lf 96111964126363120197550110) (lf 3178761) (lf 704584)) (node (node (lf 10403111059) (lf 666607514862911496) (lf 10403111059) (lf 10403111059)) (lf 6375989323) (lf 3391829) (lf 94566456573996)) (node (node (lf 53330676293657) (lf 720657308937617428) (lf 53330676293657) (lf 53330676293657)) (lf 104576584825608357357961290) (lf 11543830572) (lf 105561572966464)) (node (node (lf 103365704237196) (lf 122052099489830) (lf 103365704237196) (lf 103365704237196)) (lf 7315742765) (lf 123151745351704) (lf 1103472077786349576))) (node (node (node (lf 79174032212100) (lf 16845832230) (lf 79174032212100) (lf 79174032212100)) (lf 106115691421881) (lf 3211543) (lf 1032278)) (node (node (lf 819742003734659206) (lf 7969669054559328321544) (lf 819742003734659206) (lf 819742003734659206)) (lf 1744981) (lf 3375461) (lf 116555346772020)) (node (node (lf 3422871587) (lf 909808493958610964) (lf 3422871587) (lf 3422871587)) (lf 14832853205) (lf 8456044555) (lf 8456585288)) (node (node (lf 3959857203) (lf 118759604551750) (lf 3959857203) (lf 3959857203)) (lf 2007157) (lf 14227767336) (lf 1130525561388253192)))) (node (node (node (node (lf 1335429) (lf 1130507970141470742) (lf 1335429) (lf 1335429)) (lf 12886417590) (lf 2056411) (lf 14227767348)) (node (node (lf 253969) (lf 138002266783818) (lf 253969) (lf 253969)) (lf 98530627489893313900199942) (lf 3211569) (lf 837769590141796392)) (node (node (lf 120409073868947) (lf 972852292208689160) (lf 120409073868947) (lf 120409073868947)) (lf 103367511432038939215151126) (lf 3506553) (lf 8043618185729653817398)) (node (node (lf 10846892702916925472774) (lf 738678305187987488) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 53332690018385) (lf 116557293224020) (lf 7114358870))) (node (node (node (lf 1409392645) (lf 1130493677161185312) (lf 1409392645) (lf 1409392645)) (lf 9224227824150620029098) (lf 3187075) (lf 116560715481146)) (node (node (lf 3288604689) (lf 138002265931850) (lf 3288604689) (lf 3288604689)) (lf 14698504387) (lf 3522881) (lf 954857685714108460)) (node (node (lf 10805829787) (lf 666609716033650700) (lf 10805829787) (lf 10805829787)) (lf 66526426865689) (lf 9060401163) (lf 8265006138411358617658)) (node (node (lf 102266125508746) (lf 101166076182564) (lf 102266125508746) (lf 102266125508746)) (lf 13134604257418382426148) (lf 819224) (lf 123153758896224))) (node (node (node (lf 188423) (lf 137999715532836) (lf 188423) (lf 188423)) (lf 106115691372703) (lf 3178765) (lf 1032264)) (node (node (lf 46732801155093) (lf 7453151213295266594824) (lf 46732801155093) (lf 46732801155093)) (lf 1513262256791076880) (lf 3359063) (lf 981886979388424244)) (node (node (lf 123708011454623) (lf 738671708118220820) (lf 123708011454623) (lf 123708011454623)) (lf 122610245066907) (lf 14227767303) (lf 116556286296136)) (node (node (lf 4228259887) (lf 12348604464) (lf 4228259887) (lf 4228259887)) (lf 974899) (lf 8456306712) (lf 1130496974085505032))) (node (node (node (lf 106507) (lf 138002265882662) (lf 106507) (lf 106507)) (lf 106115624304800) (lf 3490073) (lf 14630715482)) (node (node (lf 819742003734659206) (lf 720650709720367112) (lf 819742003734659206) (lf 819742003734659206)) (lf 51132995510293) (lf 3539301) (lf 8053768244)) (node (node (lf 97867944722595) (lf 828750302432985110) (lf 97867944722595) (lf 97867944722595)) (lf 1810645) (lf 864791188308672523) (lf 116555346788436)) (node (node (lf 12282388627) (lf 107757508804676) (lf 12282388627) (lf 12282388627)) (lf 958517) (lf 868392) (lf 1130507969470382092)))) (node (node (node (node (lf 1335431) (lf 137998776270870) (lf 1335431) (lf 1335431)) (lf 1573049) (lf 893021) (lf 819252)) (node (node (lf 1187975) (lf 1130514569895690302) (lf 1187975) (lf 1187975)) (lf 44535120453701) (lf 3375413) (lf 1008922871206674472)) (node (node (lf 981886983751221386) (lf 972878683709308936) (lf 981886983751221386) (lf 981886983751221386)) (lf 66526426882133) (lf 3375485) (lf 864791192066850870)) (node (node (lf 26940786663461) (lf 87966299324448) (lf 26940786663461) (lf 26940786663461)) (lf 12986944728738600517664) (lf 9060728918) (lf 8456699990))) (node (node (node (lf 9463472261) (lf 1130507970812559392) (lf 9463472261) (lf 9463472261)) (lf 12685107373) (lf 3260675) (lf 12483117114)) (node (node (lf 10805715085) (lf 1103503968992739416) (lf 10805715085) (lf 10805715085)) (lf 14832672909) (lf 3260743) (lf 8265123224305089069100)) (node (node (lf 10671579287) (lf 101164465651724) (lf 10671579287) (lf 10671579287)) (lf 66526426767385) (lf 9060122648) (lf 1008908577555415098)) (node (node (lf 26941055131685) (lf 4698013734) (lf 26941055131685) (lf 26941055131685)) (lf 59930564976683) (lf 4832264216) (lf 138001460928574))) (node (node (node (lf 1237127) (lf 134701180829732) (lf 1237127) (lf 1237127)) (lf 105565935583390) (lf 3211535) (lf 14227898452)) (node (node (lf 116558232961156) (lf 5903633718300100444168) (lf 116558232961156) (lf 116558232961156)) (lf 6107603027) (lf 3178845) (lf 105559827677236)) (node (node (lf 123158188531870) (lf 81369229557780) (lf 123158188531870) (lf 123158188531870)) (lf 9224371956933029609626) (lf 1106020) (lf 8053768264)) (node (node (lf 35737416622121) (lf 5369282608) (lf 35737416622121) (lf 35737416622121)) (lf 679987) (lf 123151745466392) (lf 1130511267736879112))) (node (node (node (lf 1155211) (lf 138000118186026) (lf 1155211) (lf 1155211)) (lf 5033746499) (lf 3211553) (lf 15033368672)) (node (node (lf 18143619768329) (lf 720650711867850760) (lf 18143619768329) (lf 18143619768329)) (lf 119311307530437) (lf 3457387) (lf 119853881704500)) (node (node (lf 55528357437477) (lf 738672807629848598) (lf 55528357437477) (lf 55528357437477)) (lf 69825498701911) (lf 102261695397899) (lf 1008922871475208276)) (node (node (lf 1387172460461703204) (lf 118753162035270) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 8121147447) (lf 105564659515436) (lf 1103472078591655956))))))
set_option maxRecDepth 524288 in
private def p15764 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a0441d45ad80aa16b4272848d032a002c0028a548b5b015422a84750fe9159e2bc8141026e048c0518055082e10642b3883f016203fc033844f0a3611b42d6472d882e106439682470e2d2a8e2398aa2957302d44234aa38246028c02a8417083203fc2d6caa301d115e60a08579041216b42c0c1a3111515e609b8141024201542128419101a205c05881dd04ee2a640d18267156e15e41268580956f048409b880d0282205c133814310422014091809b156b117428d849503d1201616888188b5b04dc0a080550412159c41f80b101fe019c227851b08da16b208fc11f037516b60a08137107e03fc0a188a5024601542d68805018a03ac559c311113916b605185ac9533222c104881494cb07640b68a9890af106442b8a6510fd03ce02f80f295630ae44474445888a026a557c0b10b7620e2556c87f0446222a266c0fb0999047e012811e951f2a3c0a84aab81962aa607f8a9e954f2a3422d4aa5819603a2513c3f1144d09b60f0826c89a7020420b841909a51ff621281d088cf119c3fe4aa38186047a550c523095d2a7e02a80b1024e05440748a7909011336081880c896b144425a4437886e133254ec1a310512a6e1c883869527101c544c4210a1e148c290448f8a06123a269c015023d112e22584d2944f0fec20344db8a46136a288c5130a2121be232809a90b320ac0908816899f148c267483787ee07bc100480383762202400c059083229140ca8a81104d10ce200837f08651a3e0f781fe8c0705041314447888e10822ddc137148d048609f81208b5b105c20c84668acf020420b841900622014233c0cd023d1126296852b1461008e01185e510de067c0d188590fb611060218072831f11243e5404183a6075443540238046061c52f818f102220e402087d501fe16b2020c04100e5083e1688874831f061c52f88111072063c401418788320514107826281df02f422040238046297c03980150082010c41b80ef0b5a2a4c40080f9101d008e52f8a511516008c00a80ef030e04740d18a950f9a1f2402687c7031f03e42d640238046063c077c05f028a03ba0c7ca5114be2a2c0c3811d031e2a520c3c7d71076204c0d180ff0b7504760ea8059144e29fa011ca5f151604740ea805914a2105c0128023004e159c05081490572050404a8a75030e2a5430184170d1a1a3c52082b308cd159e0138023004a297c545811d03aa016452884170832097c1328187152a1a34347856714860acc15c84671109047652f84170832048c131820f023a2a24405812510192a66245819c887b020c20c81b7037606f40b3843c952f142c2444a95833e068c3e94853838607044294837807e010c53487f1106e070c549c19f0bc92a460a2820f01e92a3e2408a8d8a16114a07ac05f01e92a1e02c81a3150d29de02b809b14ee03b2256c52d09592a2e05b80b30f992a26093812b10452a1e0188066842310641f4813b14be084413144598a3a1162520ca4103c928561038a4489830f842108a150a09119e43b87e514fe02cc513444588ba146c22b444180fe00fc04a4437813611142334007890a123421b8441089e13040034a8588c2026a003c00700d52a0e28584bc9503059c0dd4a7f82da065a53ec27f06220a7253dc417071d048604081208feb019c00180e8892f02240f184590a3a125a301c4170fea214c41388851112070c3014a219442026a53cc50b08e129de238850b08c128862318a2101d1079e04d846503ce1276220849c800f001c14c4a7580f201ec4134a738a3611b251fc09b147e113a13cc4250832028405f827894e3081c1328a6e887b075402c84190136290c2308265087a097424482070329294e529848494df078c512819494db146c2424a6b8a3a11ea534c4250832073c0e88a6581062992533c1d114cb05cc0dd44bb8a3612ea531c2c900b604bc04d845d08c210dc21e84c9097a0b4c1bd829694c311f40a94a5f883204ec138825e94bb02f40374a5b8092025252cc05901fe068c074819508e6295e280848a94ab03a4033846d14a7146c22744698a3a11a2528c419149f020c0db4a4d810a0ae2525c4410919292601f806e89f7148c27d40ef841e03ba090c419082e04820c4c189002e063a523c419082e0476040811c948b05b40ca4121819e0482521c1e31483026c24a8a3f8a361172301c34d0c0528f6050826280e701740394a3b8606037a13cc27904bd28e61fd84311416101251bc51f0841283620c841701020482255c3fb1419113622684aa8897112c28b4a3587f210b2518c3fb146128ce28784a18a461282254c52d095128c62078432945f039c10545098a120f8223bc44b08ed136629684d889af14b426b44a38a26128a274c5110a2613a2516c3f5063a0b7417c4a2b81b628a6012818c944f0794512c4850a36125211dc4190475288e120842c897f12fc510c50108e5287e21084f30a26149250ec0c1143701740374a1986ea0b120b2c09f014a05820afc1650142057a502c4bb0a361322224c7e5069a1fba223c5250892128c29084470a1e281250bc42109b22856296851e94270fc420383b71423143c278c52309e10f9e1f383e3141f0dd42164a0d880e10c4505c50d141314b429540d381a6046a204c3f107fe1022503c3f1140b10241eb81fe94070d94209837b05c20d3a202c3f10809) (q (ReplayFast.packedGroup 6 0x208405184170832076440981bb00520ae440d834d102205cc40781a1100a077c03c812300aa108c125857903ba205c108880d103e0ea41cd86a283b300040348821100a20440ef8061101601e4091805503b2078c0cb848d09ca119404d824b816a207a034c001028e204403481e383462052034c001028e052440b813d101a01a4133881480d300040a3881103be052440b81dd00aa01a40cb41df814610640b3816d0376204a034c0550002051c0a4881700c2202c408813d101a02c403481dd090a146c24a81e9153101a603c81dd0246028c20b841908ce123424484e50a161194258809b049e088c40981bb00520ae440d82c7103d00061f480e5000201a40f1824b04860824109825d091618cc21d824301ca01840a58895019608240ee805503be088c0a8819502d2215a0a8c123082e123424484e50a1611d425880ed04a20dfc1c0815102ae1caa319c00100d2078c12580e507d2090c10986328877082412e843b091518ce02a81dd04120974059819b88e6066a245c1dd00c2028c40084850a36125441480b303d1097603081a31052068c41e81a10346082409e846d03be088c42b41df882e10640ef8716849701a412e858100c20974415800100d2172407286330496078c02a848b153202cc34dc1d5032e11ce51281e884bb039400081e300d2084412e84730146015420c883d016607a424c850b0912065c53f87f48d2f06ec41d425d834620f20f1c00101ca01840f1863304ba20ac10888228c6704f40a4883e84bb078c034800101ca09740d1888b042220f212ec0e50002078c125826500d20974245863303aa2a62319c5c900f2048c02a88a3016a0b2c2bcc09b08c2142c24481968937148c28383e089171724065812300aa11c40ca848d09ca11d455980ec88e30754445425d80d20004072841904220974103847108e7075441e447180aa032c2388843059e01e40918a55091a13942328ab9013511c609180a3082e106415c884100520c440dd80ed107611cc0ec8a571489092e45282111099078e034800101ca01841f482430412084c0f1824b087611b420c869b048e1a5a236c1a3112910ee0ee813d00f22104423812300aa105c05a82a50592026c22e851b070e13241c882d8849720d409e882283c7082439681df048e18ca0efc4190e360e0438a40698002039403080a3082e0fa420c88251072084409e821310e221f40348191069a21dc15c887500520c440dd886b04461c5412487428323105c20c872d048a09243a44069800220e409e887d041e0394108887100c2209403c81230146015420c806910d606dc0de886d0166075c0f34151882e106438e874d049a1cd2036c3810e6501a607280011072084443881db027a21f4107886d00c2209403c81230142028c02a80b303ce06f40e081bf0fe6296c428400180d20524036800110fa0534211887b075221d41cd8311054a1d62000c14901fe02c403081230146015420b81df03c6054424084830a16140421d845308e21224231849b0002019c0d18193032220a444a80790196026c00882cf04f62ac2000c0ff0162048c02a8001000603ac12581a30326225404d8311059622c2125c0550496215c0ec8a7e849702c40ea81e882a3048c05880ff02a1078e07f80b102462a3c08f41df80c2048c0cc8aab1051047e02a81a10066019a034c1df00d2047a0efc06900c201b407f882501962a7a034c14d01ca01840a5806d00d221c4030882500da03fc0588123014610640a881df0906092c111850110d6126c0dd81b702e606f44368851034a078a0efc0cb00f2122c088406980c2082441580790b9202c407281230142028c02a8579114601a4016802f006a1fdc44d8095037a0aec54c889f034607541638a4280db03fc05880e500c2048c02a841904ca077c103825d08da082441580790af217244518069005e00d43fb889b05762a6444f81a303aa0b1c51f806c80d3018441580cb00f203fc05880a300aa105c034844f0a3610d4008827b0572227c13f889c900712040a945c9814610640b3816d100515e645182a51139122e20b847b0a3a11fc54d815288db099420c81df040e097407f8871048a09242e441df81fe02c4030812300aa047c4128079154a11b4239851b0a02113c231848b0136077c428803300ce069443641df81620284051805503be019c016802f0fe6025443681c70081077e0ef886c8aef00bc044448b841e21f40a4887104ce21b20ccc0ff0162068c0ea85ac823f03fc0918055023e2a9423684730a361404227848b0332068c0d0885702da07640ce419981fe02c402a8067000a066208fc0ff01620184091811f0b5a13360ea8828823f2a74030c0a3082e10640a18061023e21f214bc1db03a6222a08fc297023e21aa14bc061041e13340a08871155e048c02a807b03b6026c230850b097a0a5c43b8a7d10e90a5e030820f099a028c02a8417057221d413d828106220a5c15088728acf099c0f444cd8242018440844678146106452281951502204a030c1210282018440b81dd026e2034058857907d2084c02a842504ee20540d182670aee2ada030c13700c2119c0588a8b1079119e2bc813700aa119c0d181a1107a215c53285011545119e2bc81370242048c05184170832159c0ee85ad099a03fc2334a558146106452281950feb) (ReplayFast.packedGroup 6 0x88c43881a305a5030e00d841708321cf2054c07900aa0a5c04d845f0a3a11ec0d5801b0002105c20c8aad0af6044c06180cb01e1000e097800303b607544384003825e0a9403c80550136000c21d80a8800701e402a809b08c2142c244845f0a3a11ec22e851b092a113c00d886b1102068c0358003000a044c0ca824503d104be445887f087604ba078c0f11029093e111869c825f006c03c805503b6093c04d827f056a117a087c38f025a04bc45240a988c2142c25e845f0a3a11ec054810f0572227a16ac2cb11690b4e02a809b08ba146c227806b000a15e215ac51d098e0ad215cc12d003601e4006827f0226088c127419b8002015420c825f04c60994103888d10ea068c0cd429b882e293213dc087058509e602a857903462232125c2c9110d006e091801a842308242d641df83be22b416388b083bf0b3416488b683b7075c0ee886c83b3015420c88751106223404181bb0346059c0cb4123882e00041c74061854a0b52020c0b3016a224a00dc4170082006c04282b9116a09ec14088ab054222f416480b505aa2814087401b808222f405a800100aa106400d888900c2026409688a504c6097c1038265112a21f4086c1a30219018602088b900c222d4054c2c700aa09fc054410f80aa02a615282988037010400d8419010606ec43e8173015221a2086c4731489018645c82c7016a01e402a84bd0a16118404d81d311290106030801b0002108c20b8041021a021415c80290042006414080a7058a02fc04883a9031609e408782a5054222a2087c4190e820df439f410d80c201041a6812f113e114c12580cb000210641318207111e074c43b821102da29644214041869a04bc03c8417021a021421d82b9110e220c13d82d3008221fa086c89f116e221405a82cb10ee223c0d1843c815306842f5406180c2090c0008423082e04340d581db021e021415c80290042006413d8281014e0b1405480bf0122062c0ef88611032210444680ff0245043e08681db03b104361a6812f00f2105c086810f04a3021401082b883c71fe40e78069838201a2030c05f048604bc03c800100aa108c20b810f0356076c0ec80850572029c014801904f60a0405482c5017e02440c581df116221d4420888d0596068c03041df825e01e402a82d105a6219c43d88471126068403041d9869a04bc03c8055116e02d4165809b08ba118428d850b099212f445682cb016a015415282d906f60a6a0c3c4230585043e1a6812f00f2043421d82511105043620c8885010606ec0b3817303c5006e086810f030e006c410800108321194452826304be081c1328aa9109a297c44c41af888a022200dc1df010a105c21182b905020b1413d8019004200a421d801b030e043c0868001014e02fc048818b03b209e40d788671146008c4494279913a21844468023837e008a0ecc83b1106221c40982d1054a07620efc01b069a061c08780010832092c44f826304be081c1328aa91086297c44b401b869a105c20c8223086e007c00d80210376077a0c3c10d04f2119445281871131119603c841904462224041843b037621f445c816702e6077443481a1117a015405a82c70af109e602f843708ca22740008187069a108c20b8453010a0ae4053828104f20b12232c34d00be10dc232834d08a6021420b842305720a04162827b00be000405381af1146061c13c41af854a0b4c0d7865288cb017c0008423082e114c042843b057222041408187058a09e40534453913e061c44b4437869a043403c8419044610dc44180830376059c0b981e30877106404181bb0052105c15c41e380aa22dc43b8863016a0b2c0ee81e2886f088c086825184a20b441a680790002108c20b824f010a0ae414082c504bb02fc053424f80aa106444288b7010602d4127425185a20d3403c84170832094404282b9005209ec12e82d30376221a169c079016a0a94531425d8832075c0dd887e84a3015420c8843110a22dc0588083049f06ec152887702e60774431809b034200cc2308a8d00d5092e410834d1035083e02a80ff01d5077e15c888483b3015407f831101d612fc14d412380aa00cc0d2806708a6142c24c81e50ace06fc44040a388ba026a034c26704461aba030c09b1482117428d84950ace22040df885a8003018409180a300aa1094211841900d207640a2813904960004412883910e221f41078079016209dc436826703ce06f40db886b075221ec111839b0e6d00060ec813900d2028c02a84190002077c42680b104a22254133869b02ce05b4127425183be01a4236424f837622220efc24b03b204e403081230146015420b8419049e077c41180b104a209740dd802902ce0ae42bc807d1061097653a882702da15e2128c2d1105d077e127824b03b204e4091805500f2077c1288ab90af20b444204251814610640b3816d0d2d077e0588079049e0004125812300aa09440ef809b04ce2ad2128c0a308320b4444682670d36059c0b681bb1105093e0ec8139034620f405881df0596224a0efc061105201e40ec8139107a092c0918055086e22340ef88928003092c0ec8139028a01a4000812300aa216441f85c9114a01e4058824f0b0215e2127c2d11139092e0ec814504960774238424b83b2051443881d710d9078e0d0857883bf0e6c15282d283b30004030880b00d2))) (q (q (ReplayFast.packedGroup 6 0x1082112c5270841088e2928420842b14141f0421389c20daa008c443002107a621f801083cb10e400841e3886a0042046c0b100aa0232038c12500e1077e1fb868e83b7103c21941bb810606ea0dac083036906e604181b883b3106411c41c187f20c1a0dfc41706b906de20b835e8363105c1b0419b882e0d6a07bc05f01ed01d602e8074812b01fc04a419187f20c2a0c3c3f90609059e1fc830882a3106411b40d38102034a08dc081023504660408118827300043f7413580021fb2097c0010fd104b600087e4824700043f1411d80021f7a088c0010fb1043e00087d681e300043ea40cb80021f4a061c0010f9902f600087c8813700043e3409780021f2a046ca8f00cd01c603c80c7022101be0598a8680db09040e54069827a056a030c4c905ad011e02380da801701a40218061001501a600585bb001604841f48213084a09dc10a406189a6017403780a1148d012606280f901d1010e00087da80830604509403f80ae01644084035827a0e9a016c0a1071d002e0058001023a1f2a005c035113e002c016813d14f500b643888a5069a222c00087dd0186216c0cf803f1116216c21284171102072c0df868c801700d444f88710016222c41f80b7024a21c40ea805900021f7402e80791146018422e851b08ae29ec0508a4900e21fdc0168043011a0104429400b907e049403c888b016e01640ea88a5059e026c231850109c6117428d84df069a1efc2118417081a106445183a900160e6c3a287a707061004218852b0a5e14b4291851f095e141c024822703de1bea024c3bf0782089421083e105ba0daa01fc0c100ba020c20c80c300de005c01f87fd0371010604184250832299c0db403580d2109401a8083083206dc0dd817303a2010405f8167003e076c1f4813904260124524813d027200043ea818f0fde2a543e480590322065c065820902a101a62128035010610640db81bb02e6074402080bf003e029a020c035010610640dd817302ce007c00b80410142012403880010faa1f345458a9500b2099c34d4049803e005c00080710fb101062128083083206dc0dd817303a2007c0de81db025a01e400080f1014e02f43ec80010faa1f345458a9500b2099c5214035825a0fa4024803510ee22140348139027a084c40d8041117101a600087e5014202942128277108629240914035809202840528069027204f40c38097149200d2034c0490142029421283e904ee01a40a38213030e025c1118a49000210643ea87d90f9a1f2413382090e21012600080490fca043c4428223111e109420b82771086099c1c7841708321cd439d806d1171048e442888f084a10640f140a988c6026a034c42504ee02a407684250832073c0918223025e04d41a6884d00d21fea09ac41708321cd4358826703821fc2097c417083222541a686388247105c43f883b1112099c1a686448153000420b84190fae1f643e6818f044602a2024c049023b03b40c3410f830e043601f8a1c81db00fc02e8a5c8187010c50e4061858e026c05d80b9107901260ed812d00f200043ea87e90fae1f6402c80bb058e088c0b6809b08be147424881b1037a07040df87c10fa601fc0248061017e0252030c223082e0e3c03040418412032c0ee8059082e1064111816d0e2e1c6c0ce83810082123204bc0a1014a000452487d680c3108c1d48001082e10640c787ef0fd21f341cd87448083139423a80ec806b0fa41098001082e10643ea87c90fba063c061400b914a20fc21184170752228c1cd87a28003043c00040038a0211aa000c035012e026400580030002015420c88251052068c020808314a206ec0de825f04c6059c5384041800600d404b80990016000420c810d104d00d608780410006209441481d500690106020800100c2291c00184cd104901860878003105220c44128061058e20ca030c1a3000620c403e800b0002015420c809b087a1184413850b09122854131400b8006002c087882a8017105c001800100c20e3c005406180c2076c01ac0030002015421d829b004e0a04506882d105220bc4128a75006a0a8405981a300d6113c28d845d01360b244194113837a0792030c061021e000c41740618002291c0018831000620a40008417071e000c166807d03ae02cc02a800b0136117428d84c900c220ca087c001148d006e25d844e801704c409a8821024220d2001c0410006002c087801b082e1064449887b0346047434e81ad0d49043e08788928153099c39a400b8152002c078824b110503c621d81de8017000c43d80f10226074c000800b08320436131820704be099402a810c8227002c0788003021f000420c8263040e097c1328055110e020c52881bb10f606f40b381a303aa29ba005c00b015303c4001801b082e106443d80a91145002e0788003083221ec44388a303ba020c0dd81b7025a059c0de800a81e3224c001c0030592048c16a40c38446082438b40a98346093a005c07900aa026c230850b0912006c0d18a43032a081c0c840038006002c446819b03aa21d2005c001082e043c001889d0006223400d807900aa075c04d845f0a3a11ec05482230226002c13c8874815301e402a8003111a075c04d84610a1612240ec4003854a006c20b840d0006090c3b387630eca0fcc25540038002105c08782a500f2000c14b80a90186) (ReplayFast.packedGroup 6 0x2a4437824b149606720b8c05d0f8a23343e1816902e205bc277850d06ba10142d3419d824e067410380e7043a09940aa416f82e205bc10a400d80ba233402f88c900a614dc2ce832303ba08245428a771506003414e432380ba1f0c1914503880a0854286410182020c36186854489e70e8c270c8db05462362191c3bb0b3d015602e839100aa0c8c27283cb868e236a13cc3ad079a0b72108c3090a95023618482af04f2145a02ac34707960e2400f84e1054e140c18485170a320a5c16983a100aa13cc058805f132a27444dd80ff024e00cc0b48067011a113c536850704d20774108450793a214160ea81968a07138415383cb0712007c02a856d09e726ec0d089d089c30c8c1c489fe87970e244b48389054e0f2c26fc4bb12ad0f2e4af895b034200cc02f894b079609942b683090a2e0a5c1d084c3024e02321e5c95b03aa02cc0b481a100be05944a884c30796047a225c02100260a421c4c4df09e60aa415684e7014a017c1a384e1132625ac1c480fb0382152c2a2854306120da42258a2c89bf029404f815d01aa13cc15684e7068e137c2a5854507fa0c24287850d0942135c29f820107be0c52280c05f12f203ec4a744ff8a6a028a27cc3fb069913d60d0853a89e713cc191c33906461672279c4e700ba13b61a3892a89d7091c51844e7853e0a94151805d09ce0d1c49344e78042004c14882a3014a0d1c27083890382139600e801301b50c1e287801b894207fa007c3f9085a09042b185510a9e0c24287855f09e2060c1e88306800b003c002801a89330f4424c44e389c60a94154896289c7017446a829f11a5134602f805d09a1138602e8933054a280226fc05f054a264c07f89ae834b017448989b3034a26fa26ec05d05460ab448944d589a6161418e859889a70c6c19785828677125c0ff432b89a60cac2cc833b0b050cae193832b0b09134e2a3854106461512268c4d109a6234402f805d01f2239a269c05f09a2017447d44d189a203fc081894489a3253407d897681bf007400980de899b03ec4c544c7814a027c0ae44c5883208fc1b1842c898703fc081894a86b70d6c29c44bf834614ea25ec05d1236068c4eb44bb802612e600f818c80b7075402d4007800e065a0bbc3eb02ed12de0dd81b503e612d611f81d8896719ac192867a896302fc04a415982b20ea2257c22504ce0d7a24fc24f093d118e11e846287b7187c2db80d70cbd0d6e2a880d70ab10bee20c823d0859080e145820305f60f6c1ef835b092e0802101c4d109aa097c1668202895b0a2c255c3ad0609129e09d846a88a70a2c229445f88be0d7a252c36506fa0d3a24cc17f060d125e12f84a4892b0904041449383da0802248c36d08591236139842c8917143c25081de89130eb416e4403880628ba242c2cd09a9020e03f8083039d120e20a8236889b0ffc241420b889a082a23dc2cd08f5120e1058405089b113428c43d987e2101428784f1046e0f6416e447b8a320d4223cc3d507b60c520bac17507d90e7e501832506f6136c273839e83c701640b481e2859f01f416780a288eb11d41cb839d135511d64fe839b135111ce0a08235023111c613889da88931124286446d94220d420f4c3ad06b500f601e81e888d7020c053446783ca1142232c24101ef02440e740cf827e033c07b446384a607cc0a840e3819a046206ec0e3002a0372230c2e7030d117e182845d85aa13f2101c20308af0f741ad41c186de0b9c0e04433879a10ca229c4cf09e20c141ed82f886a70e041a9444585ce059a221c37f064a0e7a21fc22504ce0daa21ec287030d10ee1fd8404887308fc216430b86ce0c2a21bc4b504d508ae51b81ef095a08aa21ac1ef045510ce03e807b081510c628884fc885f2a24202442189ba1036288840488170eb41b5430b85be0c2a004ca850012065a12ec07f04b9101e1b881b0853329341408a1880ab01340c6401b8532006c02a4357827e033c08c40d386ae034a200c131041203a21f4c13702310f861ba82c08797294c0cb43c98292029a1e3c1530116116423f40ad815a0a421e2c46901b10f0e0f782268783081c10b43bf814629820f4c2f501b1000e00181e8877b0ddc2164283828a03d2056c28307d900e60568039038601dc24b41af80ee06ba02dc0590af1001e02d80068777103c25543b9809a28aa024c1270091083e093820e8333049c0cc43b780ee15da0c7c001031d01ae2078a3880ab0154035406780aa019a1dac41107950e0e20883c686d710441e4436188220f121afc41107850d4e2098352869f104c1a7435d87e60ee21adc3f30775065602c81948533016c14c408980ee022214ec05b0539067602c819c832f01640cb40eb80ae03aa074c05701d1022e03b808a84070fdc101420187ee0802102c3f704090bee1fa82fa85fb0fd417e41ff87ee07fa1a8c3f1080d0d36207842e844f1054113430b88260d42115c415045508a620a822886130fc420542f987ea0be2183c3f307790c161f983b485bb0fcc1db42d98a26142216ac51309e508de29182368147146c05141e38a36078a169c4b9096d0b3625c84a6857312e424942b5897211e214bc4ed09d509e627684c484cf140c27f42638a06130a12fc50309e908562968214849f14b427c42138966084a125c5010905079628e81e4847314a421042378a42)) (q (ReplayFast.packedGroup 6 0x24143f5813506ea123402e800d01f2096c482404980ba0f2a01cc00d00ba00e4024806301f603f448f4063809200cc02f805d11ce0a9c4c64049801a00e402e803300be012447382a50999012600680d500721344019805d01f6156c188892107460d1a01cc05d0072017c47380330212012401c805d006624740e989210746139a024c03900ba247401982c9001a017c473805311f614cc09380b904de018c53c8049077e017448881930a75018e02e805f11ce049c4014039807202cc01982a513b100e601982a50072270c08f84bb137100e6228803900c6003401982a508b200c415d808b127d018e0068033054a017c4c580c51386074c228844f0062014c4f9807d04fe078c0b189b913aa112c180819d05850156099831101d500e601982a1054a27aa019c00d00be00cc4c4807101f62704009801f13da02d401c844f023e06344db4039806601c402f898901b200e44f680b500aa0e8c4f881330596275c4e080530346075427f405580e200cc006805f131203ec4f680b51382014c02a89f102660b2c4eb82b503aa01bc27f844e80ab00cc4eb8071006627b41bc83890496270201cc071062a00ce03880330072278415689de807300cc0068071016600e407d806300aa068c0ea806f08aa12740894063807203ec059803100aa01bc22884590116250415689428073017c4c982ad132100ce08180ff001a01c406c805d0246017c25d81a5006603ec031898512fa00e403389388073017c07d8981006205a40ea80390112099422d8a9707820652033c0a5013e004c0ad815d012a0e94511403380e2003406c810309760694018805f055602d4033844f14e600cc25f8985018a100423889db02ca08641d1820713c604cc0744033897600c402f8981137e031402f8981016a14cc02981a500ce113c53982cf138a075c09880a3058e00cc15d89c8859f017c4c082710432059410383a301d204cc4e7421984e20862155c071139612fc4ef410380e2040c1a3807101b2040c181805d02460e940e1410382060ab415589f6820727e415489fe81b3040c4ce800d020603640384113813e004c089809481b3017c4bc80c501aa14044cc806f08a211a401880d905de26b4010801305520a4406f42b5897a2702137c39104dd0a761b882c2820701c400681030a7109ce137855c834b0b940d281a1136909be1cd8388833b027c00981c70129058e03d816d03c901c602e891b02c601c41ba83ab033a09cc12dc0a5045b027c0ad4221814a0074116811880e301740b1800d00be23ac48d807101f223fc02e83a50fc2048c0e1c0a5013e06bc216407180ba058c48d80a5013e01c40ce81af84e6056a038c05d1252058c1c8891b001a23fc05c8071033b01743f08123141d01c602e805f11d6049c0628913014a014c0a9848108fe29e453580490802081c491826f04b60884116807111e1058e02e832b09d9003e02e88fd12060a7c47f400d801a003c0b1406183aa01820b1c4e502c5066602f805d11d20a7c476416380ba138c46c400d82c60aa400684e512d1062e10481988113070c0444163801a003c272896280d71454184400d80d6019415282a1001a003c02f8323131d01ae006800f054201ac084c3110a8901ae02f84e5128d003e1ae801d002628ec007402f86121672007c00f00d6003402f802f0622252a017c00f001a01ac168805f0212252c4ad8133005e24dc15d896f04fe257c03e81d50166014c5428a83053900be4af80ab005e256c0298013003e068c0ea8171035e255c0de818a8213017446c400f80d60a9402e835d001a017c464831105a2003c02e819d00be232409980530212232c05c82d709920b3c05188d700ee0aec4604109863205342a2859d02120ad428c8308801f0d74010801305220c04035805d054a026c1438319001a029404f83910736232c007816280d70034035896909ba0e441cd84c7129d137602e88d509be017c4a48133059602d402984dd00c1137e4ac81d512b9137603b807d126a0aec4b3406b80d60d7223cc351146608021e5c1350fd610b21dbc0210536297c005435d89ca0d741db896b055a25a21dbc2a7054a25c21aec05d09c22352191c3110ad1074e0e98315862a0a9c15289f4862b27bc15689ec860722bc15488a680670b9405989b3127a00cc0e183b7154e019a172c1a303490b8e2248a2683a7017448d891f054624720b8c1d502d2070c044845b152e065a087c19f00b5040602e81d503a6243207fc02100260fe4148406181460182011c023021d0036272800c81bf269415289a680d70c0c06f4055939a13744e5400d80d6003402e88d500aa05c2035c00d00ba23544b482ad055202d402e88d500be25244b6896b0746253c07f89590a9614cc02985450a920ff4202850f0a1a13c426b8479062a0d7417182e5006605a4233811e801b003402a806b0201092e0d1856a82030a9408041718a8e01942b5410189be256c0d0856a80d7003415382a500aa017c4b989710746254405884c3100e20244ad896100be252c02985450a66152c1878313052a1014286816f01520774035854c801b017446e8055001a0cac1e5400d80ba233402f88c911a2014c27988cb024e040446c84e305920a7c05c800d061e0c4c0b8819d015201dc03e88c10576235a0cec05d119a075446740a9824e) (ReplayFast.packedGroup 6 0x242aa40bb85fa1214102408d8dda1bbc1f980aa81130d6c046401f811202d400f40a58822029432f40b9829e16ba05ac017037502ce05081bb004a0462058c0cd01c102be197833106361d7a00fc01f06e20b1415b82908113007c1b882b7082e021411f8117036610b4044802b01530b1402881d0811303fc162401f86e20adc15d81c90126024400f8085082e06ac158842d07de157403b808902160fbc0d5867d0cf618ec1e680a881131c0c04480a50e0901de08a80a6803f072420b8077015e0d5c04280b1085a06ec50d801f014e0d0409b809500eb01d41cb839d109502c62398141003a029a057c1ab010a0ac408b81b30056164c2b883f70b1e02ae20880a5879a0292046c95312e20e6c4ba40778392023407080768153105411540a5875a10fa03bc417010a01dc21640a3881e0fec217409995120c2204ac81d10f22114450889103161f9a03bc473012a01dc08c813700de0d0404c4077822a058403b806f013301d445d409587ea09dc09b80a7001216242c385830b16135420883cd07fa10ba046c025022e06ea037c31900de0e5c1ce847505ea2552037c06f13f60e644d3408b8dc20f3436f4089882a104436d407590920e6c45f40718dc61b8436f86e508760eb4218836a80df0bd44b9839912a10186060807480bf0f34256405d85c20d4a02dc3f1077501561e681e880a7050c06940498502059a01cc1bf07d608ea00ac07900f610d2003c025002a0632002c0b3000a001a01bc149071500ce17381be8063050c071402f805e00c42fe81810c0d00c60be817f0c3d00be2f285f50306179a007c04b012900361908327065a1e0a004c05f00660024006800f054e0a944ca400f80be017447782a311d9003600784c700be01740048033001a00bc46f827311d900be263805f01aa0a944c184bb12fe06844bd84c30162047c227898714da017c4c181690a09003e004800f00be017401784bb11c100be02f800900ba003c4768033001a239405d82c911c60c64029803b02d2067c29d856d0a6a15a40ea829307fa016c0cb8405090e143428b81e509ae11dc064810702520c5a007c0330012003c02f8039001a0354152802f12f6130c004803300be0a944c3800900be00cc15284bf130500be1ba80ff00be017405e81c2801f017c0cc82a1054a263a004c033009200bc00782a1054a00dc00480df074600c44fd40098066003c15082a5005e271c00680fb00a600244ee4037868e0122018c00d001e03ec0848032801f00bc024800d007200c407c834700c20d141fc83730386003a018c54b00920c64019854506220c4c202850d14120d342a6402f80920c640068287006e00bc07c854b011a01241a3802f001a012401c80f90a960c6401985450626101428784f10a760dd400080ff050e152424c853d1446087a017c049001a00dc017806f050e0c6401882af04c614541084031801a00cc01b802f00de01c2017c049006e0c64019800d097600bc01880fb011201542748210811303ec1d185450622274c27a89bc805f012401b8287063200cc02e82af04c6145426383a312620c44017406386ce0b7c17c4055863203142a3834907420bbc031805480df017407d890280c301741db80c2806f003404580f904de02e40938061006e0f1a030c00d011603e402480390a960fc413785470a6602e4093803305920a9418c80c500a615141498313061e101428a850d0a32123c1698061013200ec037808903c6028c23e81dd04d20552044c05d121d01be1ba812701f203fc02e801f014a03c4462806f085a040404481c9037102960b4810e8133017402989070fa205bc48581d501510186299805302f214ec0d48061034d022e0248347014a00cc01c800d06ea022c07f83b70385022e152805d011600ec04c408b80ba0a9446182bb120209fc07f83750592031403e805d018623e405d839105ae10b426584bb011502960248345014a0c0413d40a5801a00cc0578037054a017405284c7015623da052c03901fe02940068033054a017447b80af006e02ae47c84bb11ea067c0b840a580420a6c052809f035e283a037c127018a014c0378152814702e409382c900de28840aa820904d1026625d88f48117017402981e5011602640b6816b120d026602e890d02d22422045c01f039206d2044c09f002608fc04a407787f20d02037c48108fa29e4051829501d5002609380b1018a01bc0d181d5089e2a345398a6d041e0a54004407185420a9401880c500a6037c4cd8089127601dc05584bb132e05a4038811f0526119a044c0890976265a044c99b0062014c0b482bb1362267c03e827f08ce01ba038c169034202ac08f844f14e629b40758099032d0126006804901f614e2031c3c508dd01260068049006603f4186404980c6012402e8905125e09bc2a3806786ea0eaa024c0630066003402e892f053e0b24493807100ce0224045813100922492045c0c500ba014c510807700fa231c15d892c8113017405d8916809301740448375025623cc110804880cf0174019892f0072003406280630592019c48a80a5040e08241308924811300e4019800d018a018c02e892f0592019c0b2407180ba24540ea891680cf017448a805304e2245c49281d50176082409885331441018e02e800d01f22414052809f02ba003401c805d01f2)))) (q (q (ReplayFast.packedGroup 6 0xda4009413f86ce0da437d413386ce0da43d3413188220fd43d986c90f560f3c04541038306054a04fc41107ea027a07dc37501d7293414c83a9003212c2062c375074d00861e683cf0d51007e010801f0562180433086170cbe0f3c03ac18300e902d624b8204814f103c1fd80f681130c7c19987588043007c01086850c46182c0c1868907a20ac403ac3ad011100861b8801f014e008403a83a706321a2c3048683081e0fec0c183d10266101428784f1094208140ff82f708ad01d603a86828157051420440758cfa1a2c30483690662103c1e8813280430dc400f808501d600841d38319020601d2044c0b504f101d61d486490abe01d2010c0eb014e007c04480fb0562008405583690d02181431583fb030607b4183840481570fd4095402187ea0ac4055818302a60da432380c5004102ae1fa85ff0c0a118c1b480aa81d7029c1b8801f01d60e9c1d48319029a0404081c3ad079a0c24074c50f09e203a2080c6870c0e0fec202851905a609b42fa40eb811203ac07dc31f066219a2075c3cd082204cc1b486810c0a0fec0c184050a1e13c4250805505ee0812044c41107ea19ec343860706d20222053c0a70c4103a601782dc814f007c158861f0bfa03a4053827881d30eb41e680b589de093c1af40a986d21872053c17f0bcd01d60ac80a68043118c0d580750041029e0ab80a6813f0f3411184a30a2208041eb835081130fec1e780b480ef07b40ff4071863e0cc43c8403987c610b200fc01306c608fc00f8039022a04c40388559011101c61b18369047e021409f855d0111007e15b801306c6045c11f80850366027c05480710cca198c2ac80a700ee007c12182590cb204043134071815202140098363047e045c15b81b3013e106c20e807101d203aa038c5970f0601dc03840eb8356021415887850b1a1bac3c083fb014e01dc00f81bf04b20b6c39281ed0efe0eb40758020815302140098363047e045c15b81b3013e10641b480a901f6288c1f181bf00ee03a42ae40a9847e045c0d9809f0cfe158c054807081f7004c1b4808506c608fc08b82b70366027c20d841d02060ea41f380fb037d040e30e855d0cfa1a04053807707f6007c0df825905b619a4315831f03da19ec081840482670fd404c411b87f602d208bc2ed022e06fa07bc3f7085d007e0df83eb0969004e00f823f00260af40e740b1879a08da009c013047e007c058814101ed02c611f80b102a1004e11f801f002603de11d80b187ca047a009c11b003e08fc1b88039022a004c2ac823f0113021407b4013810a007c1b8823f00720454098813f0266004c058855d09a605941a0808882a710441d683cd0297287c16e414583da0c1a09fc23f075208b407b4133803e08fc04283710072045407b413186e208fc20c8085144611941f181cb039e06fc04981150972029a095c411075a0f3425740f781ee029a094c37707f2047e20c84388093021401580db0091046e08d80271499044e18c843c81ff0fc41f9870881fb091407e40f9882e0ddc1fc8438801300242c440e581aa0802071c3250ee902ae0d580aa80430f34205401f803e00840dd8029149903661fd8331084201ba069c0d90a61033618f83330eb902d6198842e814b103c06940a18f7a1eb4207808a811b28dc26c834f07021e4a045ca1700dd01d627e84a3040901be16f84a4804306cc00f8a4d00320634158801f022629340108281004e00640708075047e074415e80850122029c0378071847e10641d4842d094e047a037c23f03a202440d981ab00de053425384b7042e01c404580cd07ee02ac3398685073e19aa045c64b0d16022c3d1872f0f2609241c089e8811719d4344839f0cd901c630e861b0c460e7c30c406f835601bc0a5824304b2022c1fb808d014a1e343c5877d00e21e02046c3f701fe02ac07c408b81c606ac05a86ff0e0a1c34387807186fa0b8a037c1b3035603940a284b5096e07ac03883f700de0294330406f87ee022c04680ab0cf601bc3428687014218b2046c3f701561922045c64b0d1619f40378689014218ba038c0e302520234038808b00de1872045c0ab0e161c2405086d280e3022c36e806f00e104a637786e10e0a1c3436a870f00de0286124844c80eb007c0d9823f00ea074452680958032063203ac01f149a009c08d8137027e028411a8019047e106415882bd02520ea409583a9035610b450d8095068201d4066412b803210b450d8095068201d433e412983560ea421683ef0682286c04a80750e0a02ac3814113847e293401080270032044c09481d103660632094c419010a024415e80a71446095408fc3e50969044e11a811b026e09da087c4490809042e1fe86f882130a2c51640b58156187a00fc01f02120dc40df83e306e2105c21681c9016904261b881bf07c6105c21c4107859a0802081c50f075a126a07cc6870cf61a14198866b01f218b207fc0ff0f021e343c587770e4e040619280f881ff1a2c33e8689066219b407c862e81fb10dc20440f983b6282c204401f81f2007a06cc511144d02a60d98117047e0dc406c409f813e02a207dc11502b503e61b880e881d70b6427e40e9868a0e9a071c3f107ea1bc206fc137014d036603b80a98056024405440d3846e143c51340cd87ee02ac33d40b586e20adc05a82910589031606b85b48183) (q (ReplayFast.packedGroup 6 0x10940e58022808f0fec1e8804682e30fe420b836f085905be1be84f882db056c140800a82971a9c34981830d21051e0be817f0e1103d61b98a3480af051c07a401b80ae0164106401380360f54009401b80360d42038c3f700e104de1f983d907aa0f4c0a54103875a097c133810305b90466120827680a301440ae400583aa001200ec1370232007412e403386de00ca0b5c41503de08520b4c4a1082a07bc10a823706c60122081c10302f206ac0e5412b879a04aa081c3cd0205059e1e684aa82cb0dbc230416386ea0ea20b0c79f0ee20c743c7415982b21d3a0abc1ad02ae127c1b040cb83de032a0aec08502b905260a481d88197091c11440238222002c01180ca808b0114039415d850200aa011ca4f0045056e14d800a82b31d2c122873082ab091c135415387f6082c21d414182aa0fb2074c14102a5036607480d882af05f40ef415583ea07dc01541538e72093438f4145848e089a0a0c249048e1c6209fc48b144d034e06984f882671dbc194879c82630ccc19f85d8819b03343aa83290eed011e0c1804682570eb41af411b881e10443c6410182020712009c01305b9045e1468166821f0fec087406b85ba097c035407187fe01c2089c3d1079a1ae2081c3ad06c103fe0c080fe82030ae427b40ff80ee125c24440f986761222075c3f302a5028e1f880a281cb0ac414382c0815f103c20887bc8113035c2ea400d811202bc07485dd001a1de2044c0eb01120392075c7730f060ca43a940e58ed20c743ca40e381c6171419686f281c70cf419285c281330fc404c40d981b20cb419f875881b3173c19485de814f0ff41ff872880930b6c1ef8048811b0ff419480f680ab0e0427c404981ca059a023ca270037284c28783dd0035004e1eb833a8013004c0048048804308c41f640098042004c1b78009056e045c20c8085008e0a3c01581f905ce0fe41f6404d8d060f44304404780260dbc08b82e702ce011c162404984a20ddc5268029004e006414280488043004c026805500260ddc1fc811f00420234383804d08221aac1e7870106ca0ac407f8a3709b2280c37b408d8042013405380b507ee023205fc18303021a42053c0130252029a05ac67f06ca19da053c3f70042013420882b10f561ecc3648365079e28dc26c8a030f3100860098129004101060da823a8043004c020804d00aa0fc420882b10042029c09583f1014e28dc26c86fd0e06280c37a40a78c3a0d9430d407587f20ddc17d404180ea0134009805500820fc4046c2b1025501061d683cd011a0fec02080a706ca17c2053c0410be5023634083650cf101d6009804d00ea01561bb83f900a901d6026801306ee0fe408f806f01f61a1c25980a680df19cc1b2867a80ab047c1bb80ea809b004c1fc836f05f6004c173836f009a01bc311808d083e1a14305818300aa0ac41b782e7037e045403a834680ab061c0e0828701aa0152046c04d00de188c1fb810280eb0eb4046406f809a0ac4037841f017e02d432480750bfd02d6026806f017e107c009836f0562038c06c850f016a0c24074c339067a16ca06cc3ad01b1038e1b780e30cf60ea41d3814d06320402071c6510672038c20283fb0d0d038e287802f09420b9c1fc841903fe07ac1f640b581c60e9c026806f017e004c173836f0562107c0718187050e070406a8055030602d435983290d75038e18c80b5875a038c1844055816a015205fc41f0c3e02fc31283190c3e0eb420f80e9087502fe00982e706de061c14383ad0562117a046c3a902b602fc50c828708bd01be026806f002603ec173836f07e2104411184a30a220b5404680f90632061c143802f00a90236328808d06320ce41d3867a81f70f341e7860681f3029c503809f83061832046c0a70d0d01be1f8804d00260b9c1b784110042187c1d682230a220b5431283fb080a044c182404d81f2004a00fc36f05ce01440268166802701bc330806f0cc6007c1d683cd00260ac41ba83a70632027c04640e38a1e036627d835e811b01bc332401f80de197a009c06f011a007c009865b056203641b2865c81b30fdc09540a1879a11b42554013803e01bc04684110ef61e243c3877f06ca02841e780130d6d02861fd80e301ed023630b806f811a007c07d801f00de19d41b38012811b01bc00f814102620ac4099811b011a1b343dc87b507a20282046c2df081e0fd406c87b10d8e0f44046411b881e04c41fa86c30f521eb43d183d1023504ce3dd813107ea1ebc38786cf0f7a1edc20983d103060cc422340a187ea0364050413186ce0da43d1408b86ea047a037c01f00de022c07d41038c16040c342408b80de007c158808b06ea0e9c18c8013083e0d9c3398677075a027e1fd835f081a13f2045c01f00260d9c33c407183da140a037c141003e0ac4099808b027e0d9c20883f500e204c41e68a3709b201bc33f407185be0d9c20883f507f6036403883cd075a027c11180a709820bd416a814480e31b141e78071014d04fe09f841f06d21e9435f87a107f6060c1d68a12827f19dc20883f507f604fc1e683ad013e088c05382f105aa0b6417a814583fa015209fc6c10f420f3c19880a6811704fc0a2802108220fd40aa808b0e0d055606c861c828b04fc010841107ea1bec08d870082670ac409983f502561a1a0a0c01f0282004c1b386708283) (ReplayFast.packedGroup 6 0x3aa054c1a5083e02a40c38149034100ae2038177005502ae04b80c281330fdc241406b81ae02ec10140278296009c0a380bf0d55009e35381470d91008e10082e3013203ec3654019803200a420c80ab020a009c0dd80950045009e00c80270052057403541058832054a055c41901da286c51e80aa81fb0f3c0ab403b86ea00ea07bc1dd02c102f61d183e9017903ce07681d081a30df406840c58352045a051c1cf03a205cc062409f813e028a042c08503e103ae0758620810b0214089409580520252073c17d0c49039610d81c481c706042fb40d186fe199a031c28b00c5028e051817f026d027e051809f026d00160d18004813b0274105400585920012067c14307190336066832d0652175a066c2090bc50326170816a818b094c0dd40c193ca279c152891880c70ccc03140bd86da06fa016c373005a0792042c41f079a0f4408486bc80d3021404e800e805b00b403440498092198a058c417092102ae211816d0589025e0928127012e048405e40a785a20b2c4944077952a03c2038c0cd0f361e2c18e876c80d704bc08e829f024501261b38676806b0dd40628035071d00f62f883670bdd00ee27884fb02ce0394095401b88220fc405840038006006c02481b10ba5006e024832d0cda000e00185b10092000c19686288007012401d803d00d6081c1ff83510a1e128424983db07fe0d4428784a10926065428684a903da006c001406b80d616fc19485c280d70ffc1a8850f09e20dcc18c81ed08f203540c8828702ce015e3358329018100f606c80488077012401d832d031900ee01d8049065a0c641b983ff06a2143c250866b01420a1c0c880d50926186201dc049067a0cdc32e80570091000e01d83510a1e13ec20883f1075a10cc050817b0936032413e80030079015e19e832d07fe0d4428784a109e2104418c80e30f22124c06a80a680930124317804907fe101428784a10c4201dc2fb81810d050126024860f0c5a17a41d683cd030201aa024c3ff043a101428784a10092015c1ed84930c3d015e30f83ff080a143c2508077005e0ffc20283f90a1a12a402b8373023e072202bc15f029e0d1c4d0404980e2012410e83ff080a143c278827900ae02ac0b3828709f60f8405cc2b1025502ae0af80b903d1015e0c080f70bdd01261ff84050a1e13c40b3828704f20f34250841107f2012402b83730156047c01740ab87fe101428684a90155015e10e815f017203f42d7802f01721864073810512ee035407980cf0506015c0f580d1096a268c36b837b0db101c632483ff080a143c25084f104f201c43098181092606bc2de407183260d8c038861283270f34208809881ef0f34204850d08220ffc0f6819301ed01260e18363009102ae0558071039316dc3358649039218f2055c6190c2616bc0e48610809302ac14383b3009105ae1fb816a822f0ba408b416987ee05a20dbc289075e0c120a7c6490b6e053c33d40b981721872038c3090a1e12842788411075a01c40b340a7879a059c053828706c606420d8c33f065217820c9c3f1075a02841798214814f02640c983fd07fe029c19e85c6822b04540d881b707d6050a0d8c115036103ee1e787ba809b03ec02641a5841a069434f420d86d217ca054c0a90c2d00c6173836f0061082e1b8829d0336023c01540ad858202b41614209867e1d82103c2070b820cb43744207863e0cdc2e142058486056a100c40f08221eea0c3c19d0cf5054e32a81870cae18d42d981530c9d040e1e68102830f1c8c39087130da2061c34c419f8c2a067c2f640c18ed61744196875a80e30a1c024c04900e102060608080805703040154051818201420a0c0c102810576060815c83ff030423541fd818209720fcc0c1079107de1e6865283eb0de41a280c483e30f441e686b483df103c32b4105865a04120f5c36f088907a61a189a083cb0dcc1d340bb883e02ea06fc6710cd20e0434040818102037a0a8c23f02a100ae17682eb005500d601a83aa800b0a9400241e187f20ef20bfc69502fe0604356410187a207840bf8100801f0b0c00782c081f31a1431185f9030208fc32081ef01f21a220f1c64d0cfe053c2dc41ad885606b20eec6650666195a0c5c18b0b71076e0f7818101f1011607680450589075e120821e816702cc0e640238832008a08bc377022d03e61e680f881b709040e8404f81b60374027816483a70d6452641c9848a0722082c0e7020907260f88402814b0fc405241c5848209d2098c1c5065204c20e2c1c5065a0cdc3a841c58b960c7c2e641c387fe064e1f88a9282ab0fdc112823904be0b340c982dc821f091c051843b021e14641ca82d302a906e612381da835f035c32140ad809602b20b8c24102e1040608082dc820b0c2408284770a2d06b616282c3050229320d4c0270032036a0a9c24d03e2039c1968152834f10440d34159867e0ce42ed40e981d205620d3c413082a1d1a0ccc199117501a61d58069074d06961b485ee81ff0f3407f410782ce028427b83d7020d068633183690cfd067e20f8148833b0da432f4199854a22ca0cbc687030217ea0cac3ff08f601da0c9c3dd03fd05f61e8817c831b0cdc32c408987f21d5c04486e68317198c06b8622830f060409f4183850a0d545264031880e00c40cd417d8306004a0a4c1810025050e0a181488047))) (q (q (ReplayFast.packedGroup 6 0x180c00c8a69053603b40c7400380061a1200fc003003d00fe00185b8807b000c024403b8006062a019c00301f100a600180ae804f000c05a4025800617e2011c0030c150086001864c8037000c32040158006188a009c0030d25004600186a0801f1a24001c00f00061a1c3358013001e0042009ca270a1a282402a80448023001431e861f005e04fa001c00f0d0e004c008801500060de4069401583ea034a008c013002a004406b801b01b6015c04980770081005600a800f004202fc3244021801e18f200dc09500ae081402d4015808e004e007867b144e1434504800f0026005431e800502de011200aca270a1a282400780150c9206e43354015883e289c28b82970a1e2a84007861f027e05e403681ab0786090c08c814d088619aa009c00f144e143450480130c7a0294007819d00de00940b886488027003c052800500dd00462fa800f80420fc4014850f099e00d40078419047e00440098057000a00cc0228063002a0f34330401588a6046c11b4013801e04a401040118042012c007c0290a1e13ec27880150046059c143800f0172009a007c00f004600a428784f1006a017c31b400f804600a4287801b083e0084007801309e2059c143803500be05ec0c281b7002a105c1a58aa1094220dc06a81eb015201743218557002220dc06380cb0cc9004605483910426004200dc01b0047003c014850f094218fc07181de803700a400d850e802b00d400780290a1e12842868045034e008c0ef803b002a01841d8808c802b00ec00780290a1e008c00a866c8077003c014850f0942008c0ef8181008a143420f803b00c200f4014850f09e20c14143800f0a1a05a41fd866e80770eb42fb4023801e008c0c085ea804700a428784f104f218fa007c0290a2a008431081030052143c2788621001e0f340108241047e008c01f803b0c3900fe309803f021e1842010c0210c1200a428784f1005e09e2030c3fd019100fe0cb86248063030c04b811101e200fc05b803080bb0dd402e4039807202c202ec0391445015e01c8a0e80a700e4216405180720bea027c039023d012e01c84c4808f00e404540458ce6011433b80290a1e00ec33a4045803a19dc0698678808301cc08840398072109c0224039807200d402082a7055a22ba020c039006a1f9c15187e080730fe401c803507f20d140cc4039868a1faa01ac6510caa0fc40f780290a2200d40fb8222806b067c32a40338666056200ec01d01be0344337403183aa00b200ac3cd0131004600a8010805b00540f3402b83f2058a013c03103d5005e19a8016803f087c00f40038006058a00fc0dd02be078c00f4015802a15942b08027086500562d28565002a009e27e8511005100562b2802707aa0f741a8850f1542136c00a807900fa01ec2d481450afa00142d0805d0b35009e03e807b076900560168565005600540138a270b5500ae00a8565144e00b40158574805b159400a8a270b5100ae0c08565002a289c2b740158aa6143c01584fb154200542198560802b001400a402b8a1e13ec26d8aa1005a0054219802a802b15cc00a857c805b01e403e8419047a00b421985a3061607842ca402d847a106403c807d0b420c2c0f085908057188400a857e8053008c184402784f21174219402181ce289c28784f1008e06f40104025821e0e4c2754021805e003a00fc18b1299007606f837f0041000e120815f047e0074012800305ce007c51480bc804b09040af802d003a0ee40e0401d8482057c11f801d000600cc1c283a303fa07340e081bb004a013a001c1ad084a09040af823f07f201fc0fe813b027a075c062809300c2293401381e505fe0504001815301d20302013c24107c2057a00ec081003a02ca011c057004e0f3401180a50199009e0d885b3065a193a011c02301b20c6401a4023804604cc013865106521e5a013c319004601c40b282870382035420f83fb144e143c278830507ba11e431040238632015c01183fb01420a1c0b2813080470c6407b81c102ca0354143810702160282010c37b0cf1005e145806a801f09e43104009857e036a003ca4d000b001c0c48417002e001415b800903a6060c011800f03e60fb2007c371002e001400482b703a6008c17d80030c461a24342863101fe17e2002c007000a0dc4034400586e2001c00b800f000a066c0bb809c800b0dc416182c10096005c003802b01de105c0298021085a00bc43287cf10aa217c002884e804310a4010402388520f9411d4017802e10a401480090306001c20b81750369005e20b81e106e200a40038039085a00241bc82b7056206ac02883e50082005c01280e103b2090c14882c501de12c403383190046009c3ff885d10ca1f3c154808880470b8c184850f099e13ec011841f07061a2a011c023010a027a028c3e5019d00e61ac8008805300a41b88417085a08cc20382e7045e02b2014c29d000e0dc400782c1011e0fe40da80290521001e1b8823f000e045401c81d1039602440ff4039800e0dc411f8417085a00e402881c7053901461f2823f0106073c0a8809103f1001e01c823f06e2105c1ac8007085a08fc1f28143047607fc0488050800f00e41ac823f03f6050c11d81ff0122001c0e8403980120dc420b823f0072066a028c23f039e074416281b300a1035e22080f2817f091c02d40bb82aa) (ReplayFast.packedGroup 3 0x2e01380050013000c00d8025002a076c00740018252011c00f8495001201740008a690122024c0158271143a010a000c00900ba090401c80010232002c14c803b01ba043404d4009800200d40018241007e0d2400680d7026a014c01d80dd11b601940098011002e0a2c0bc800912c900060b88001070e007412081e10482035c09c4001803205c41208265037a03d4000802d04ae028c1c780ed008604e45488271014e00c200cc171048200dc00c80f4805b03140ad4019801e039400c804504ca06f453480ed149a010c08880f1025a09c40ea805905662a2c055802c806f05c4022824101ca00dc1bb805100a6)) (q (ReplayFast.packedGroup 1 0x22002c009000a0d8c007804f00ea000c06283ad0042008c00382c3010e04040124005804a000c007803d00160eb401c8005003600cc01180fd0029) (ReplayFast.packedGroup 0 0x5200040028003009a00bc05d40018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15764 : (runProg 6 (evenMask 217) (s15764,get4 s15764 0) p15764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h76 h78 h84 h88 h90 h102 h104 h107 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u113 := (R u119 (R u116 (R u115 Z2640 115) 116) 119)
  have u123 := (R u119 (R u116 (R u115 Z2644 115) 116) 119)
  have u99 := (R u119 (R u116 (R u115 Z2645 115) 116) 119)
  have u83 := (R u119 (R u116 (R u115 Z2646 115) 116) 119)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u120 (R u116 (R u115 Z2693 115) 116) 120)
  have u124 := (R u120 (R u116 (R u115 Z2697 115) 116) 120)
  have u100 := (R u120 (R u116 (R u115 Z2698 115) 116) 120)
  have u55 := (R u119 Z2825 119)
  have u117 := (R u120 (R u119 (R u115 Z2852 115) 119) 120)
  have u127 := (R u120 (R u119 (R u115 Z2856 115) 119) 120)
  have u103 := (R u120 (R u119 (R u115 Z2857 115) 119) 120)
  have u87 := (R u120 (R u119 (R u115 Z2858 115) 119) 120)
  have good : Claims4 f s15764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6116,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z7827 u99 99),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u57 Z3030 57),(R (R Z4927 u14 14) u78 78)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z6460,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1692 65),Z3471,(R (R (R Z5041 u14 14) u78 78) u127 127)⟩,⟨⟨Z553,Z6787,Z553,Z553⟩,Z2173,Z3823,(R (R Z5395 u90 90) u124 124)⟩,⟨⟨Z879,(R (R Z7220 u83 83) u99 99),Z879,Z879⟩,Z2413,(R Z4467 u127 127),(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6224,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1447,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩,⟨⟨(R u71 Z320 71),(R Z6582 u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1822,Z3564,(R (R Z5155 u84 84) u124 124)⟩,⟨⟨Z651,(R Z6845 u28 28),Z651,Z651⟩,Z2246,Z3874,(R (R Z5448 u100 100) u114 114)⟩,⟨⟨Z973,(R Z7449 u28 28),Z973,Z973⟩,(R Z2479 u64 64),(R Z4627 u114 114),(R Z5817 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6324 u99 99),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u126 Z1541 126),Z3326,(R (R (R Z4977 u14 14) u78 78) u124 124)⟩,⟨⟨(R u71 Z365 71),Z6713,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u102 Z1971 102) u104 104) u118 118),Z3649,(R Z5286 u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z7017 u99 99) u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R Z4002 u76 76) u100 100),(R (R Z5531 u100 100) u127 127)⟩,⟨⟨Z1079,(R (R (R Z7590 u28 28) u83 83) u99 99),Z1079,Z1079⟩,Z2738,(R (R Z4789 u76 76) u90 90),Z5956⟩⟩,⟨⟨⟨Z141,(R Z6376 u99 99),Z141,Z141⟩,(R (R Z1604 u87 87) u127 127),Z3385,(R (R (R Z5017 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z6750,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R u57 Z2095 57),Z3749,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R Z808 u78 78),(R (R Z7132 u28 28) u104 104),(R Z808 u78 78),(R Z808 u78 78)⟩,Z2346,(R (R (R Z4107 u14 14) u78 78) u117 117),(R (R (R Z5679 u100 100) u107 107) u127 127)⟩,⟨⟨Z1193,(R (R Z7714 u88 88) u99 99),Z1193,Z1193⟩,(R u57 Z2948 57),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z6002 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6151 u104 104),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1358,(R (R Z3094 u28 28) u64 64),(R (R (R Z4933 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z268 u14 14),Z6484,(R Z268 u14 14),(R Z268 u14 14)⟩,Z1715,Z3501,(R (R (R (R Z5052 u14 14) u78 78) u117 117) u124 124)⟩,⟨⟨(R Z572 u28 28),Z6794,(R Z572 u28 28),(R Z572 u28 28)⟩,Z2187,Z3837,(R (R (R Z5406 u90 90) u114 114) u124 124)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z7250 u28 28) u99 99),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R (R Z2449 u103 103) u107 107),(R (R Z4498 u100 100) u117 117),(R (R Z5778 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6252 u88 88),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1470 u30 30),(R u126 Z3206 126),(R (R (R Z4957 u14 14) u78 78) u107 107)⟩,⟨⟨Z334,(R Z6612 u104 104),Z334,Z334⟩,Z1831,Z3572,(R (R Z5202 u90 90) u114 114)⟩,⟨⟨(R u7 Z714 7),(R (R Z6864 u99 99) u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2250,Z3879,(R Z5474 u107 107)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z7464,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R (R Z2504 u104 104) u128 128),(R (R Z4691 u114 114) u127 127),(R (R Z5824 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6334,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1560,Z3333,(R (R (R Z4985 u14 14) u78 78) u114 114)⟩,⟨⟨(R u1 Z396 1),Z6731,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1984 7),Z3689,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z7046 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z4026 u76 76) u114 114),(R Z5565 u127 127)⟩,⟨⟨Z1110,(R (R Z7612 u83 83) u99 99),Z1110,Z1110⟩,Z2744,(R (R Z4825 u76 76) u127 127),Z5964⟩⟩,⟨⟨⟨Z163,Z6392,Z163,Z163⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3413,(R (R (R Z5022 u14 14) u78 78) u107 107)⟩,⟨⟨Z514,Z6756,Z514,Z514⟩,(R u121 Z2117 121),Z3760,(R (R Z5373 u90 90) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z7153 u99 99) u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u62 Z2360 62),(R (R Z4154 u84 84) u107 107),(R (R Z5691 u100 100) u124 124)⟩,⟨⟨(R Z1207 u56 56),(R Z7738 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u121 Z2960 121),(R (R (R Z4906 u14 14) u78 78) u84 84),(R Z6012 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6184 u83 83),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1391 u83 83) u123 123),(R u62 (R u57 Z3129 57) 62),(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨(R u102 Z289 102),(R (R Z6514 u88 88) u104 104),(R u102 Z289 102),(R u102 Z289 102)⟩,(R (R Z1762 u100 100) u114 114),Z3519,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R Z620 u14 14),(R (R Z6808 u28 28) u83 83),(R Z620 u14 14),(R Z620 u14 14)⟩,Z2207,Z3860,Z5418⟩,⟨⟨Z919,(R (R Z7273 u99 99) u104 104),Z919,Z919⟩,Z2454,(R Z4567 u114 114),(R (R Z5796 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6272,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1479,(R (R Z3233 u55 55) u64 64),(R (R (R Z4964 u14 14) u78 78) u124 124)⟩,⟨⟨(R u7 Z339 7),(R (R Z6636 u99 99) u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1871,Z3609,Z5227⟩,⟨⟨(R u7 Z722 7),(R Z6875 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2254,Z3883,(R (R Z5508 u124 124) u127 127)⟩,⟨⟨Z1044,(R Z7474 u104 104),Z1044,Z1044⟩,Z2567,(R (R (R Z4736 u14 14) u76 76) u78 78),(R (R Z5839 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6352 u83 83),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1578,Z3352,(R (R (R (R Z4996 u14 14) u78 78) u100 100) u114 114)⟩,⟨⟨(R u65 Z427 65),(R Z6738 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1995 7),Z3712,(R (R Z5315 u90 90) u100 100)⟩,⟨⟨(R Z779 u14 14),(R Z7077 u104 104),(R Z779 u14 14),(R Z779 u14 14)⟩,Z2320,(R (R (R Z4058 u14 14) u78 78) u90 90),(R (R Z5663 u100 100) u107 107)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),(R (R Z7623 u83 83) u104 104),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u62 Z2790 62),(R (R (R Z4843 u76 76) u100 100) u114 114),Z5975⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6416 u83 83),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1638,Z3425,(R (R Z5029 u14 14) u78 78)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z6772 u99 99),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z2140,Z3776,(R (R Z5380 u90 90) u124 124)⟩,⟨⟨(R u1 Z827 1),(R Z7163 u104 104),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u126 (R u102 Z2382 102) 126),(R Z4274 u90 90),(R (R (R Z5707 u100 100) u124 124) u127 127)⟩,⟨⟨(R u57 Z1248 57),(R (R Z7751 u28 28) u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4913 u14 14) u78 78) u84 84),Z6044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6208 u99 99),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107)⟩,⟨⟨(R u7 Z314 7),(R Z6560 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1788 u51 51),Z3547,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R Z646 u78 78),(R Z6839 u28 28),(R Z646 u78 78),(R Z646 u78 78)⟩,Z2242,Z3864,(R Z5429 u124 124)⟩,⟨⟨(R Z941 u51 51),(R (R Z7416 u83 83) u99 99),(R Z941 u51 51),(R Z941 u51 51)⟩,Z2461,(R Z4594 u107 107),(R (R (R Z5805 u107 107) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6300 u83 83),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1496,Z3319,(R (R Z4971 u14 14) u78 78)⟩,⟨⟨(R u7 Z343 7),Z6664,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1923 u103 103) u117 117),Z3620,(R Z5273 u117 117)⟩,⟨⟨(R u71 Z736 71),(R Z6910 u99 99),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2259,(R (R (R Z3974 u14 14) u76 76) u78 78),(R Z5519 u124 124)⟩,⟨⟨(R Z1074 u117 117),(R (R Z7526 u28 28) u104 104),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R Z2584 u52 52),(R (R (R (R Z4749 u14 14) u76 76) u78 78) u124 124),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6364 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1591,Z3373,(R (R (R Z5012 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z462 u14 14),(R Z6743 u104 104),(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z2055 u56 56),Z3733,(R Z5333 u90 90)⟩,⟨⟨Z804,(R (R Z7100 u83 83) u99 99),Z804,Z804⟩,Z2336,(R (R Z4082 u14 14) u78 78),(R (R Z5673 u100 100) u107 107)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z7692 u28 28) u88 88) u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2942 57),(R (R Z4859 u76 76) u107 107),(R Z5988 u88 88)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6430 u83 83) u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1658 u88 88) u128 128),Z3439,(R (R (R Z5035 u14 14) u78 78) u127 127)⟩,⟨⟨Z547,(R Z6782 u88 88),Z547,Z547⟩,Z2157,Z3801,(R (R (R Z5389 u90 90) u107 107) u127 127)⟩,⟨⟨Z864,(R Z7195 u99 99),Z864,Z864⟩,Z2401,Z4371,(R (R Z5759 u107 107) u124 124)⟩,⟨⟨(R u121 Z1279 121),(R Z7799 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124),Z6080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6120 u83 83),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1312 u28 28),(R u57 Z3034 57),(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6468 u99 99),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1694 65),Z3472,(R (R (R (R Z5043 u14 14) u78 78) u114 114) u117 117)⟩,⟨⟨Z557,(R Z6788 u104 104),Z557,Z557⟩,Z2177,Z3830,(R (R Z5397 u90 90) u114 114)⟩,⟨⟨Z882,(R (R Z7222 u83 83) u104 104),Z882,Z882⟩,Z2423,(R (R Z4478 u100 100) u107 107),(R Z5772 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z6236,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1461,(R u126 Z3198 126),(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124)⟩,⟨⟨(R u71 Z324 71),(R Z6584 u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1823,Z3566,(R Z5165 u84 84)⟩,⟨⟨Z705,(R Z6849 u99 99),Z705,Z705⟩,Z2247,Z3875,(R (R Z5453 u100 100) u127 127)⟩,⟨⟨Z976,(R Z7450 u28 28),Z976,Z976⟩,Z2487,(R Z4635 u117 117),(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6328,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1553,Z3327,(R (R Z4981 u14 14) u78 78)⟩,⟨⟨Z387,Z6716,Z387,Z387⟩,(R (R (R u102 Z1974 102) u104 104) u118 118),Z3656,(R Z5288 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z7018 u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z4010 u76 76),(R (R Z5558 u107 107) u127 127)⟩,⟨⟨Z1088,(R (R (R Z7592 u28 28) u83 83) u104 104),Z1088,Z1088⟩,(R Z2740 u55 55),(R (R (R Z4790 u76 76) u90 90) u107 107),Z5957⟩⟩,⟨⟨⟨Z159,Z6380,Z159,Z159⟩,(R (R Z1605 u87 87) u127 127),Z3386,(R (R (R Z5019 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z6751 u83 83),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,(R u57 Z2097 57),Z3754,(R (R Z5350 u90 90) u124 124)⟩,⟨⟨(R Z809 u76 76),(R Z7145 u99 99),(R Z809 u76 76),(R Z809 u76 76)⟩,Z2348,(R (R (R Z4114 u14 14) u78 78) u124 124),(R (R Z5681 u100 100) u114 114)⟩,⟨⟨Z1203,(R (R Z7715 u88 88) u99 99),Z1203,Z1203⟩,(R u121 Z2952 121),(R (R (R Z4875 u76 76) u107 107) u127 127),(R Z6004 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6172,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1364 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4935 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z6500 u88 88),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,Z1726,Z3503,(R (R (R (R Z5053 u14 14) u78 78) u117 117) u127 127)⟩,⟨⟨Z599,(R Z6795 u88 88),Z599,Z599⟩,Z2188,Z3854,(R (R (R Z5407 u90 90) u114 114) u127 127)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z7252 u28 28) u104 104),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R (R Z2451 u103 103) u127 127),(R (R Z4506 u100 100) u124 124),(R (R Z5784 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6260,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1472 u30 30),(R u126 Z3209 126),(R (R Z4959 u14 14) u78 78)⟩,⟨⟨(R u7 Z335 7),Z6620,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1833,Z3579,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z6865 u99 99),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2251,Z3880,Z5481⟩,⟨⟨Z1023,Z7465,Z1023,Z1023⟩,(R (R Z2506 u104 104) u128 128),(R (R Z4719 u117 117) u127 127),(R (R Z5826 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6338,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1564,Z3337,(R (R (R Z4987 u14 14) u78 78) u117 117)⟩,⟨⟨(R u1 Z398 1),Z6733,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1986 7),Z3690,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨Z754,(R Z7048 u104 104),Z754,Z754⟩,Z2295,(R (R Z4042 u76 76) u124 124),(R (R Z5586 u124 124) u127 127)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z7613 u83 83) u99 99) u104 104),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R Z2745 u55 55),(R (R Z4839 u76 76) u100 100),Z5968⟩⟩,⟨⟨⟨Z164,(R Z6404 u83 83),Z164,Z164⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3417,(R (R (R (R Z5023 u14 14) u78 78) u107 107) u114 114)⟩,⟨⟨Z515,(R Z6757 u99 99),Z515,Z515⟩,(R u121 Z2126 121),Z3762,(R Z5375 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z7154 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2370 u14 14) u38 38),(R Z4162 u84 84),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨⟨Z1235,(R (R Z7743 u28 28) u104 104),Z1235,Z1235⟩,(R u121 Z2963 121),(R (R (R Z4907 u14 14) u78 78) u84 84),Z6014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6188,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1393 u83 83) u123 123),(R u62 (R u57 Z3130 57) 62),(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨(R u102 Z292 102),(R (R Z6516 u88 88) u104 104),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1767,Z3534,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨Z625,(R (R Z6811 u83 83) u99 99),Z625,Z625⟩,Z2209,Z3861,(R Z5419 u100 100)⟩,⟨⟨Z922,(R Z7274 u99 99),Z922,Z922⟩,Z2455,(R Z4574 u117 117),(R (R Z5798 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6276 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1481,(R Z3234 u64 64),(R (R (R Z4965 u14 14) u78 78) u127 127)⟩,⟨⟨(R u7 Z340 7),(R Z6638 u99 99),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1885,Z3613,(R Z5251 u100 100)⟩,⟨⟨(R u7 Z723 7),Z6878,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2256,(R Z3895 u76 76),(R Z5512 u107 107)⟩,⟨⟨Z1054,(R (R Z7494 u83 83) u99 99),Z1054,Z1054⟩,Z2570,(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨⟨Z88,Z6356,Z88,Z88⟩,Z1580,Z3353,(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117)⟩,⟨⟨(R u65 Z431 65),Z6740,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z2052 u38 38),Z3713,(R (R Z5321 u90 90) u114 114)⟩,⟨⟨(R Z780 u14 14),Z7078,(R Z780 u14 14),(R Z780 u14 14)⟩,Z2321,(R (R Z4071 u14 14) u78 78),(R Z5665 u100 100)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7624 u83 83) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2938 57),(R (R (R Z4845 u76 76) u100 100) u117 117),Z5976⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z6420 u83 83),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1644,Z3427,(R (R (R Z5030 u14 14) u78 78) u114 114)⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6775,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z2141,Z3778,(R (R Z5383 u90 90) u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z7164 u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u126 Z2386 126),(R (R Z4291 u90 90) u114 114),(R Z5754 u107 107)⟩,⟨⟨(R u121 Z1274 121),(R (R Z7754 u28 28) u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4914 u14 14) u78 78) u84 84),(R Z6052 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6212,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R u62 Z3182 62),(R (R (R Z4944 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z317 7),Z6572,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1790 u51 51),Z3548,(R (R Z5101 u84 84) u127 127)⟩,⟨⟨(R Z647 u78 78),(R (R Z6841 u28 28) u99 99),(R Z647 u78 78),(R Z647 u78 78)⟩,Z2243,Z3866,(R Z5430 u127 127)⟩,⟨⟨(R Z942 u51 51),(R (R Z7418 u83 83) u104 104),(R Z942 u51 51),(R Z942 u51 51)⟩,Z2463,(R (R Z4599 u107 107) u114 114),(R (R (R Z5812 u107 107) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6304,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1498,Z3321,(R (R Z4972 u14 14) u78 78)⟩,⟨⟨(R u7 Z344 7),(R Z6674 u104 104),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u102 Z1957 102),Z3642,(R Z5278 u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z6941 u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,Z2260,(R (R Z3978 u76 76) u84 84),(R Z5520 u127 127)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R Z7557 u104 104),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,Z2585,(R (R Z4751 u76 76) u84 84),(R (R (R Z5859 u114 114) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6368,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1600 u87 87),Z3375,(R (R Z5013 u14 14) u78 78)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z6744,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,Z2083,Z3735,(R (R Z5336 u90 90) u117 117)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z7102 u83 83) u104 104),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,Z2342,(R (R (R Z4086 u14 14) u78 78) u107 107),(R (R (R Z5674 u100 100) u107 107) u114 114)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7698 u88 88) u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2945 57),(R Z4861 u76 76),(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6432 u83 83) u104 104),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1659,Z3443,(R (R (R Z5036 u14 14) u78 78) u114 114)⟩,⟨⟨Z548,(R Z6783 u28 28),Z548,Z548⟩,Z2160,Z3803,(R Z5390 u90 90)⟩,⟨⟨Z873,(R Z7197 u104 104),Z873,Z873⟩,Z2402,Z4390,(R Z5762 u114 114)⟩,⟨⟨(R u121 Z1280 121),(R Z7809 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z3019 57),(R (R (R (R Z4920 u14 14) u78 78) u84 84) u127 127),Z6092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6136,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1314 u28 28) u30 30),(R (R Z3092 u52 52) u64 64),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z6472,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1703 65),Z3498,(R (R (R (R Z5045 u14 14) u78 78) u114 114) u124 124)⟩,⟨⟨(R Z569 u28 28),Z6789,(R Z569 u28 28),(R Z569 u28 28)⟩,Z2183,Z3833,(R (R Z5399 u90 90) u117 117)⟩,⟨⟨Z884,(R (R Z7241 u88 88) u99 99),Z884,Z884⟩,Z2431,(R Z4486 u100 100),(R Z5773 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6244 u83 83),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1464,(R u126 Z3199 126),(R (R (R (R Z4951 u14 14) u78 78) u90 90) u127 127)⟩,⟨⟨(R u71 Z327 71),Z6592,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1825,Z3568,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R u7 Z707 7),Z6852,(R u7 Z707 7),(R u7 Z707 7)⟩,Z2248,Z3876,Z5466⟩,⟨⟨Z982,(R Z7461 u99 99),Z982,Z982⟩,Z2493,(R (R Z4679 u114 114) u117 117),(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6330 u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1554,Z3328,(R (R Z4983 u14 14) u78 78)⟩,⟨⟨(R u1 Z389 1),(R Z6718 u83 83),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R u102 Z1976 102) u104 104) u118 118),Z3658,(R Z5292 u114 114)⟩,⟨⟨(R u71 Z748 71),(R Z7043 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R Z4014 u76 76) u107 107),Z5559⟩,⟨⟨(R Z1102 u30 30),(R (R Z7598 u83 83) u99 99),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R Z2741 u55 55),(R (R Z4792 u76 76) u90 90),Z5959⟩⟩,⟨⟨⟨Z161,(R Z6382 u104 104),Z161,Z161⟩,Z1606,Z3388,(R (R (R Z5020 u14 14) u78 78) u127 127)⟩,⟨⟨Z493,(R Z6753 u88 88),Z493,Z493⟩,(R u57 Z2099 57),Z3756,(R (R Z5351 u90 90) u127 127)⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z7148,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,(R u62 Z2351 62),(R (R (R Z4115 u14 14) u78 78) u124 124),(R (R Z5685 u100 100) u124 124)⟩,⟨⟨(R Z1205 u56 56),(R (R Z7734 u28 28) u99 99),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u121 Z2953 121),(R (R (R Z4904 u14 14) u78 78) u84 84),Z6008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6176,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1365 u28 28),Z3124,(R (R (R Z4936 u14 14) u78 78) u127 127)⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R (R Z6508 u88 88) u99 99),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,(R u102 Z1743 102),Z3505,(R Z5065 u84 84)⟩,⟨⟨Z615,(R Z6806 u83 83),Z615,Z615⟩,Z2198,Z3858,(R (R (R Z5413 u90 90) u117 117) u124 124)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z7253 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R (R (R Z2452 u103 103) u107 107) u127 127),Z4562,(R (R Z5785 u117 117) u127 127)⟩⟩,⟨⟨⟨Z35,Z6264,Z35,Z35⟩,Z1476,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R (R Z4960 u14 14) u78 78) u114 114)⟩,⟨⟨(R u7 Z337 7),(R Z6632 u99 99),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1836,Z3589,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6870,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2252,Z3881,(R Z5487 u127 127)⟩,⟨⟨Z1032,(R (R Z7469 u99 99) u104 104),Z1032,Z1032⟩,(R u57 Z2512 57),(R (R (R Z4734 u14 14) u76 76) u78 78),(R (R Z5833 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6340,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1566,Z3339,(R (R (R Z4989 u14 14) u78 78) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z6735 u83 83),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1990 7),Z3696,(R (R Z5308 u117 117) u124 124)⟩,⟨⟨Z758,(R Z7072 u28 28),Z758,Z758⟩,Z2310,(R (R Z4046 u76 76) u127 127),(R Z5631 u127 127)⟩,⟨⟨(R (R Z1125 u88 88) u118 118),(R (R Z7614 u83 83) u99 99),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,(R u62 Z2777 62),(R (R (R Z4840 u76 76) u100 100) u107 107),Z5972⟩⟩,⟨⟨⟨Z166,(R (R Z6408 u83 83) u88 88),Z166,Z166⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3422,(R (R (R (R Z5025 u14 14) u78 78) u107 107) u117 117)⟩,⟨⟨Z519,(R Z6759 u104 104),Z519,Z519⟩,(R u121 Z2128 121),Z3763,(R (R Z5376 u90 90) u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z7155 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u126 Z2377 126),(R (R Z4182 u84 84) u124 124),(R (R (R Z5703 u100 100) u117 117) u124 124)⟩,⟨⟨(R u57 Z1239 57),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R u121 (R Z2964 u113 113) 121) u123 123),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6192 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100)⟩,⟨⟨(R Z294 u78 78),(R Z6524 u88 88),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1770,Z3545,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩,⟨⟨Z641,(R Z6814 u83 83),Z641,Z641⟩,Z2210,Z3862,(R Z5422 u107 107)⟩,⟨⟨Z938,(R Z7283 u104 104),Z938,Z938⟩,Z2458,(R Z4575 u117 117),(R (R Z5800 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6284,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1487,Z3317,(R (R (R Z4967 u14 14) u78 78) u100 100)⟩,⟨⟨(R u7 Z341 7),(R Z6644 u99 99),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1893 u38 38),Z3616,(R (R Z5254 u100 100) u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6894 u99 99),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2257,(R Z3903 u84 84),Z5513⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z7515 u88 88) u99 99),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R Z2581 u52 52),(R (R (R Z4744 u14 14) u76 76) u78 78),(R (R Z5848 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6358 u88 88),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1582,Z3357,(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124)⟩,⟨⟨Z440,(R Z6741 u99 99),Z440,Z440⟩,(R (R Z2053 u38 38) u56 56),Z3715,(R (R Z5323 u90 90) u117 117)⟩,⟨⟨Z783,Z7079,Z783,Z783⟩,Z2332,(R (R (R Z4074 u14 14) u78 78) u100 100),(R (R Z5668 u100 100) u117 117)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7647 u28 28) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2939 57),(R (R (R Z4847 u76 76) u100 100) u124 124),(R Z5980 u83 83)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z6424 u83 83) u99 99),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R (R Z1654 u88 88) u128 128),Z3428,(R (R (R Z5032 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z6779,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z2151,Z3780,(R (R (R Z5384 u90 90) u107 107) u114 114)⟩,⟨⟨(R u65 Z854 65),Z7167,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u126 (R u102 Z2388 102) 126),(R (R Z4311 u90 90) u127 127),(R (R Z5755 u107 107) u114 114)⟩,⟨⟨(R u121 Z1276 121),(R (R Z7759 u28 28) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z4915 u14 14) u78 78) u84 84) u114 114),Z6056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6214 u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),(R u62 Z3189 62),(R (R (R Z4945 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z6576 u99 99),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1791 u51 51),Z3550,(R Z5107 u84 84)⟩,⟨⟨(R Z649 u78 78),(R (R Z6843 u28 28) u104 104),(R Z649 u78 78),(R Z649 u78 78)⟩,Z2244,Z3868,Z5435⟩,⟨⟨(R Z943 u51 51),(R (R Z7437 u88 88) u99 99),(R Z943 u51 51),(R Z943 u51 51)⟩,Z2472,(R (R Z4614 u107 107) u124 124),(R (R (R Z5813 u107 107) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6308 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u126 Z1530 126),Z3322,(R (R (R Z4973 u14 14) u78 78) u114 114)⟩,⟨⟨(R u71 Z361 71),(R Z6680 u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u102 Z1959 102),Z3645,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R u71 Z740 71),(R (R Z6964 u83 83) u99 99),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2261,(R Z3982 u76 76),(R Z5524 u100 100)⟩,⟨⟨Z1076,(R Z7558 u104 104),Z1076,Z1076⟩,(R Z2586 u52 52),(R (R Z4755 u76 76) u84 84),(R (R (R Z5871 u117 117) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6370,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1601 u87 87) u127 127),Z3382,(R (R Z5014 u14 14) u78 78)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z6745,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,(R u57 Z2086 57),Z3737,(R Z5345 u90 90)⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z7121 u88 88) u99 99),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,Z2344,(R (R Z4094 u14 14) u78 78),(R (R (R Z5676 u100 100) u107 107) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7707 u88 88) u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2946 57),(R (R Z4866 u76 76) u124 124),Z5996⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6440 u83 83),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1668 1),Z3469,(R (R (R Z5038 u14 14) u78 78) u117 117)⟩,⟨⟨Z550,Z6785,Z550,Z550⟩,Z2162,Z3805,(R (R Z5391 u90 90) u114 114)⟩,⟨⟨Z875,(R Z7208 u99 99),Z875,Z875⟩,Z2404,(R Z4399 u114 114),(R Z5764 u117 117)⟩,⟨⟨Z1296,Z7812,Z1296,Z1296⟩,(R u57 Z3021 57),(R (R (R Z4921 u14 14) u78 78) u90 90),Z6112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6149 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1341,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4931 u14 14) u78 78) u114 114)⟩,⟨⟨Z247,(R Z6476 u104 104),Z247,Z247⟩,Z1712,Z3500,(R (R (R (R Z5046 u14 14) u78 78) u114 114) u127 127)⟩,⟨⟨(R Z571 u28 28),(R Z6793 u83 83),(R Z571 u28 28),(R Z571 u28 28)⟩,Z2185,Z3835,(R (R Z5401 u90 90) u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7243 u88 88) u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R Z4490 u100 100) u114 114),(R (R Z5777 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6248,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1469 u30 30),(R u126 Z3205 126),(R (R Z4956 u14 14) u78 78)⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z6602 u99 99),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,Z1827,Z3570,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩,⟨⟨(R u7 Z710 7),Z6859,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2249,Z3877,(R Z5469 u117 117)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7463 u104 104),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R (R Z2501 u104 104) u128 128),(R (R Z4686 u114 114) u124 124),(R Z5822 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6332 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1557,Z3331,(R (R Z4984 u14 14) u78 78)⟩,⟨⟨(R u1 Z392 1),Z6727,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1981 7),Z3663,(R Z5294 u117 117)⟩,⟨⟨(R u71 Z749 71),Z7045,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R Z4022 u76 76),(R Z5562 u117 117)⟩,⟨⟨Z1108,(R (R Z7607 u83 83) u104 104),Z1108,Z1108⟩,(R Z2743 u55 55),(R (R Z4804 u76 76) u107 107),Z5960⟩⟩,⟨⟨⟨Z162,(R Z6384 u104 104),Z162,Z162⟩,Z1614,Z3390,(R (R (R Z5021 u14 14) u78 78) u107 107)⟩,⟨⟨Z503,(R Z6754 u28 28),Z503,Z503⟩,(R u121 Z2115 121),Z3759,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩,⟨⟨Z811,(R Z7152 u99 99),Z811,Z811⟩,(R u62 Z2354 62),(R Z4123 u84 84),(R (R Z5686 u100 100) u127 127)⟩,⟨⟨(R Z1206 u56 56),(R (R Z7736 u28 28) u104 104),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u121 Z2959 121),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z6010 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6180,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1373,(R u62 (R u57 Z3125 57) 62),(R (R (R Z4937 u14 14) u78 78) u90 90)⟩,⟨⟨(R u102 Z286 102),(R Z6512 u88 88),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u102 Z1756 102),Z3512,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z618,(R (R Z6807 u83 83) u88 88),Z618,Z618⟩,Z2204,Z3859,(R (R (R Z5414 u90 90) u117 117) u127 127)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z7267 u104 104),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z4566 u114 114),(R (R Z5788 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6268 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1478,(R (R Z3232 u55 55) u64 64),(R (R (R Z4962 u14 14) u78 78) u117 117)⟩,⟨⟨(R u7 Z338 7),(R (R Z6634 u99 99) u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1844 u52 52),Z3591,Z5222⟩,⟨⟨(R u7 Z720 7),(R Z6874 u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2253,Z3882,(R Z5490 u117 117)⟩,⟨⟨Z1038,(R Z7470 u99 99),Z1038,Z1038⟩,(R u57 Z2515 57),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R (R Z5834 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6350 u83 83),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1574,Z3351,(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z6737 u88 88),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1992 7),Z3708,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z777,(R Z7075 u99 99),Z777,Z777⟩,Z2316,(R (R Z4054 u14 14) u78 78),(R (R Z5652 u124 124) u127 127)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R (R Z7615 u83 83) u99 99),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R u62 Z2781 62),(R (R Z4842 u76 76) u100 100),Z5974⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z6412 u28 28) u83 83),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1633,Z3424,(R (R (R (R Z5028 u14 14) u78 78) u107 107) u127 127)⟩,⟨⟨(R Z540 u76 76),Z6760,(R Z540 u76 76),(R Z540 u76 76)⟩,Z2136,Z3775,(R (R Z5378 u90 90) u117 117)⟩,⟨⟨(R u1 Z825 1),(R Z7158 u104 104),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u126 Z2380 126),(R (R Z4187 u84 84) u127 127),(R (R (R Z5704 u100 100) u117 117) u127 127)⟩,⟨⟨(R u57 Z1242 57),(R (R Z7750 u28 28) u99 99),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2965,(R (R (R Z4911 u14 14) u78 78) u84 84),Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6200,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R u126 (R u121 Z3156 121) 126),(R (R (R Z4942 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z304 7),(R Z6548 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1787,Z3546,(R Z5088 u84 84)⟩,⟨⟨Z644,(R Z6835 u88 88),Z644,Z644⟩,Z2212,Z3863,Z5423⟩,⟨⟨(R Z940 u51 51),(R Z7406 u104 104),(R Z940 u51 51),(R Z940 u51 51)⟩,Z2459,(R Z4582 u124 124),(R (R (R Z5803 u107 107) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6296,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1495,Z3318,(R (R Z4969 u14 14) u78 78)⟩,⟨⟨(R u7 Z342 7),(R Z6656 u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u102 Z1902 102),Z3619,(R Z5271 u114 114)⟩,⟨⟨(R u71 Z733 71),(R Z6896 u104 104),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2258,(R Z3939 u107 107),Z5514⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R (R Z7524 u28 28) u99 99),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,(R Z2582 u52 52),(R (R (R (R Z4745 u14 14) u76 76) u78 78) u114 114),(R (R Z5849 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6360 u88 88),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1585,Z3372,(R (R (R (R Z5001 u14 14) u78 78) u100 100) u127 127)⟩,⟨⟨Z456,Z6742,Z456,Z456⟩,(R (R Z2054 u38 38) u56 56),Z3716,(R Z5332 u90 90)⟩,⟨⟨Z794,(R Z7090 u104 104),Z794,Z794⟩,Z2334,(R (R Z4081 u14 14) u78 78),(R (R Z5670 u100 100) u124 124)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z7690 u28 28) u88 88) u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2941 57),(R (R (R Z4848 u76 76) u100 100) u127 127),Z5984⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6428 u83 83),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1656 u88 88) u128 128),Z3437,(R (R (R Z5034 u14 14) u78 78) u124 124)⟩,⟨⟨(R Z545 u107 107),(R Z6780 u83 83),(R Z545 u107 107),(R Z545 u107 107)⟩,Z2154,Z3783,(R (R (R Z5388 u90 90) u107 107) u124 124)⟩,⟨⟨(R (R Z859 u83 83) u113 113),(R Z7192 u28 28),(R (R Z859 u83 83) u113 113),(R (R Z859 u83 83) u113 113)⟩,(R u126 (R u102 Z2391 102) 126),Z4319,(R (R Z5757 u107 107) u117 117)⟩,⟨⟨(R u121 Z1277 121),(R (R Z7798 u99 99) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z6068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6216 u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R u62 Z3191 62),(R (R (R (R Z4946 u14 14) u78 78) u90 90) u114 114)⟩,⟨⟨(R u71 Z319 71),Z6580,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1819,Z3563,(R Z5150 u84 84)⟩,⟨⟨(R Z650 u78 78),(R Z6844 u28 28),(R Z650 u78 78),(R Z650 u78 78)⟩,Z2245,Z3873,(R Z5441 u124 124)⟩,⟨⟨Z971,(R (R Z7439 u88 88) u104 104),Z971,Z971⟩,(R Z2477 u64 64),(R (R Z4618 u107 107) u127 127),(R (R (R Z5816 u107 107) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6316,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u126 Z1535 126),Z3323,(R (R (R Z4975 u14 14) u78 78) u117 117)⟩,⟨⟨(R u71 Z362 71),Z6690,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u102 Z1968 102),Z3647,Z5285⟩,⟨⟨(R u71 Z742 71),(R (R Z6996 u28 28) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2262,(R (R Z3986 u76 76) u90 90),(R Z5525 u100 100)⟩,⟨⟨Z1077,(R (R (R Z7581 u83 83) u88 88) u99 99),Z1077,Z1077⟩,Z2729,(R (R (R Z4787 u76 76) u90 90) u100 100),Z5918⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6374 u99 99),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1603 u87 87) u127 127),Z3384,(R (R (R Z5015 u14 14) u78 78) u114 114)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6749,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u57 Z2089 57),Z3742,(R (R Z5346 u90 90) u114 114)⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z7123 u88 88) u104 104),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,Z2345,(R (R (R Z4098 u14 14) u78 78) u114 114),(R (R (R Z5678 u100 100) u107 107) u124 124)⟩,⟨⟨Z1187,(R (R (R Z7713 u88 88) u99 99) u104 104),Z1187,Z1187⟩,(R u57 Z2947 57),(R (R Z4869 u76 76) u107 107),Z6000⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6452 u88 88),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u1 Z1672 1),Z3470,(R (R (R Z5040 u14 14) u78 78) u124 124)⟩,⟨⟨Z551,(R Z6786 u99 99),Z551,Z551⟩,Z2164,Z3806,(R (R Z5393 u90 90) u117 117)⟩,⟨⟨Z877,(R Z7210 u104 104),Z877,Z877⟩,Z2407,(R Z4407 u117 117),(R Z5768 u114 114)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R (R Z7823 u99 99) u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u57 Z3022 57),(R (R Z4924 u14 14) u78 78),Z6114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15764 ok15764)
