import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s11967 : Store4 := (node (node (node (node (node (lf 548883) (lf 51133398278171) (lf 3391869) (lf 882780300735184904)) (node (lf 2214846487) (lf 1108016365720846534) (lf 119858310889516) (lf 122058139484248)) (node (lf 4228177943) (lf 2039929) (lf 9150449853951027707962) (lf 4228177943)) (node (lf 57729259987013) (lf 3227927) (lf 137999447310368) (lf 57729259987013))) (node (node (lf 1216014783430770704) (lf 15101305051) (lf 1736788) (lf 104459510726668)) (node (lf 1351717) (lf 893029) (lf 119859653066816) (lf 1351717)) (node (lf 137451705688242) (lf 2105589) (lf 9371900862525073948744) (lf 137451705688242)) (node (lf 59928551710733) (lf 3522869) (lf 138001997414442) (lf 59928551710733))) (node (node (lf 1245333) (lf 139653010940122) (lf 116561118134336) (lf 12348637210)) (node (lf 3288637449) (lf 17047609574) (lf 126457528238156) (lf 3288637449)) (node (lf 35738356162593) (lf 9445881521099734106302) (lf 134699302060040) (lf 35738356162593)) (node (lf 14698586323) (lf 3391829) (lf 1130525565012131902) (lf 14698586323))) (node (node (lf 101715094462613) (lf 59930162274341) (lf 102264782405656) (lf 96764002959398)) (node (lf 129754989961380) (lf 1728691) (lf 139654620758136) (lf 129754989961380)) (node (lf 1613893) (lf 3449251) (lf 137998776221718) (lf 1613893)) (node (lf 135254830104774) (lf 3457387) (lf 138004682096744) (lf 135254830104774)))) (node (node (node (lf 1409392645) (lf 12765561280206010400794) (lf 3539325) (lf 999873890375893000)) (node (lf 4228112407) (lf 7047258185) (lf 139649520484396) (lf 999903577189843006)) (node (lf 136902151184537) (lf 206716307046488) (lf 8486484160886587736122) (lf 136902151184537)) (node (lf 57729259986953) (lf 3244315) (lf 1130534359092019232) (lf 57729259986953))) (node (node (lf 2214731785) (lf 15101305037) (lf 1884262) (lf 855785094202769428)) (node (lf 827429) (lf 7315497005) (lf 136352327729216) (lf 827429)) (node (lf 105565801365676) (lf 2007261) (lf 9371981937213971415130) (lf 105565801365676)) (node (lf 7449731147) (lf 3522871) (lf 16845176874) (lf 7449731147))) (node (node (lf 1252017190694215698) (lf 12986944728738600517664) (lf 126457259802696) (lf 87967910264864)) (node (lf 3959791659) (lf 203417570787410) (lf 125358553464916) (lf 3959791659)) (node (lf 106115691389105) (lf 2105599) (lf 138001460477964) (lf 106115691389105)) (node (lf 51132995624981) (lf 3359067) (lf 134703328591940) (lf 51132995624981))) (node (node (lf 101715631349909) (lf 1099008066820260036) (lf 119856968712216) (lf 12348637226)) (node (lf 4228243499) (lf 2007253) (lf 8412580083304722071596) (lf 4228243499)) (node (lf 125908377215173) (lf 3227913) (lf 16844636186) (lf 125908377215173)) (node (lf 135254830006422) (lf 3391859) (lf 738665108229881864) (lf 135254830006422)))) (node (node (node (lf 1122313) (lf 137453853434066) (lf 3441023) (lf 12348243980)) (node (lf 10625756967207516225552) (lf 7315677227) (lf 116560715481146) (lf 108858631192646)) (node (lf 136352328261784) (lf 140754200461496) (lf 8265042170506912530496) (lf 136352328261784)) (node (lf 57730333745161) (lf 3277089) (lf 138001460477990) (lf 57730333745161))) (node (node (lf 1812111379) (lf 69825364451407) (lf 126455380754476) (lf 738672805079711766)) (node (lf 1867941) (lf 15906676941) (lf 125357748158536) (lf 1867941)) (node (lf 8523358271) (lf 1810621) (lf 137997836189704) (lf 8523358271)) (node (lf 1679561) (lf 3350935) (lf 1130525564072607792) (lf 1679561))) (node (node (lf 18143619768329) (lf 15101304993) (lf 136353669906516) (lf 90166933110820)) (node (lf 59926672416811) (lf 2007219) (lf 123159932829786) (lf 59926672416811)) (node (lf 106115557171361) (lf 17249018081) (lf 134702523645972) (lf 106115557171361)) (node (lf 12544200349672429731860) (lf 3440993) (lf 16845045834) (lf 12544200349672429731860))) (node (node (lf 828750302635278484) (lf 1892455) (lf 136349643374616) (lf 101166881767472)) (node (lf 7449600047) (lf 8523800679) (lf 8412634126500250615852) (lf 7449600047)) (node (lf 1630279) (lf 3211535) (lf 16844931098) (lf 1630279)) (node (lf 66526426865689) (lf 3424633) (lf 101164196872200) (lf 66526426865689)))) (node (node (node (lf 13423018121) (lf 6241869901) (lf 1523770) (lf 12348375052)) (node (lf 15033704600) (lf 1630363545496207402) (lf 139650460008506) (lf 15033704600)) (node (lf 172627486793754) (lf 25502253148) (lf 9150566950839874437184) (lf 172627486793754)) (node (lf 6107537483) (lf 3375413) (lf 138003608223782) (lf 6107537483))) (node (node (lf 5704425491) (lf 15101321435) (lf 126456320278586) (lf 855766398478565398)) (node (lf 7046750245) (lf 8523735143) (lf 116561923440716) (lf 7046750245)) (node (lf 139650863194298) (lf 1720444884563640382) (lf 137997836435464) (lf 139650863194298)) (node (lf 6107603027) (lf 3522881) (lf 16443179112) (lf 6107603027))) (node (node (lf 48930482233365) (lf 827491) (lf 136354877866086) (lf 828759099465662500)) (node (lf 103915728511141) (lf 2023603) (lf 136354743648356) (lf 103915728511141)) (node (lf 9445602264933595480224) (lf 17248821441) (lf 1130491477466808342) (lf 9445602264933595480224)) (node (lf 1098995421161226388) (lf 3457381) (lf 16442523736) (lf 1098995421161226388))) (node (node (lf 1270046982769172498) (lf 131407143526599) (lf 9371900836136794882072) (lf 104465953390654)) (node (lf 12886352044) (lf 2040055) (lf 9150611975841031946284) (lf 12886352044)) (node (lf 15503794375) (lf 3178773) (lf 137999447048224) (lf 15503794375)) (node (lf 12691792317210304249880) (lf 3539321) (lf 792708308187611144) (lf 12691792317210304249880))))) (node (node (node (node (lf 1161964990027153412) (lf 52232909905947) (lf 3416479) (lf 891787498916200456)) (node (lf 2080595991) (lf 7047274597) (lf 123156845821996) (lf 12348883032)) (node (lf 170432221659174) (lf 1693419988264484952) (lf 8486403096093294919738) (lf 170432221659174)) (node (lf 40136939708425) (lf 3277079) (lf 137999447425056) (lf 40136939708425))) (node (node (lf 1140957193) (lf 14832853205) (lf 1785946) (lf 5906186252)) (node (lf 303139) (lf 893005) (lf 123158187999296) (lf 303139)) (node (lf 12953559227) (lf 2105565) (lf 8486457149184428113996) (lf 12953559227)) (node (lf 129757137707204) (lf 3359031) (lf 16844931114) (lf 129757137707204))) (node (node (lf 1736853) (lf 1843297) (lf 126456722931776) (lf 12348751898)) (node (lf 7046832165) (lf 1958065) (lf 139651667968076) (lf 7046832165)) (node (lf 175926223028272) (lf 9445881521099733975230) (lf 137999446966284) (lf 175926223028272)) (node (lf 1794259) (lf 3490133) (lf 134702925938750) (lf 1794259))) (node (node (lf 88520954929289) (lf 13134568226422340206660) (lf 109961363914776) (lf 12348882982)) (node (lf 1062952877965025444) (lf 9224480056518695862450) (lf 7084387488397454164012) (lf 1062952877965025444)) (node (lf 46734412161093) (lf 3547567) (lf 137998776336406) (lf 46734412161093)) (node (lf 122059885166742) (lf 3285391) (lf 74772696367112) (lf 122059885166742)))) (node (node (node (lf 2483200005) (lf 1126021967399051474) (lf 3359103) (lf 74773770731528)) (node (lf 6375858207) (lf 8121032777) (lf 105565599039546) (lf 891820484265033796)) (node (lf 16644571321) (lf 140754200477940) (lf 9371927876426256826426) (lf 16644571321)) (node (lf 57730333745221) (lf 3178785) (lf 134702523777060) (lf 57730333745221))) (node (node (lf 3288473609) (lf 14832804045) (lf 2031736) (lf 101165002588180)) (node (lf 6778363941) (lf 1941733) (lf 139650862661696) (lf 6778363941)) (node (lf 1564735) (lf 2007229) (lf 9372063002007264231514) (lf 1564735)) (node (lf 7449731143) (lf 3359035) (lf 138004682096682) (lf 7449731143))) (node (node (lf 1245335) (lf 15101321437) (lf 126457528238156) (lf 90162772361252)) (node (lf 10994520702001000833058) (lf 2023669) (lf 126458065109076) (lf 10994520702001000833058)) (node (lf 106115691389089) (lf 17249067233) (lf 16844931084) (lf 106115691389089)) (node (lf 51133264076821) (lf 3277151) (lf 138001997447238) (lf 51133264076821))) (node (node (lf 101715094446217) (lf 1099008066820260004) (lf 123155503644696) (lf 12348751914)) (node (lf 7449468971) (lf 8523817079) (lf 7822320301741961707564) (lf 7449468971)) (node (lf 125908377247941) (lf 3195149) (lf 16844668954) (lf 125908377247941)) (node (lf 53332287332425) (lf 3252619) (lf 6493992579054663139336) (lf 53332287332425)))) (node (node (node (lf 9740205143287027277828) (lf 1810525) (lf 3539327) (lf 87966836064268)) (node (lf 87046201075363972919787536) (lf 7449894955) (lf 119859250413626) (lf 6980042826)) (node (lf 1531963) (lf 2089211) (lf 9150485886046581620800) (lf 1531963)) (node (lf 13490512069) (lf 3195179) (lf 138001997414438) (lf 13490512069))) (node (node (lf 5570207763) (lf 12913153249393756454942) (lf 105565599039546) (lf 792716003695263766)) (node (lf 843815) (lf 15906676909) (lf 126457259802696) (lf 843815)) (node (lf 8523341883) (lf 9445858999802391134396) (lf 1130485978969063432) (lf 8523341883)) (node (lf 1843405) (lf 3375425) (lf 134701986414640) (lf 1843405))) (node (node (lf 48930482233367) (lf 17248821409) (lf 136354072559706) (lf 792723697592254500)) (node (lf 59926403964965) (lf 2056439) (lf 125358956118106) (lf 59926403964965)) (node (lf 106115288670369) (lf 17249018049) (lf 134700107366420) (lf 106115288670369)) (node (lf 12544200349672429617172) (lf 3490145) (lf 138003608223818) (lf 12544200349672429617172))) (node (node (lf 828750302635278472) (lf 57731273252903) (lf 139648178307096) (lf 96762929430576)) (node (lf 1450033) (lf 1040503) (lf 9371864818334892130348) (lf 1450033)) (node (lf 1468216364308684866) (lf 3244303) (lf 138003608223770) (lf 1468216364308684866)) (node (lf 66526963769417) (lf 3449251) (lf 74773770321928) (lf 66526963769417)))) (node (node (node (lf 1206988890464952324) (lf 6510321749) (lf 1572928) (lf 5905924108)) (node (lf 15033958561) (lf 1630363545496010794) (lf 109964048269376) (lf 15033958561)) (node (lf 1414164371814563866) (lf 2105595) (lf 9371927879724791709760) (lf 1414164371814563866)) (node (lf 6107553867) (lf 3391797) (lf 138004682096678) (lf 6107553867))) (node (node (lf 5704458261) (lf 140202833862875) (lf 139650460008506) (lf 101165807435802)) (node (lf 3288653833) (lf 8523735119) (lf 119860458373196) (lf 3288653833)) (node (lf 139650863194298) (lf 1720444884563509310) (lf 137997836697608) (lf 139650863194298)) (node (lf 5704933443) (lf 3547567) (lf 1130512370872401982) (lf 5704933443))) (node (node (lf 48930482233353) (lf 843875) (lf 139653412798566) (lf 792723701350400036)) (node (lf 103365905588388) (lf 2056419) (lf 139653278580836) (lf 103365905588388)) (node (lf 9445602263833815416992) (lf 3252619) (lf 137998775926806) (lf 9445602263833815416992)) (node (lf 9003002017000365523092) (lf 3457383) (lf 138004682096728) (lf 9003002017000365523092))) (node (node (lf 1270064576834289691) (lf 135805726941383) (lf 109962706092076) (lf 104465953521726)) (node (lf 1523891) (lf 17114783975) (lf 9371972904725949218860) (lf 1523891)) (node (lf 15436677319) (lf 3227925) (lf 138001058627616) (lf 15436677319)) (node (lf 1794139) (lf 3187075) (lf 101164197412872) (lf 1794139))))) (node (node (node (node (lf 872488965) (lf 52232909840411) (lf 3441021) (lf 891787499989942280)) (node (lf 4228112411) (lf 8121032807) (lf 125355869110316) (lf 130854232637544)) (node (lf 170432221659158) (lf 206716307161192) (lf 8486421110491804434490) (lf 170432221659158)) (node (lf 57730333745223) (lf 3326231) (lf 1130525562998865952) (lf 57730333745223))) (node (node (lf 2214731789) (lf 14832853197) (lf 1835104) (lf 122052099637260)) (node (lf 6778298403) (lf 892973) (lf 125357211287616) (lf 6778298403)) (node (lf 12685107373) (lf 2105533) (lf 9371900864724097204300) (lf 12685107373)) (node (lf 5302214727) (lf 3408183) (lf 16845045802) (lf 5302214727))) (node (node (lf 14228324501) (lf 53332690018337) (lf 112163608428616) (lf 104458571202586)) (node (lf 7046733833) (lf 140753462198448) (lf 119860995244116) (lf 7046733833)) (node (lf 175926223028256) (lf 9445881521099197104318) (lf 16844668940) (lf 175926223028256)) (node (lf 48933972369429) (lf 3539285) (lf 138001460822078) (lf 48933972369429))) (node (node (lf 101715631349911) (lf 13134568226422340206628) (lf 112160387203096) (lf 5906186278)) (node (lf 4228259887) (lf 2040053) (lf 8043618180232095678508) (lf 4228259887)) (node (lf 117111747322053) (lf 3383707) (lf 134700241584150) (lf 117111747322053)) (node (lf 135254830104726) (lf 3482023) (lf 666607516607741960) (lf 135254830104726)))) (node (node (node (lf 4630683653) (lf 137453853442267) (lf 3383707) (lf 81370839941132)) (node (lf 1318945) (lf 7449976931) (lf 109963645616186) (lf 891820485338775620)) (node (lf 16644513944) (lf 1153058410315284664) (lf 9372062984415078187066) (lf 16644513944)) (node (lf 48933166948361) (lf 3211553) (lf 16844668966) (lf 48933166948361))) (node (node (lf 3288604689) (lf 1826911) (lf 2080894) (lf 81369766641684)) (node (lf 1409189) (lf 1941709) (lf 112163608428616) (lf 1409189)) (node (lf 4362592315) (lf 1941725) (lf 8486529217773582450784) (lf 4362592315)) (node (lf 7449862223) (lf 3391803) (lf 1130507971886301232) (lf 7449862223))) (node (node (lf 1253401) (lf 17248821471) (lf 136353133035596) (lf 792723697592221732)) (node (lf 1417261) (lf 2007267) (lf 136353669906516) (lf 1417261)) (node (lf 106115691323553) (lf 17249067201) (lf 138003608223756) (lf 106115691323553)) (node (lf 48933972254741) (lf 3318163) (lf 138001997561926) (lf 48933972254741))) (node (node (lf 101715631349897) (lf 9003074083391570215076) (lf 125354526933016) (lf 12348882986)) (node (lf 4228243495) (lf 8121147495) (lf 8265042159511796252716) (lf 4228243495)) (node (lf 116561924391109) (lf 3244301) (lf 138000520839194) (lf 116561924391109)) (node (lf 66526963769429) (lf 3375481) (lf 738665112659066888) (lf 66526963769429)))) (node (node (node (lf 1245321) (lf 6510321755) (lf 1245208) (lf 90165859352588)) (node (lf 123708011454617) (lf 7449698347) (lf 123157785346106) (lf 130849266532440)) (node (lf 34638576050203) (lf 2056411) (lf 8265096213702441074752) (lf 34638576050203)) (node (lf 13490512009) (lf 3260715) (lf 16844931110) (lf 13490512009))) (node (node (lf 1812127763) (lf 105785658228184424664121374) (lf 112162668904506) (lf 101165136805910)) (node (lf 3288653861) (lf 15906480301) (lf 136352864600136) (lf 3288653861)) (node (lf 140200686117051) (lf 69826438225983) (lf 137997836304392) (lf 140200686117051)) (node (lf 1843401) (lf 3408193) (lf 134702926594110) (lf 1843401))) (node (node (lf 48929945346057) (lf 1153045214564941984) (lf 139652607492186) (lf 855774093314965540)) (node (lf 59926403964941) (lf 2023651) (lf 136354072559706) (lf 59926403964941)) (node (lf 9445602264933595545776) (lf 2105569) (lf 137998642249748) (lf 9445602264933595545776)) (node (lf 1098999269653364932) (lf 3514795) (lf 16845176906) (lf 1098999269653364932))) (node (node (lf 828750302635262088) (lf 61029808136231) (lf 7527046284777389129752) (lf 999895880608448560)) (node (lf 4362477615) (lf 974951) (lf 8265096202707324796972) (lf 4362477615)) (node (lf 1468229558850879559) (lf 3260687) (lf 16845176858) (lf 1468229558850879559)) (node (lf 66526963769369) (lf 3473785) (lf 101164196904968) (lf 66526963769369)))) (node (node (node (lf 1207006482650996740) (lf 6510321741) (lf 1638472) (lf 96762929217548)) (node (lf 2885984291) (lf 1630362445313294378) (lf 112163071557696) (lf 2885984291)) (node (lf 137451705696443) (lf 2056429) (lf 9150593972437638709312) (lf 137451705696443)) (node (lf 6107521091) (lf 3424565) (lf 138000520839210) (lf 6107521091))) (node (node (lf 5704425477) (lf 17114603743) (lf 109964048269376) (lf 4966367258)) (node (lf 7046832167) (lf 8523735087) (lf 123158993305676) (lf 7046832167)) (node (lf 17047224511) (lf 140203773386943) (lf 137997836812296) (lf 17047224511)) (node (lf 12470404363979179180050) (lf 3227975) (lf 138001460576318) (lf 12470404363979179180050))) (node (node (lf 88520954929301) (lf 15504023779) (lf 139654620758136) (lf 4966400038)) (node (lf 129754184655012) (lf 1859795) (lf 136354877866086) (lf 129754184655012)) (node (lf 5570601027) (lf 3260675) (lf 137998775959574) (lf 5570601027)) (node (lf 1098999269653250196) (lf 3359083) (lf 138003608305758) (lf 1098999269653250196))) (node (node (lf 10404369013426501148690) (lf 135255904018658) (lf 112161729380396) (lf 12348751946)) (node (lf 2523172) (lf 2089207) (lf 7527136375461634375738) (lf 2523172)) (node (lf 1646665) (lf 3277077) (lf 1130507970812559392) (lf 1646665)) (node (lf 52233044189211) (lf 3219847) (lf 7305793433487435923464) (lf 52233044189211))))) (node (node (node (node (lf 1409359877) (lf 12765570287955625001034) (lf 3473789) (lf 74772696875016)) (node (lf 6375596059) (lf 8121032805) (lf 126455380754476) (lf 104459510825022)) (node (lf 170432221462550) (lf 206716307161176) (lf 9371864826031473524794) (lf 170432221462550)) (node (lf 48933166964745) (lf 3195163) (lf 134700912672800) (lf 48933166964745))) (node (node (lf 3288473613) (lf 15101305045) (lf 1867876) (lf 720657309206052884)) (node (lf 368677) (lf 7315693645) (lf 126456722931776) (lf 368677)) (node (lf 12953559213) (lf 2007277) (lf 8486529211176512684116) (lf 12953559213)) (node (lf 6375989323) (lf 3424567) (lf 138003608223786) (lf 6375989323))) (node (node (lf 1237015) (lf 1585320401457348696) (lf 123158724870216) (lf 101165807894560)) (node (lf 7046832137) (lf 974931) (lf 123159530176596) (lf 7046832137)) (node (lf 106115691421857) (lf 17249067257) (lf 138000520839180) (lf 106115691421857)) (node (lf 51132995625029) (lf 3178841) (lf 1130534361105285182) (lf 51132995625029))) (node (node (lf 101715094462601) (lf 125909316706469) (lf 116558433779736) (lf 122052099637286)) (node (lf 3154468903) (lf 2007269) (lf 9371783753541599313964) (lf 3154468903)) (node (lf 125907840344261) (lf 3178761) (lf 1130534358420930582) (lf 125907840344261)) (node (lf 135254024700054) (lf 3359091) (lf 101164196773896) (lf 135254024700054)))) (node (node (node (lf 4630814725) (lf 137453719216338) (lf 3408255) (lf 82469277843468)) (node (lf 10625756950164884619280) (lf 7449976907) (lf 112162668904506) (lf 107759119564868)) (node (lf 136352328261784) (lf 1153058410315284664) (lf 7822320312737077985344) (lf 136352328261784)) (node (lf 57729259970569) (lf 3244321) (lf 138000520839206) (lf 57729259970569))) (node (node (lf 1543675923) (lf 69825498701915) (lf 125355869110316) (lf 81370840498196)) (node (lf 15302230181) (lf 1941677) (lf 123158724870216) (lf 15302230181)) (node (lf 69823350956091) (lf 1941693) (lf 9150621013826612281444) (lf 69823350956091)) (node (lf 15101173961) (lf 3440955) (lf 138000521052208) (lf 15101173961))) (node (node (lf 18143619768341) (lf 15101321377) (lf 125358553464916) (lf 101166075920420)) (node (lf 26941055131661) (lf 2007251) (lf 139652204838996) (lf 26941055131661)) (node (lf 141300197744801) (lf 2105593) (lf 16442523660) (lf 141300197744801)) (node (lf 12544200349672429731908) (lf 3342687) (lf 1130534361642156102) (lf 12544200349672429731908))) (node (node (lf 720660063086346376) (lf 1099008066820014244) (lf 126454038577176) (lf 6980042794)) (node (lf 7449468967) (lf 991351) (lf 8265060173910305767468) (lf 7449468967)) (node (lf 125358554284229) (lf 3162383) (lf 138001460477978) (lf 125358554284229)) (node (lf 66526426865737) (lf 3408249) (lf 792708304429432840) (lf 66526426865737)))) (node (node (node (lf 1638537) (lf 6241869909) (lf 1409068) (lf 5905891340)) (node (lf 12886220952) (lf 1630363545496207434) (lf 125356808634426) (lf 12886220952)) (node (lf 172627486793770) (lf 2056379) (lf 9150539929242110165056) (lf 172627486793770)) (node (lf 13490495625) (lf 3309867) (lf 16845045798) (lf 13490495625))) (node (node (lf 1220629) (lf 12913288357382577569822) (lf 119859250413626) (lf 855766397539041302)) (node (lf 2617548809) (lf 1957999) (lf 139651399532616) (lf 2617548809)) (node (lf 12886466746) (lf 1720444884563640414) (lf 1130491476527284232) (lf 12886466746)) (node (lf 15034056904) (lf 3440961) (lf 16443179096) (lf 15034056904))) (node (node (lf 18143619751945) (lf 1859683) (lf 126459138850916) (lf 90166933143588)) (node (lf 59926403915789) (lf 2023635) (lf 125359358771296) (lf 59926403915789)) (node (lf 9445602264933595545760) (lf 2105537) (lf 137998775828502) (lf 9445602264933595545760)) (node (lf 1098999269653364884) (lf 3391845) (lf 138004682096714) (lf 1098999269653364884))) (node (node (lf 50031738707987) (lf 108203214782563847118798886) (lf 9371846792941266337816) (lf 104465953275966)) (node (lf 12953460909) (lf 17114800375) (lf 9371900847131911159852) (lf 12953460909)) (node (lf 1468229558850871362) (lf 3293455) (lf 138004682096666) (lf 1468229558850871362)) (node (lf 66526426767385) (lf 3506553) (lf 828759097586614280) (lf 66526426767385)))) (node (node (node (lf 9887797121270329483268) (lf 6241820749) (lf 1671244) (lf 12348751884)) (node (lf 2886000675) (lf 1941613) (lf 116561118134336) (lf 2886000675)) (node (lf 137451571470514) (lf 2056381) (lf 9372062987713613070400) (lf 137451571470514)) (node (lf 1679437) (lf 3473717) (lf 138001460477994) (lf 1679437))) (node (node (lf 10182981044251920580612) (lf 17114587355) (lf 112163071557696) (lf 12348375066)) (node (lf 7046750217) (lf 17114718439) (lf 125358016593996) (lf 7046750217)) (node (lf 17047216314) (lf 9445881521099734106334) (lf 1130525561388253192) (lf 17047216314)) (node (lf 1745107) (lf 3277139) (lf 138001460691006) (lf 1745107))) (node (node (lf 84122774184073) (lf 59930162520101) (lf 94568200896536) (lf 101166881308710)) (node (lf 129754989985965) (lf 1859763) (lf 139653412798566) (lf 129754989985965)) (node (lf 5033746499) (lf 3293443) (lf 1130507970141470742) (lf 5033746499)) (node (lf 14966907031) (lf 3391851) (lf 1130534363252768862) (lf 14966907031))) (node (node (lf 2214846491) (lf 135255434215622) (lf 116559775957036) (lf 12348883018)) (node (lf 2523156) (lf 2023655) (lf 8043645209526441345082) (lf 2523156)) (node (lf 48933166964805) (lf 3162391) (lf 1130512368859136032) (lf 48933166964805)) (node (lf 51133398278219) (lf 3375485) (lf 882780299661443080) (lf 51133398278219))))))
set_option maxRecDepth 524288 in
private def p11967 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc4c18d81a500f617740d5407b80f606ac05d86ce846f033c27241ab80a216b403d8001063e0c54189831b0b5e069c2d881a58d4e05640bac51b071101ee35a807a82e302ec2c8414d80020c5418b817080f7053403d8001062a0c5c05d859102e3045421b414d8b5201ee35a80510b5a0214000858f00420dc41fe83870dbe01ea09fc31506260c5c08a83350a1503c604280870b8101461898317027e0142077c313062e04ec0a4814d0af5014602882c300f3171c37085bc80a3000418a8313010a01e407782410586090c07886c503be15dc28d805102021b32028c011062a0c4c12285db0d4e0dfc299858907f60142078c1710d8903be16183cd0bbe06a42e94079810a03c416186e300420dcc1f583bd070203bc03c855b01e2021400082c30dc600841b983eb077a0e04077807906de0fec1c5831506260904121801102021a9c0ba81df0ab214f428d809282eb15fc2e6805b011d03be12286ef01dd05ce19a845481e3021416186e300420dd41f183cb00020c54189831701e205cc08a86b70a1505ce2d38085000208da078c08500420dc41fe8387000216ac08a807a81df05c40b9817502be1b1c2eb40018dce069400040518716024a000c6b50dce000418a8313048203bc12180110b7616fc07881df0d4e14cc03f855f006a01441bf83fb0d7903c618a83130d4e15f2077c00102e201542e381ab01de1b9c03c83bd07d60dcc010807f01e201f203cc1ab02e209c40af86c700f205d2077c0eb01de1632138c1ab02e605dc0c382750b2d00063738001034b00a4011831506261a9c2a140f182e20c5418980550d4e160414a858880fb0c5418986a70af1015616d82d306261692000c0f1022a0214373800100fa06942e581df0ac2174401a805506b506960cd800080fb05c40d285d50d89000607880e9010a1b9c010837307d60e04000807d052a172c0ef8561006a012402a85d080fb000407880e9010a00841b983eb07021b9c2ad807d0202172c0ef8560848b091401a804900aa176a03ec3150dce0c4c12080f101d20214010837307d60e0408a812b063e0c6c18b855b033201f435381b302b2141c09884fc848b173c0ef856680fb0b0c2e781df0202159a000c0f101d20214010837307d60ef41b883fd022a01f414a8079000205ca03cc1870ba100061c3800100f101f60b882db05a60c4c03e85a50bad01f607880e9010a00841b983eb077a0dc41fe838700fa0c4c0b98177030e09c416085da81e3091429d86f101e21b9a2adc59303be156c01a804900aa165a078c0f1010a00841b983eb077a168c2c686c30b42077c37546f1848a16aa377c1870bb5163e07280ed0b1d1bb62c686eb82021572373c6e70ba61bac37385df052a169a2e3c6b50b8d007e002801e8dcf1bac10285d706260c5c37385a308770c4c18b8115066a10ea375c6eb058616c42eec0c70bb9151e01580230a8d1bae10285d5858616bc06385d4848b09142d4c0c70b511ba62a580df09c7033c27146e7827e16f22d2c27f05810916161859c846b0dd41f183cb0b3e15e42d385ab066a08d412285a48d6f0cd435b46e58bbe08142eb45778ace06a42b0453b8b4606a42d54237866a08da028c0510091067629d857680fb0454000819d00f91b1636285cf034a175a271c141022a138a371c6e301de03c42c846e38b3603b42e34529862a0c4c2cf85a3066a081429446e1852a167a1f4c40307d20b2228dc31506260c5c09681310a150e2618a8313062e146c09984fe86b701e41ad83888d6f0a542e943cd835a1ada1bbc37701960e5e1e683968dbf167408a85ac8dbb03dc06f453d8a6614f21b4c36906d91b6e08a80ca8a6f14dc01046d9825e050a1d6c40307591b5e360838e8dab0fc41db4583860a158e18c83ef0806100229bc3e306e914ce29b855900b614ca29bc05500a614da29ec5630b06014429e46d385d60c12368c2ef060a040c05e81428ae303cc15b82c487e30fcc1f843c188060f02205c40d08160cea29dc56b052a15c229ac53b0a691b3e0d385948033065400c436987d60da2366c1a90b290eae20683aa8d9703f4364c39b06091b1e2ca82750b950dae1fe836a8d8b06a40d585ca8d8709d40af81768d830fac1c046bf87f60dfa0a6c3170626053409d46bd8716023a35dc0350d7300841b9835b86b60e0402443df88060f7a35bc1a70bad1ad618b8313027d0d9619c840b06ca0ffe1ff83188d3f0bac34f46b386920afc1a043a985d2059411581d486c70d8c1d4430f85d20c3a19dc2eb06750e6e1f7836188060e6a1a7c3f106c20edc0a1430b85ca0d3c18546b185e60cea1d1c40d07450e761ce814506c20eda357c0ff06230c64188839c879310341e446ad85ca0c2a355c361074e04121e8c3f30739091e12383f107e60f42186c347061914fe17981310205047e18b811e87070f8c1c1431187e6101216bc2f90615094e16a82dd03c90056036801483d30b9418841e383d20b5c0f1424d84a60944199424b849a092c199453b8a76081429f46a983ca078c17f8193832605ea0cbc197002d1a9e12782408d4b0c640a1840108060ed2103c21903320a8c1038319079210341ff429b8546066414d46a387de0f5e20183d68d4308640cc82088d3f0c1419c83ed0d3b1034205469b851607cc184469985de0c1a34bc12d022d) (ReplayFast.packedGroup 6 0xbf4090821102ca105a108c2b7026610b4095815f0852096c15280c905920a62068c00508320344109816506d6105a0b2c331065a1b72028c1c3047e0142068c00504260cc41968419008e0bbc20d8105074a08341d681a5076e1a5c0a180f301a2037c20b400580be108c002831b0832059402382ef0842106c0dc8217025a04141d283ad07d20694148869682cb1064025804702ca0d6404a825501aa08b4177842d02660cec0d0c6ab08210596002831b05de10942108215037207b434c83ef06c20f041f481a501fa073c12b829f04be02840b08091084d055e1b183f8800b011c01b80050256084206ac23d04a9001602f8423000a012c0308419008e00dc06a841b024e105c02181bf00f2084407f813306da0f442168273084a08540f9819b083a0aa40b2841e800b0014010804b00c200dc20c804702ae106c06ac12d0421001600283550849017e0e180e6803f106c1a6842c800b010c0df80e70096017c0108061006e1064026804706da07cc211821505de084407f839903ba0e8c1fc81a9020e0c140028115017e17d2002c63b0c82184431f85e70342009406a800500260da400f421185de03fc108810486db190c33581150cf1056e09380f702b50dae15280c907fe0eac08b435f88160fb21aec6a3060908de2b18698801b003411b433787a20eda118c23105760cda1adc22706650d161138078868705840e74341838201e2124c22f042a092219fc223038203ba08dc12f0235018e0b5806280f705a40df807a80fb05a403e43358262041218ec2dd02da027a18dc1bf01dd0c660b5809083b307641fb830686270bac183430f87de0c1a186c35706650b6e0e080ce85af04941994209842e0822169c6d502890b260eb819c8583158c183429d87e20c1a140c259053908260dc820884f70894073426d85ce02c200dc01b04da023a11cc1c3044208e4067427984f209ec1714275837e01e2139c2fd069608f40784271842a066a137c1bf075109b61b5838c8417082c1b6426b81fa0d841da814284d30e0c0b942458dae012211bc1cd007d022e045817281bb020c01a804881b7037419780da846b06a40ef814484230e8c1cc420f85ca0b5a106c3f3074d069620181a484170fac1bd41df87760ee20eec3bb0741076e1ea83d283b30f541e141d787ca0f820eac3e507b506f61f283d882ef10340bb41af881a0f720d5c3b1079d05d61f181748353102418c41a588020c620cec4070631066e202831882ef0f9c1644175877e06f2001c35f000505ce1ae800282e30be4187415f86261aca0aac2e506190536173826a827f0c4c1a2412186260d0208ec313067d03c6189834281df0ba40eb40ed862a0832073c315041d033e18a820a813f0b9c134409985ce09ba048c2e704d901f617481dc80f70ba40ec407985d20752031c2e903b5017618b812080ab0c5c08e4051862a0842011c0610095008602e804a80331ad4000401580420dd41f183cb0465000600080190ada15a405e85748003000400c85910b5a02f42e240018032163c04280010b2a168c04f8115002a168c2d7831f062a0c4c18e831701be152c067802709ca032c273839307fa0dc401082310d4e174a00ac31f063605642c085a30b5e0c7c18e83170dd1000600c83150626015435380510046045400c858f010a0c7c18a831d062e037c0008015019e009c272820503361664010809f06ed00060008315062e14d411b85308047045418a83130d4e008a028c31506261a9c2c780850b3a169c0d3820500a2000429c806d062a0c4c35385a70a8a009c010837507c60f2c04c82430465015618d831f003205642c7831506260154120824300c60454189831700f61262031c085062a16742a28579004e050404884a10722066c29b405586360c7c00c8159063e0c7418b80df00aa04540318079040a1614271854c80f30c5418b84ff09ca0504067854280c70c54011c317004616c202ac3150b3a15e42d38141040a128200ac54d040a0054028c31f063605540ba4023840a124a00cc019004606740428078804701542b78089004601442ab4055810a020c078855f00a3077c02a401980320b0c028806300fa1654080856080fb01f414a859a80fb040403e407b8262122a028c0190dda167a00cc01905860674028806303be067403d82950876174a03dc11503be0c5418b86e509250146028806380c616f2028c2d305b60a0418b811500a216542e585d704ea10e2028c115062a0c4c0288241052a0b4c16d8281062a0c5c2cd85cf0bb617840c282730a12140c0cc81af0a09014614a82d305b60a042e785df040a0142031c2950b8d014618a8317022a04fc284859b04e6178200cc31506260b0c02886a7000214e4031856b0b4e00642d582db05a61684140807b0a5101462d182c30b5606a42b580510af2039c01080250a89039e2d581a906e60fac1de80e703be16840af807b02ed039e2d581a90b4e081411a405180a203a4073859080a301442cf408b87c60df203ec07d0acd000604580010ada02ec2b4408b858600040ce407d852a157203dc5ab04ea1632028c0ed0b19008e0458572800301442a3800100a200a4077400180a2008c2a4814d00a2008c2a48051005201f403d85ab00020c5418981730b4d01ee02882c30a8d014635a81ab02e20144000831f062a)) (q (ReplayFast.packedGroup 6 0x7e42dc83c700ce1afc0278564811302240c6427f85de0b4a0b7c32905ce0ba4193816f034606da13bc03b099909a617481c082f30b44195811f000904060bc8283050e0a2413482e509ba0b34165810084d30b9425a417984ee0b9c172817903de13620bcc2e705ca1364142827f05b205e413442d985ce12c2134c2e705ca0ba40da826884ff0b9c16682cb04fe115a13bc2e705d2113c17282e9050e1142103c2f504ed01e6115807882af04cc1778285040e055c36942078166040a060c0c1040e17b2060c0c1017602dc32d40c18ca20304330402380460c6a0ecc1ed03b108ee0998116817b02f406180b90cbd02f632c80bd0c9d04fe11d813e84d314b429381ed0a5d01261348048820f05e417f825d04fd01260818107011201220d0c2e105b207920acc12701ee05620a7c2f303421ac20a3c14f028e0cca1abc35707690e76096811886af0eb408c418f855e0d5c07b82c482bf0aac0b4815e809f013c0c7429785420a5a1c9c39307390596150816486330ac418c401d801200720cdc2190335035e11380d685a70b4c1824337866e0f8a1fdc22f0d6106060c185ff0302182a04cc16d01310fce116825487cb0f9428f43eb825e04621f3c6650c0e02ec33940e381ee038a101c3ad07d2080c08c433585e60cd21f2c12d0a190f8e0978144830306043014035806a06421eec13107b90f8627681ed09d50f760998500878717ec33880bb0cc507ae1e185130a2e07ac28e43c3878607bc0f6851087b70f6c32f80bf0bed0f6e05e80c70be10f6617f827c852f096414b43d5845a054a1e9c13102850d7e11d833882b30d5c0ac40ef81de00dc357430f85d60d7a090c349024109b6177830e837b02a40de826c866f0cdc07f4277816609da1e8c13500a90f3e155830a83b30bbc0ec81ce87230aac1c84247848e0c1a1e6c1b90d410f2e15182a509dd0f1617781028043008435443c38a2a07cc28741678562059a1dfc0a701f90ef615782d687770aac04c434184460d021dcc519026214aa1d8c12505790ebe250821509450e9e17583a680f305ac03c43a98556057a1d3c2ed09bd0e8615082a509090e7e07f803701dd0e761ce84c4869f0d3c182439d842a131a1aec2a106ba05921cdc2ed05810c3e1f4830e8727085c10d84d0857b04f402a42bb857a0aec0178190871b0a6434c41d781e60b120cec19d03ae0e321c8c0a106150e2e150838a871b096c15c829687170a9415184f087130e2425c821d098d0e2610f821b09790da60f680e781ce0da21bbc13106ed0e1e15c837a87030284070437f85460a8425f431787360c0a171c25d05fe0b8a16bc31705ad0a761d782eb05390df601b80fe85030a84140437b85e604c419c437584b60bb41f4837485ab03fc1cd86d283c30b7416a81e082cf059c0af4377873a03fa1bac3ef06090dce01d847286bf0d7c1834371869a1a621a5c1a507de1b4a19ec2eb0581061e08585b68037009400d4109864e04220c1c183030d03561a580d481d303a436d415b86ae056a0a9c1310d6104761a4811c8137054c04d423f867a0902076c23f01d90db610b836c86df19fc34282950cd90db610f84ba839f085c0dc81ce832302040c84245811e02040178244832300b435c418f810206360178048831708cc0d5838483130d341824185830a062c2fe4187830e1a2c0c8868c830f06340c786908307060c0c481870d1d0dae1af86d282ff18140bf860086a706fc1a241d1842e07421a8c2f906a21ab2132c25905420992185c25d0299081e10385f285ef08ac18d4063837e08ac03142c7825e0cea105c0830d75007600e820b007d074e01d81d2837b06f407e429b85f20c2a131c1310d62050c11dc1df0825081e05a85f883d302f42f5415585ee0552084c32b0211035e1a5814901aa008406b41af88da00ec264411d857e0bec08e416584b2098a073c2c701cd057e12e809e827f04c40a2410182f209fa069c31100fb01f420c40c985f6057a03ec07d08560d4c08081e880fb105c03e80d30191035e0df823d05fa0792069c01f084a108c08081b301ae107a064c41700fa034c212842106ae03240d9841e81930a9410f83ff035e03241b5812b026610b411d84230372081c14d822d056e04fa069c101082e01f421282210452032421180d3083d035e06480d3833219a203ec41701a6007c2118215054a06a40ee807d084e02ae05580fc80fb007c2118215054a06941f781a903ba0dac0b282ef01fe0c1c01b81f300fa1072069c10105de108410d81ed060e0fbc1b081a501fa035c0698618869b0fbc1b080fe820304041a6436981fe07741fc8306869b0c4420b4347816203820dec1bd073d0c4609380f701a1040608084188293089c18d4101800a032406680ad014e192c0808653017a195a080c14902010b26099869e853f0c4407e429987de0d8407e426d84b2099211dc23b01d9040632a86310202192a0e8c1b903a108461a9820e803f088c00f41c1882a00ec21040e783a2012e07f81dd0789007e0e080e6800b007c002804708560be40258105074a0d8407e80a10152029c21384170566038419286ac80970be4179842d068e1ab200fc0050832007c025410984da0382068c2af01bd007e215812d0266106c00f810903d10016002841901a205960958213064604b4099841b085a) (ReplayFast.packedGroup 6 0x49c012805f006e052404d849902620bcc00a8339081e10442098361041a077c0a2808d04aa08b40c3401582620c9419782b7002a08b40eb8262802b0cc41928255002a023411a4015824a0052013c19303c1009617e823d01e1008e0a286d50da5006e26781ef096d005615181b3086900460da80168013049c0048351029200dc06b801f09520b542554009824e127c1a88127000a06d425481ef093500160028643024e0c940894005801204940024009802200ec004804d048600540f18253036a0b0c1ec817a802b19d433980150c6500460928127026e004200ac087040a069c0c580dc802300ec192833100120954026824300221a2404380150c7203741c28687035608140d38232802b019433c401184e600ec19283310012095402f8125024e004400a801b0d0208140128492803719f400ac02701ca0214079803b064a0cc40048255048601b400d801507cd006e30480bb0ccd005610281a700290046072804d0c4a187c032806d0c1e178c015820b034e188a004c0090c3e00241278613048600ec11e824f0012006c008804d00fe00a4025860f01ba1b041c780930046187406c8615016e185a011c125024e0504011404b80c2030a008c011024a00dc002806e804b04b409984aa8037002401d804d0096006c1c18024809700ec004804d071e1b04012c0dd0049006e01d8009003600962f180670c1d006e1ca8009049e08f401d801b024a049c066861b01d2008e09d86208037020c02682430c26023c016861d01b2186c04e86148013093c011803b0486049c00483510215002602680cd0c8e01fc00d8009008618aa011c03b024a049c0028353064a04841278149004601ac321835302920c94090824f004601ac30f8325029201ac090824f009a090c31a80dd0d820e3c0128646804706fc198832b063e0c940398023037e064c07d8279003e19bc34982950d29008e011810a8077049402f83250662049c04b8415007601040a4403b809600ec063404b8942127c07c804a818f0d4406340978846025c11e812f099e052401b80ff03ba0fe4107869909c1025e04b8254825f0dcc0254117811a0fca063c4d5039a012c266403b818e026c01d8490818f0bac18383ef075a0d8409780ff032e05f408b80c703fa080c148833c8097012c0e841cd84ee11c20d1c49f0436128a0cbc29d07d500ee0738491007611820cac12703230a84252418781fa098c05a853e82e3070c13d402385f2008c0b8405f8662017a0bec12f061d05be192820e82cf04cc358402580fe0092090c2270241038e157812701c5048e09183d0804b0094047415f84460b6a0a5c2b505ad04860a481bf00420d1207ac2e901e9046e0b583a88047008c0f340218042095208ac2ef0b05044e107810a81f300ec24f40f1826e03c207bc2fd024103d61aa835a818f00ec26240c5837e01e2048c2b30121030e00f860c8183119c23581ed08e102fe1ee83e4817b0ba402180f705ca042c2a8800705ca061a03ec3db078501de0608077017e05ba03bc0c10186031405c85ee803f05f4180807d003e033407c80ad021602f200fc1e904d201f400f8077018e110c219811f0761031e1558419024a0e040a58195025603cc1354077815a073200fc17d051609a40f4801f0546079422481b10895007e03e826903d201dc08f844302fa007c14581f904d210c422481b108960a7c06381990172197408a863c80ef044c00f817d051607e403e826903d204ec03b845b079e028414f4077803e05f414581f907fe0eac1e481a5081e01f413481e905d608c408d841b02fa068c026801f051607e403b81a5081e0ed4089812f0d4a0f8c19d80f50322081400286368237059c08d8443087a057c220411b825e046c19c82950c89059e1e6820902ce04bc08d8295067101f618881e9055601f406dc19701b509a6142817c823f0afc08f41fb8432107a0fcc1fb04fa07e20b3c43f0886059c21e41e5883a059c20f401f884607a400f817d050a10a200fc17d003e09741e780a1051610740b3841f05460a7a0d1c1a303ca09a413ec423043206c420f4269803e0976210821f0436107c0d9842483cb079420e41f98432085422281b3088d0796145817c834707940be81a3008210540fa81490849068e0f2817d03d20aac0d1841f05460a7c1cd80a1079e10a20f4c17d050e109a0f2c17d0382105421081f101cd068e115816b034507360be8287050a10bc1e78430837b02b41e7413f827e054a0cfc16904e9047e17d825d04f9036e091811e818f1a9414f80f30142036a05fc0bf018e03143264197815a0b7c0a641958566049406f417d853610aa0bcc07d026d05be0f485e88297049402a409f8562027a084c2a10379040610d84c88137124c10b84908113124c10a8494805f04bc1af83e2803b04bc1ab83e280270b44195811f021201f2003c1010b7205e400e809b003a09a4036816f005e013408082e50a8215942d980070056004c1b386bf0112170c0a5810a82df05e40be816e831b0bbc3654179805e007416582cf049e0792017c01d04d2019408085b8803b09a401b801d02f201ba00ec101003a07340cb85c8803b04042c3818d04d2040400e80670b710076134804d02020b2c16781e7032a153c2b28025036e00bc0cf801c831b04041218587002e09a4026810102fa))) (q (q (ReplayFast.packedGroup 6 0xe440c64047803e011a037c273025609fc04680d50426011e052811480670bbc00f830507de011c019806e8097012c29283870a4501ee12d82b9040d00b601682b305de01c400f830507f2077c1f6869d001e0d5411c807b0136024c03f84c306f615c41e9409b85de0c141f683a307de0d841f8807f00960204292404b8546012a03fc2ef060a0fe40ef800504e604ac0a180f301a100b6038801f001e003401680ab00df013400f806f001601fa042c2af068d00b6157807b001d007600e825b057200b41fa4071810a007c03882ef0136160a042c08b001d00a601b801f005101ee11382e9000a03d404281370001003e007801f00f60e2408a82a3097207b425e407b85de007c18283ef06c206fc04f8115054612f400f82ef060a0fbc1b0800f037e027c08a82a303e602d4256837d00f502d600f82ef060a0fbc1b081bf013e02ae1bf8114814b0a94044409f84260e7a007c3010216003a04dc2a30939024e151821f02290206098809280ff01fc0d9837e80ff007c00182ef058206cc037400d8102007c18082ef013e003404d845f054a160c233807f03660302006c09f05de020400f800d016a0c141f880c5016e045410980ab033e08e405240b7854a0a8c23a40b5801a027c177801f060a0fbc1b080b506fa0bda05ac2ef003e0e2c18283f108da0d740b08341015711a40cd8464814b11ac0f98462813f020400f809b013e022c177830507de0d840c680ff0142002c0d782b308ce0c2c0e2837508dd002e177830507de0d8407f800b0319027e04d83010102007c060809d042608ac08a82a308c9026e00f800d05de07040c4400d801a022e177801f060a0fbc019c36106fa0522006c08103ea07c4263808103ea0bbc00f830507de0d8404d82130456045415184bc8017002c18283ef04b20d7405283e900660574045800c813b0bbc18283ef06c2026e1be831a812f02a407e409385de03f41a780b507890206180810f001f007c341400385de0c0c1f783d704ca05941ef82a1075a0d8416080ab00060a8434c83ed05de02041604003801e096407f80a504da0574019800302e60e5c0ba81ff04020a5c140839d01d6032a048c1c906e9023e317860b00ae1922044c2a308f9021e09a8178810b0d541de402187c200840f984f4810707bc0fb8478810309641ae81c702ed01fe10f846480b30164265407982d20eea039c1270db901c624f821f093901be264821f097d01b612d81b904d901a60f984d680cf0a1c14584b080c305ac04f405f88f60aa42564059843e1302029c2a303320672027c2210665012e0cd84c4808f0e2c0d2403f85d60854117824680770fec124812b011a056201ac4af043a12b2018c22501d900be18e80ce805b0754103402b8202135a012c299060500860f781ed09d9002603c82dd06310016002816f0855001600281270012008401584a3069a1a6a010c025001200840168009000a017c09383af032a1aba016c00500be049c1d7802d00120cc4017819f093500be1b4849e805b001409384a300570024010802480530bbc0c44025800a049424a805f024a00140448009004a00a40f68490805304940738490804b06fc02f8125000a0224004833106e207cc246826f033e123c24b82a701dd007617682850609002600281250012007401281ed0929009600e800900be04940028089092a124c0ec81b9071a08dc0b0826104da028424b8257012100761988125001200dc18d8490802b096c1034009800a049c00480370662005418d84a303da127a00ac00500be049c00483af05de005425081b9071a08dc13683070142097c12b83ef094a0f041a18090802b0cc40938009006e0c6c24f400985de04b4004869907da0fe41d181df0206050c05a838c801304b41778037000a049c198831b00120d8400a827f028a0edc1068103017203f200ac2ef025a0c0402c80c1002a04141b183f9003e0c1200ac08d006e011c0858070801304b41d283b507de1b42002c05f024a049c002800906a20054096802b006e052400e82ef004a00a41d68697005e13140e581c5005900be0968029075a0464018836101fa1a5c00582ef005e00d41f1813f03be07f41018291035100d61988325011a016412a803f045a0de40a786bf009d00be0968029075a1a5c17781cb037200b61f48291034900961928025006e052400e81b50035007601b8149064a0cc401284e1039a013409682f3005a0f8c00e802f027e0ed40ef84d503fa080c14681a8805b04b4121808d04aa08b4131814f005a0204122402b801200540968325024e0494002802506a200ac07f839906c21a741d183ab076a1a5c08c84e1066e0dec0a983350db206b40758053006900ae0048021002900a61988325076a103c0a28117058d008609680ff073207741b083a307f20ed43684015824a0c941988127004a0d440048015007600a424c8149037e0d4c0108131045a012a014c009064a0cc40928127004a04e402f809b005600a4022849900c208b412a808d00d2051411a83b30d3a19dc147837a80c304941928127004a12641928331024a00241a88127004a005401d802b0097007c1b5403b8a1a0ddc07f808d0732095434e83d4805304940048325024e0094014802b82621262014c351024a00541928127004a04e40858628802b049400483250662) (ReplayFast.packedGroup 6 0x12c00f802d074e00f2006c48900f6121a005c3ef07820fc4025801b039e131c13882a5005a00fc27b4009800e002408d80248013001c008800902f6002c00b8267001d002e003800100c206da003c0030016001c014833e800f001c03383a1005d002e00880270092008c00684db0096002c01f801a801b06cc0064023801a06cc006822b00220c6c0248069006e0dc2006c031000f001c019400b8092135a003c0110016001c115828b0139001e02484d70096009c02484db06260fdc0ed83ed0d3a0ad409380070076006a003c007062a0894186400b8092009c26d801f00921b4c1f783ed0d3a002c00383ad05d60d6409382b5001a008c24b801b0592059c099823b0526080a00dc29b0036000c26a400d800e003200dc01b04221354015801f031a029c240401382da0ea2003c01f0026001c2ec4013806a0ca41958321064e004c00f80588027004c174806b0089004e00982e700d900d600f85b88027004c05e82e502160b9c057858b00a6013c016813d00f204c42da4011853600d40248010806b01242588039096a007c177830507de0d8412e803506fa018a01cc039096a007c1778583054a11ea01cc049004212c2017c25d022900b600180278246034a010c02b0006042c013802b0216000c0108019023a04e405f801f0cf5008601c802f000200b41208315004100b614d802b005900e600c802b0692000c089813702aa0324013402f81f600660158125057a01440158003069204940008113005e006411f8054805f0d24015811302aa0474013402d8216000c013402b856601ca013c06f09b9009600081b68043070c03f401b8092134a00cc01f06dd0016002801904ea0cb406f801904ea0c8c1a0826f0586063c1078076803305a40154011800212c2006c2290295000611c8351003606cc038801b004e0044006800106aa008400c8045039a1792010c01b004e003400083550042006402281cd0c4d00861aa800d004e006c238800100ae016c00c80450c59006e00d8001004e000c086815a8037000c01c8027008206d4008801f0366009c006800106aa006c0108255011e084c0fb802d00be0d2a010c00106aa006200dc043074e06d40d9801b0142009c00683550242007c0108025005e00b2012c01f0049010e1aa800d02420ea40d981b502d900be05b834a804f06cc0da82ab06aa00340008255044e004404c8351015a010c03a8311021500661138254801b0aac173800d000a0064125400d83660d4411e8027001a06f4056801b08b21174026844c804f0c44056801b0855000612782ab036606d4128802f0002009c173831f0556051c095808d001a001405282350835000615582e7049a1ad4000402785560d540138047058a03640564047836a011c161801700f9011e1a8815102220544032804703420172017c15f005d013615c82f1054601341dc8364804f0f3c155824f029a009c1dd400185ce0aac1aa8251000101fe17382e280f302a405384fa80df02cc0374077803e042c001867f00e3114c0cc844c80df007c331406d816201da02cc5550aa60cca000c0010665014e05480a709f1013e05480a709d1013610c80528013002400d4031815e00c2025c1ef03e6131a024c01f021100ce00f800b801600ca023c005025100ce0018031803e038c0198031012d00ce177801b060a0fbc1b083bf090900c617786c8803b0a8c08a401b8006038c018801b05de007c023847e8037000c00d801f05de0c141f78361077e038c044401b8062006c1c4806c80370bbc1e78031003e006c02c80910311006e1e780310006007c00d81b5067a0124177830307de0fb41d183c1096e137c26181630166012c01983c509120254095815880370f3c001801f03de06d42598049003a006a024c0e30073021c139403180f200c40718002806300e4024801f009a07cc02f8030809b012401c801f079600c2024c04d009e012423e821d00db007c08a404f8112013600f804b85de00f618b83be806300c401e40498072120a023c6c9077d00f624181f3006a045201cc3cf003e052401b80d7074e0622019c47303a6133a018c0a7031900b6041852103e211da011c359062a013a010c467042e11a200ac3a70609003e0c08183030a060c0bf400d83f6108a001c003001e0054006802d004606cc00f81b100660314177811f0072160c15280210062121c0368480804703140d982ef003e0134011801f0072160c152847e8073084c0768392805b007c016800e80670bbc18283ef06c2063407f8039007a00cc177830507da0e8c1f78361010100ce05083cf05de0c141f683a3009a137c1ba81bb014602cc024402d8016001415680e080470bbc18283f903be0fb41d1869d07de0d8426780ff02620f4c011837b05760cd2001c015001e003401581b305de007c026802d00060e842c1402b800a0212005c0a10319000e015800b0005005600781b30066003c177801f008e12ac18283ef06c2012c00a4047818a0c04177801f00de005418181b103d500561fa81d507de0d8400a804680df0adc07b812b05de0c141f683a307de0d8402380b30789012e15c804781fa02841e784a68067003c0d98033003e068c17781910b0500ce00f800f005b08ac04e400f805a003400782ef003e08e4038830507da0fc434e8033011601bc023836d0096)) (q (ReplayFast.packedGroup 2 0x3c00f801507ea075412e8013003a055c279401380f6139a008c48704ba007c007c2a50229003600480190017000c00482ab01b500260248426800f06c4000c0070602008400f800900220004025800d0752004c0b0817100160c22006c0070602008400480110002012c00f802d074e0c0c1fa81d5001a) (ReplayFast.packedGroup 1 0x14d842b000e000400280030016034a003c009000e041c0004007800e00b4006825d0006002400f802b0022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11967 : (runProg 5 (evenMask 217) (s11967,get4 s11967 0) p11967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h69 h78 h84 h90 h91 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3898 u14 14) 69) u78 78)
  have u20 := (R (R (R u69 (R Z4052 u14 14) 69) u78 78) u84 84)
  have u26 := (R (R (R u69 (R Z4060 u14 14) 69) u78 78) u90 90)
  have u27 := (R (R (R u69 (R Z4064 u14 14) 69) u78 78) u91 91)
  have u53 := (R (R (R u69 (R Z4108 u14 14) 69) u78 78) u117 117)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s11967 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z2302,Z3874,(R Z6861 u116 116)⟩,⟨(R u7 Z710 7),(R Z2665 u83 83),(R (R Z4929 u14 14) u78 78),(R (R Z7763 u28 28) u108 108)⟩,⟨(R u27 Z1358 27),Z3071,Z5519,(R u27 Z1358 27)⟩,⟨Z1821,Z3425,(R Z6328 u101 101),Z1821⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u126 Z2377 126),(R (R u69 (R Z4084 u14 14) 69) u78 78),(R (R Z7005 u70 70) u108 108)⟩,⟨Z864,(R u62 (R u53 Z2777 53) 62),(R (R Z4983 u14 14) u78 78),Z864⟩,⟨(R (R Z1499 u77 77) u85 85),(R u126 Z3200 126),Z5671,(R (R Z1499 u77 77) u85 85)⟩,⟨Z1934,Z3570,(R Z6468 u85 85),Z1934⟩⟩,⟨⟨(R (R (R (R Z487 u66 66) u73 73) u78 78) u90 90),(R (R Z2451 u79 79) u103 103),(R u69 Z4432 69),(R (R (R Z7356 u28 28) u77 77) u101 101)⟩,⟨(R u20 Z982 20),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R Z5007 u14 14) u78 78),(R u20 Z982 20)⟩,⟨Z1614,Z3259,(R Z6022 u116 116),Z1614⟩,⟨(R u121 Z2115 121),Z3708,Z6592,(R u121 Z2115 121)⟩⟩,⟨⟨Z575,Z2579,(R (R Z4737 u14 14) u78 78),(R (R Z7586 u83 83) u116 116)⟩,⟨(R (R Z1127 u70 70) u85 85),(R u121 Z2963 121),(R (R Z5056 u14 14) u78 78),(R (R Z1127 u70 70) u85 85)⟩,⟨Z1712,Z3333,(R Z6212 u101 101),Z1712⟩,⟨(R (R u107 Z2236 107) u108 108),Z3806,(R Z6712 u116 116),(R (R u107 Z2236 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2320 u61 61),Z3879,(R Z6878 u108 108)⟩,⟨(R u7 Z722 7),(R u20 Z2682 20),(R (R Z4936 u14 14) u78 78),(R Z7791 u108 108)⟩,⟨Z1439,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5561,Z1439⟩,⟨Z1828,Z3445,Z6348,Z1828⟩⟩,⟨⟨(R u7 Z339 7),(R u126 Z2388 126),(R (R u69 (R Z4104 u14 14) 69) u78 78),(R Z7128 u28 28)⟩,⟨(R u26 (R u20 Z879 20) 26),(R u62 Z2792 62),(R (R Z4989 u14 14) u78 78),(R u26 (R u20 Z879 20) 26)⟩,⟨(R (R Z1547 u78 78) u90 90),(R u126 Z3205 126),Z5831,(R (R Z1547 u78 78) u90 90)⟩,⟨(R u7 Z1993 7),Z3579,(R (R Z6488 u85 85) u116 116),(R u7 Z1993 7)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R Z2477 u64 64),(R u69 Z4496 69),(R (R Z7484 u108 108) u116 116)⟩,⟨(R u53 Z1032 53),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z5015 u14 14) u78 78),(R u53 Z1032 53)⟩,⟨Z1637,(R u126 (R u120 Z3292 120) 126),(R Z6068 u70 70),Z1637⟩,⟨Z2143,Z3733,(R Z6622 u116 116),Z2143⟩⟩,⟨⟨Z584,(R Z2607 u116 116),(R (R Z4743 u14 14) u78 78),(R (R (R Z7646 u28 28) u85 85) u101 101)⟩,⟨(R u7 Z1143 7),(R u126 (R u121 Z2997 121) 126),Z5241,(R u7 Z1143 7)⟩,⟨Z1752,Z3353,(R (R Z6244 u77 77) u83 83),Z1752⟩,⟨(R (R u107 Z2240 107) u108 108),Z3835,(R Z6793 u83 83),(R (R u107 Z2240 107) u108 108)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z2347 u77 77) u101 101),Z3883,(R (R (R Z6922 u28 28) u70 70) u77 77)⟩,⟨(R Z782 u14 14),(R u53 Z2726 53),(R (R Z4969 u14 14) u78 78),(R (R Z7828 u108 108) u116 116)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z3123 u108 108) u116 116),Z5591,(R (R Z1446 u84 84) u90 90)⟩,⟨Z1838,Z3472,(R Z6416 u83 83),Z1838⟩⟩,⟨⟨(R u1 Z392 1),Z2415,(R u69 Z4236 69),(R Z7203 u85 85)⟩,⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R u126 Z2815 126),(R (R Z4996 u14 14) u78 78),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90)⟩,⟨(R u27 Z1560 27),(R u126 Z3209 126),(R Z5956 u70 70),(R u27 Z1560 27)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z3613,Z6524,(R u120 (R u104 Z2068 104) 120)⟩⟩,⟨⟨Z551,(R u104 Z2495 104),(R u69 Z4584 69),(R (R Z7499 u83 83) u116 116)⟩,⟨Z1080,(R u121 Z2953 121),(R (R Z5029 u14 14) u78 78),Z1080⟩,⟨Z1644,(R u126 Z3302 126),(R Z6130 u28 28),Z1644⟩,⟨(R Z2159 u58 58),Z3760,(R (R Z6660 u101 101) u108 108),(R Z2159 u58 58)⟩⟩,⟨⟨(R Z595 u108 108),Z2613,(R (R Z4749 u14 14) u78 78),(R (R Z7695 u28 28) u116 116)⟩,⟨(R u7 Z1149 7),(R u57 Z3029 57),Z5262,(R u7 Z1149 7)⟩,⟨Z1765,Z3384,(R (R Z6272 u77 77) u101 101),Z1765⟩,⟨Z2258,Z3860,(R (R Z6808 u28 28) u83 83),Z2258⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R u62 Z2356 62),(R (R u69 (R Z4068 u14 14) 69) u78 78),(R (R (R Z6972 u28 28) u70 70) u85 85)⟩,⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R (R u53 Z2741 53) u61 61),(R (R Z4978 u14 14) u78 78),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z5630,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u53 Z1879 53),Z3563,(R Z6440 u83 83),(R u53 Z1879 53)⟩⟩,⟨⟨(R u26 Z450 26),(R u107 Z2428 107),(R u69 Z4404 69),(R Z7261 u108 108)⟩,⟨(R u20 Z974 20),(R u53 Z2836 53),(R (R Z5002 u14 14) u78 78),(R u20 Z974 20)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z3233 u61 61) u64 64),(R Z5984 u85 85),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u57 Z2089 57),Z3619,(R (R Z6562 u28 28) u116 116),(R u57 Z2089 57)⟩⟩,⟨⟨Z559,(R u57 (R u53 Z2512 53) 57),(R u69 Z4704 69),(R Z7512 u28 28)⟩,⟨Z1113,(R u121 Z2957 121),(R (R Z5045 u14 14) u78 78),Z1113⟩,⟨Z1656,(R u126 Z3306 126),Z6176,Z1656⟩,⟨(R Z2186 u108 108),Z3780,(R (R Z6694 u108 108) u116 116),(R Z2186 u108 108)⟩⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z2651,Z4867,(R (R Z7737 u28 28) u108 108)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R u121 (R u107 Z3047 107) 121),Z5301,(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u107 Z1799 107),Z3412,(R Z6304 u85 85),(R u107 Z1799 107)⟩,⟨(R Z2264 u43 43),Z3864,(R Z6837 u116 116),(R Z2264 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z2308,Z3875,(R Z6865 u108 108)⟩,⟨(R u7 Z716 7),(R u20 Z2670 20),(R (R Z4930 u14 14) u78 78),(R (R (R Z7764 u28 28) u108 108) u116 116)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R Z3092 u58 58) u64 64),Z5527,(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z1822,Z3427,(R Z6336 u108 108),Z1822⟩⟩,⟨⟨(R u7 Z335 7),(R u126 Z2380 126),(R (R u69 (R Z4092 u14 14) 69) u78 78),(R (R (R Z7023 u70 70) u101 101) u108 108)⟩,⟨(R u26 (R u20 Z866 20) 26),(R u62 (R u53 Z2780 53) 62),(R (R Z4984 u14 14) u78 78),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u126 Z1530 126),(R u126 Z3202 126),Z5712,(R u126 Z1530 126)⟩,⟨(R (R Z1975 u70 70) u101 101),Z3572,(R (R Z6472 u85 85) u101 101),(R (R Z1975 u70 70) u101 101)⟩⟩,⟨⟨(R (R (R (R Z491 u66 66) u73 73) u78 78) u90 90),Z2454,(R u69 Z4452 69),(R (R (R Z7358 u28 28) u77 77) u108 108)⟩,⟨(R u20 Z983 20),(R u120 (R u104 Z2914 104) 120),(R (R Z5011 u14 14) u78 78),(R u20 Z983 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3260,(R Z6044 u70 70),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z3713,(R Z6594 u116 116),(R u121 (R u107 Z2121 107) 121)⟩⟩,⟨⟨Z577,(R Z2581 u58 58),(R (R Z4739 u14 14) u78 78),(R (R (R Z7595 u28 28) u83 83) u116 116)⟩,⟨(R Z1128 u70 70),(R u121 Z2964 121),Z5222,(R Z1128 u70 70)⟩,⟨Z1723,Z3339,(R Z6220 u108 108),Z1723⟩,⟨(R (R u107 Z2237 107) u108 108),Z3823,(R (R Z6727 u70 70) u108 108),(R (R u107 Z2237 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2342 u101 101),Z3880,(R (R Z6879 u108 108) u116 116)⟩,⟨(R u7 Z725 7),(R u20 Z2686 20),(R (R Z4966 u14 14) u78 78),(R Z7799 u108 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z3118 u108 108) u116 116),Z5565,(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z1832,Z3469,(R Z6362 u28 28),Z1832⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z2391 126),(R (R u69 (R Z4116 u14 14) 69) u78 78),(R (R Z7133 u28 28) u108 108)⟩,⟨(R u26 Z882 26),(R u126 (R u120 Z2809 120) 126),(R (R Z4990 u14 14) u78 78),(R u26 Z882 26)⟩,⟨Z1553,(R u126 Z3206 126),Z5837,Z1553⟩,⟨(R u7 Z1996 7),Z3589,(R Z6492 u85 85),(R u7 Z1996 7)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u79 79) u91 91),(R u104 Z2482 104),(R u69 Z4536 69),(R (R Z7489 u83 83) u85 85)⟩,⟨(R Z1044 u5 5),(R u121 Z2949 121),(R (R Z5016 u14 14) u78 78),(R Z1044 u5 5)⟩,⟨Z1638,(R u126 Z3293 126),(R (R Z6080 u70 70) u101 101),Z1638⟩,⟨Z2149,Z3754,(R Z6632 u101 101),Z2149⟩⟩,⟨⟨Z586,(R Z2608 u116 116),(R (R Z4744 u14 14) u78 78),(R (R (R Z7648 u28 28) u85 85) u108 108)⟩,⟨(R u7 Z1145 7),(R u57 Z3019 57),Z5248,(R u7 Z1145 7)⟩,⟨Z1755,Z3373,(R (R Z6248 u77 77) u85 85),Z1755⟩,⟨Z2253,Z3854,Z6795,Z2253⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z2348,Z3886,(R (R Z6942 u70 70) u108 108)⟩,⟨Z783,(R u53 Z2732 53),(R (R Z4971 u14 14) u78 78),(R (R (R Z7838 u101 101) u108 108) u116 116)⟩,⟨Z1447,(R u126 (R u121 Z3151 121) 126),Z5596,Z1447⟩,⟨(R u104 Z1845 104),Z3519,(R Z6424 u83 83),(R u104 Z1845 104)⟩⟩,⟨⟨(R u1 Z396 1),(R Z2423 u43 43),(R u69 Z4372 69),(R Z7244 u108 108)⟩,⟨(R u27 (R u20 Z926 20) 27),(R u126 Z2816 126),(R (R Z4997 u14 14) u78 78),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u27 Z1566 27),(R u126 Z3210 126),Z5964,(R u27 Z1566 27)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z3614,(R Z6526 u116 116),(R u120 (R u104 Z2070 104) 120)⟩⟩,⟨⟨Z553,(R u104 Z2500 104),(R u69 Z4644 69),(R Z7501 u85 85)⟩,⟨Z1083,(R u121 Z2954 121),(R (R Z5030 u14 14) u78 78),Z1083⟩,⟨Z1649,(R u126 Z3303 126),(R Z6162 u116 116),Z1649⟩,⟨(R Z2162 u58 58),Z3762,(R Z6664 u101 101),(R Z2162 u58 58)⟩⟩,⟨⟨(R Z597 u108 108),Z2623,(R (R Z4750 u14 14) u78 78),(R (R Z7719 u101 101) u108 108)⟩,⟨Z1182,(R u57 (R u27 Z3031 27) 57),Z5267,Z1182⟩,⟨(R (R Z1787 u3 3) u43 43),Z3385,(R Z6284 u77 77),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2259,Z3861,(R (R Z6816 u83 83) u116 116),Z2259⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R u62 Z2360 62),(R (R u69 (R Z4072 u14 14) 69) u78 78),(R (R (R Z6978 u70 70) u85 85) u108 108)⟩,⟨(R (R (R Z808 u72 72) u78 78) u79 79),(R (R u53 Z2743 53) u61 61),(R (R Z4979 u14 14) u78 78),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),(R u126 Z3195 126),Z5631,(R (R Z1471 u30 30) u61 61)⟩,⟨(R u53 Z1885 53),Z3564,(R Z6448 u83 83),(R u53 Z1885 53)⟩⟩,⟨⟨(R u26 Z456 26),Z2430,(R u69 Z4420 69),(R (R Z7297 u28 28) u77 77)⟩,⟨(R u20 Z976 20),(R u53 Z2839 53),(R (R Z5004 u14 14) u78 78),(R u20 Z976 20)⟩,⟨(R (R Z1603 u79 79) u87 87),(R (R Z3234 u61 61) u64 64),(R Z6008 u101 101),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u57 Z2091 57),Z3620,Z6576,(R u57 Z2091 57)⟩⟩,⟨⟨Z564,(R u57 (R u53 Z2518 53) 57),(R u69 Z4708 69),(R Z7520 u116 116)⟩,⟨(R (R Z1123 u70 70) u85 85),(R u121 Z2958 121),(R (R Z5046 u14 14) u78 78),(R (R Z1123 u70 70) u85 85)⟩,⟨Z1658,Z3322,(R Z6184 u83 83),Z1658⟩,⟨Z2187,Z3789,(R Z6700 u108 108),Z2187⟩⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z2656,(R (R Z4925 u14 14) u78 78),(R (R Z7739 u28 28) u116 116)⟩,⟨(R (R (R (R Z1282 u73 73) u81 81) u90 90) u91 91),(R u121 Z3055 121),Z5302,(R (R (R (R Z1282 u73 73) u81 81) u90 90) u91 91)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3415,(R Z6312 u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨Z2295,Z3866,(R (R Z6846 u28 28) u116 116),Z2295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2310,Z3876,(R Z6867 u116 116)⟩,⟨(R u7 Z719 7),(R u20 Z2675 20),(R (R Z4931 u14 14) u78 78),(R (R Z7768 u28 28) u116 116)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5537,(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z1826,Z3430,Z6340,Z1826⟩⟩,⟨⟨(R u7 Z336 7),(R u126 Z2382 126),(R (R u69 (R Z4096 u14 14) 69) u78 78),(R (R Z7031 u70 70) u108 108)⟩,⟨(R u26 Z873 26),(R u62 (R u53 Z2781 53) 62),(R (R Z4985 u14 14) u78 78),(R u26 Z873 26)⟩,⟨(R u126 Z1535 126),(R u126 Z3203 126),Z5716,(R u126 Z1535 126)⟩,⟨(R u7 Z1990 7),Z3574,(R (R Z6480 u85 85) u108 108),(R u7 Z1990 7)⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u90 90),Z2461,(R u69 Z4472 69),(R (R Z7364 u77 77) u101 101)⟩,⟨(R u20 Z986 20),(R u120 (R Z2926 u116 116) 120),(R (R Z5013 u14 14) u78 78),(R u20 Z986 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3261,(R (R Z6056 u70 70) u85 85),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2140,Z3715,(R Z6596 u116 116),Z2140⟩⟩,⟨⟨Z578,(R Z2582 u58 58),(R (R Z4740 u14 14) u78 78),(R (R (R Z7619 u83 83) u101 101) u108 108)⟩,⟨(R u7 Z1137 7),(R u126 (R u121 Z2992 121) 126),Z5227,(R u7 Z1137 7)⟩,⟨Z1749,Z3341,(R Z6226 u116 116),Z1749⟩,⟨(R (R u107 Z2238 107) u108 108),Z3830,(R Z6742 u101 101),(R (R u107 Z2238 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2345 u77 77) u101 101),Z3881,(R (R Z6899 u70 70) u116 116)⟩,⟨Z758,(R u53 Z2720 53),(R (R Z4967 u14 14) u78 78),(R Z7801 u116 116)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z3119 u116 116),Z5586,(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z1833,Z3470,(R (R Z6404 u83 83) u85 85),Z1833⟩⟩,⟨⟨(R u7 Z342 7),Z2401,(R (R u69 (R Z4120 u14 14) 69) u78 78),(R (R Z7159 u101 101) u108 108)⟩,⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R u126 (R u120 Z2812 120) 126),(R (R Z4991 u14 14) u78 78),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90)⟩,⟨(R u27 Z1554 27),(R u126 Z3207 126),Z5838,(R u27 Z1554 27)⟩,⟨(R u7 Z1997 7),Z3591,Z6500,(R u7 Z1997 7)⟩⟩,⟨⟨Z546,(R u104 Z2488 104),(R u69 Z4548 69),(R Z7490 u83 83)⟩,⟨Z1076,(R u121 Z2951 121),(R (R Z5019 u14 14) u78 78),Z1076⟩,⟨Z1640,(R u126 Z3294 126),(R Z6092 u70 70),Z1640⟩,⟨Z2151,Z3756,(R Z6640 u108 108),Z2151⟩⟩,⟨⟨Z589,Z2611,(R (R Z4745 u14 14) u78 78),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩,⟨(R u7 Z1146 7),(R u57 Z3020 57),Z5251,(R u7 Z1146 7)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3375,(R Z6252 u77 77),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2254,Z3858,(R Z6804 u116 116),Z2254⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R u62 Z2351 62),(R (R u69 (R Z3976 u14 14) 69) u78 78),(R (R Z6955 u70 70) u108 108)⟩,⟨Z803,(R u53 Z2735 53),(R (R Z4972 u14 14) u78 78),(R (R Z7851 u108 108) u116 116)⟩,⟨Z1461,(R u126 (R u121 Z3156 121) 126),Z5610,Z1461⟩,⟨(R u104 Z1851 104),Z3522,(R (R Z6428 u83 83) u101 101),(R u104 Z1851 104)⟩⟩,⟨⟨(R u1 Z398 1),Z2425,(R u69 Z4380 69),(R (R Z7253 u28 28) u108 108)⟩,⟨(R u20 Z971 20),(R u126 Z2818 126),(R (R Z5000 u14 14) u78 78),(R u20 Z971 20)⟩,⟨Z1583,Z3231,(R Z5968 u77 77),Z1583⟩,⟨(R u120 (R u104 Z2073 104) 120),Z3615,(R Z6534 u28 28),(R u120 (R u104 Z2073 104) 120)⟩⟩,⟨⟨Z555,(R Z2503 u108 108),(R u69 Z4648 69),(R Z7503 u85 85)⟩,⟨Z1086,(R u121 Z2955 121),(R (R Z5034 u14 14) u78 78),Z1086⟩,⟨Z1654,(R u126 (R u120 Z3304 120) 126),(R Z6164 u116 116),Z1654⟩,⟨(R Z2183 u108 108),Z3763,(R (R Z6668 u101 101) u116 116),(R Z2183 u108 108)⟩⟩,⟨⟨(R Z598 u108 108),Z2632,Z4773,(R Z7727 u108 108)⟩,⟨(R u20 Z1187 20),(R u57 (R u27 Z3033 27) 57),Z5270,(R u20 Z1187 20)⟩,⟨(R (R Z1790 u3 3) u43 43),Z3386,(R (R Z6288 u77 77) u116 116),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2261,Z3862,(R (R Z6819 u28 28) u85 85),Z2261⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R u62 Z2362 62),(R (R u69 (R Z4076 u14 14) 69) u78 78),(R (R Z6988 u70 70) u108 108)⟩,⟨(R u1 Z817 1),(R (R u53 Z2744 53) u61 61),(R (R Z4980 u14 14) u78 78),(R u1 Z817 1)⟩,⟨(R (R Z1497 u77 77) u85 85),(R u126 Z3197 126),Z5636,(R (R Z1497 u77 77) u85 85)⟩,⟨(R u53 Z1888 53),Z3566,(R Z6452 u85 85),(R u53 Z1888 53)⟩⟩,⟨⟨(R u26 Z460 26),(R u107 Z2433 107),(R u69 Z4424 69),(R (R (R Z7326 u77 77) u83 83) u101 101)⟩,⟨(R u20 Z977 20),(R u53 Z2840 53),(R (R Z5005 u14 14) u78 78),(R u20 Z977 20)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),Z3257,(R Z6016 u108 108),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨(R Z2105 u43 43),Z3645,(R Z6580 u101 101),(R Z2105 u43 43)⟩⟩,⟨⟨Z573,(R u121 Z2535 121),(R u69 Z4732 69),(R (R (R Z7572 u83 83) u85 85) u101 101)⟩,⟨(R (R Z1125 u70 70) u85 85),(R u121 Z2961 121),(R (R Z5049 u14 14) u78 78),(R (R Z1125 u70 70) u85 85)⟩,⟨(R u1 Z1668 1),Z3323,(R Z6188 u85 85),(R u1 Z1668 1)⟩,⟨(R Z2188 u108 108),Z3801,(R Z6704 u116 116),(R Z2188 u108 108)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z2661 u83 83) u116 116),(R (R Z4926 u14 14) u78 78),(R (R (R Z7755 u28 28) u101 101) u108 108)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u121 (R u107 Z3056 107) 121),Z5510,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1818,Z3417,Z6316,Z1818⟩,⟨Z2299,Z3868,Z6856,Z2299⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2316 u61 61),Z3877,(R (R Z6870 u101 101) u108 108)⟩,⟨(R u7 Z720 7),(R u20 Z2681 20),(R (R Z4932 u14 14) u78 78),(R (R Z7783 u101 101) u108 108)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5541,(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z1827,Z3443,(R Z6342 u116 116),Z1827⟩⟩,⟨⟨(R u7 Z337 7),(R u126 Z2386 126),(R (R u69 (R Z4100 u14 14) 69) u78 78),(R Z7076 u101 101)⟩,⟨(R u26 (R u20 Z875 20) 26),(R u62 Z2789 62),(R (R Z4986 u14 14) u78 78),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u126 Z1541 126),(R u126 Z3204 126),Z5774,(R u126 Z1541 126)⟩,⟨(R u7 Z1992 7),Z3575,(R Z6484 u85 85),(R u7 Z1992 7)⟩⟩,⟨⟨Z493,(R (R Z2475 u40 40) u64 64),(R u69 Z4488 69),(R (R Z7449 u28 28) u108 108)⟩,⟨(R u20 Z989 20),(R u57 Z2940 57),(R (R Z5014 u14 14) u78 78),(R u20 Z989 20)⟩,⟨Z1635,(R u126 Z3291 126),(R Z6060 u70 70),Z1635⟩,⟨Z2141,Z3725,Z6600,Z2141⟩⟩,⟨⟨Z580,Z2596,(R (R Z4741 u14 14) u78 78),(R (R Z7627 u83 83) u108 108)⟩,⟨(R u7 Z1141 7),(R u126 (R u121 Z2996 121) 126),Z5234,(R u7 Z1141 7)⟩,⟨Z1750,Z3351,Z6232,Z1750⟩,⟨(R (R u107 Z2239 107) u108 108),Z3833,(R (R Z6769 u28 28) u77 77),(R (R u107 Z2239 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z2346 u77 77) u101 101),Z3882,(R (R Z6913 u70 70) u108 108)⟩,⟨(R Z780 u14 14),(R u53 Z2722 53),(R (R Z4968 u14 14) u78 78),(R (R Z7813 u108 108) u116 116)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z3120 u108 108),Z5588,(R (R Z1445 u84 84) u91 91)⟩,⟨Z1834,Z3471,(R Z6408 u83 83),Z1834⟩⟩,⟨⟨(R u1 Z389 1),Z2404,(R u69 Z4232 69),(R (R Z7168 u108 108) u116 116)⟩,⟨(R (R (R Z912 u81 81) u84 84) u90 90),(R u126 (R u120 Z2813 120) 126),(R (R Z4995 u14 14) u78 78),(R (R (R Z912 u81 81) u84 84) u90 90)⟩,⟨Z1557,(R u126 Z3208 126),Z5855,Z1557⟩,⟨(R u104 Z2067 104),Z3593,(R Z6512 u101 101),(R u104 Z2067 104)⟩⟩,⟨⟨Z547,(R u104 Z2489 104),(R u69 Z4568 69),(R (R Z7491 u28 28) u83 83)⟩,⟨Z1079,(R u121 Z2952 121),(R (R Z5020 u14 14) u78 78),Z1079⟩,⟨Z1642,(R u126 (R u120 Z3301 120) 126),(R (R Z6094 u70 70) u116 116),Z1642⟩,⟨(R Z2157 u58 58),Z3757,Z6652,(R Z2157 u58 58)⟩⟩,⟨⟨(R Z594 u108 108),(R Z2612 u116 116),(R (R Z4746 u14 14) u78 78),(R (R (R Z7683 u85 85) u108 108) u116 116)⟩,⟨(R u7 Z1148 7),(R u57 (R u27 Z3022 27) 57),Z5261,(R u7 Z1148 7)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3382,(R Z6260 u77 77),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2256,Z3859,(R Z6807 u83 83),Z2256⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u62 Z2354 62),(R (R u69 (R Z4056 u14 14) 69) u78 78),(R (R (R Z6967 u70 70) u83 83) u108 108)⟩,⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R (R u53 Z2740 53) u61 61),(R (R Z4973 u14 14) u78 78),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R u126 (R u121 Z3157 121) 126),Z5615,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u104 Z1857 104),Z3524,(R (R Z6436 u83 83) u108 108),(R u104 Z1857 104)⟩⟩,⟨⟨Z440,(R Z2427 u43 43),(R u69 Z4392 69),(R Z7259 u101 101)⟩,⟨(R u20 Z973 20),Z2825,(R (R Z5001 u14 14) u78 78),(R u20 Z973 20)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z3232 u61 61) u64 64),Z5972,(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z3616,(R (R Z6554 u28 28) u108 108),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩⟩,⟨⟨Z557,Z2507,(R u69 Z4676 69),(R (R Z7510 u85 85) u116 116)⟩,⟨Z1095,(R u121 Z2956 121),(R (R Z5036 u14 14) u78 78),Z1095⟩,⟨Z1655,(R u126 (R u120 Z3305 120) 126),(R Z6172 u77 77),Z1655⟩,⟨(R Z2185 u108 108),Z3776,(R Z6672 u101 101),(R Z2185 u108 108)⟩⟩,⟨⟨Z618,Z2635,Z4848,(R (R Z7735 u28 28) u101 101)⟩,⟨(R u120 Z1223 120),(R u121 Z3045 121),Z5276,(R u120 Z1223 120)⟩,⟨(R (R Z1791 u3 3) u43 43),Z3388,(R Z6292 u77 77),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2262,Z3863,(R Z6829 u28 28),Z2262⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u62 Z2365 62),(R (R u69 (R Z4080 u14 14) 69) u78 78),(R (R (R Z6997 u28 28) u70 70) u108 108)⟩,⟨(R u1 Z823 1),Z2772,(R (R Z4981 u14 14) u78 78),(R u1 Z823 1)⟩,⟨(R (R Z1498 u77 77) u85 85),(R u126 Z3199 126),Z5652,(R (R Z1498 u77 77) u85 85)⟩,⟨Z1924,Z3568,(R Z6460 u85 85),Z1924⟩⟩,⟨⟨(R Z462 u14 14),(R u107 Z2439 107),(R u69 Z4428 69),(R (R (R Z7333 u28 28) u77 77) u85 85)⟩,⟨(R u20 Z980 20),(R u120 Z2856 120),(R (R Z5006 u14 14) u78 78),(R u20 Z980 20)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z3258,Z6020,(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z3703,(R Z6588 u108 108),(R u121 (R u107 Z2112 107) 121)⟩⟩,⟨⟨Z574,Z2567,(R (R Z4734 u14 14) u78 78),(R (R Z7578 u28 28) u83 83)⟩,⟨(R (R Z1126 u70 70) u85 85),(R u121 Z2962 121),(R (R Z5050 u14 14) u78 78),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u1 Z1672 1),Z3325,Z6200,(R u1 Z1672 1)⟩,⟨(R u107 Z2233 107),Z3803,Z6708,(R u107 Z2233 107)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z2663 u83 83) u116 116),(R (R Z4927 u14 14) u78 78),(R (R (R Z7757 u28 28) u101 101) u116 116)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u121 (R u107 Z3058 107) 121),Z5513,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1820,Z3422,Z6324,Z1820⟩,⟨Z2300,Z3873,(R Z6859 u108 108),Z2300⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11967 ok11967)
