import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25932 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035945571099918422) (lf 90117) (lf 90117)) (node (lf 7449468971) (lf 8412634131997808754742) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 7231799291609604079624) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1044953872617635888) (lf 16577650871) (lf 16577650871))) (node (node (lf 81000834017446539126980612) (lf 900825489059938368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94905178124558541550665770) (lf 15033172026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 1071984263790706696) (lf 6510321741) (lf 6510321741)) (lf 3227925)) (node (node (lf 14295408773) (lf 918839882200645672) (lf 14295408773) (lf 14295408773)) (node (lf 117111747289221) (lf 9150548940839411433544) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643271) (lf 8191237155624174780436) (lf 128108608643271) (lf 128108608643271)) (lf 3457357)) (node (node (lf 2617548835) (lf 105564659515436) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601153036) (lf 136353669906516) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 15570763808) (lf 1957999) (lf 1957999)) (lf 1278091))) (node (node (node (lf 1335431) (lf 1117021359777448042) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 9150593966940080570422) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076770979996205891734) (lf 101164196855816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 1071965575314260038) (lf 1007675) (lf 1007675))) (node (node (lf 81605370723245044590002182) (lf 954875281658249292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738221944865) (lf 8265060184905422045248) (lf 35738221944865) (lf 35738221944865)) (node (lf 12913153249393488019486) (lf 828753600296828940) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195173)) (node (node (lf 12416376969) (lf 963886874261880872) (lf 12416376969) (lf 12416376969)) (node (lf 98531217785703672605851654) (lf 9150539935839179931724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 891795194289356822) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 30239724199971) (lf 8265096202707324796972) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731147) (lf 131956428636256) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713644) (lf 104465953177636) (lf 202317723713644) (lf 202317723713644)) (lf 963864887317676076))) (node (node (node (lf 10000343173) (lf 126454307012648) (lf 10000343173) (lf 10000343173)) (node (lf 1080969475564863632) (lf 12885426234) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622509781) (lf 6494019600652427411464) (lf 123709622509781) (lf 123709622509781)) (node (lf 1157561459784024256) (lf 8781541999571487998020) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 3288604689) (lf 1026938373254447190) (lf 3288604689) (lf 3288604689)) (node (lf 6644359235) (lf 8412679173491640680512) (lf 6644359235) (lf 6644359235)) (node (lf 17248821465) (lf 7305793435686459179020) (lf 17248821465) (lf 17248821465)) (lf 3309873)) (node (node (lf 10671579283) (lf 15704342568) (lf 10671579283) (lf 10671579283)) (node (lf 48933166948361) (lf 8634112166567665778764) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 7969876227838769135638) (lf 61030076801099) (lf 61030076801099)) (lf 3482023)) (node (node (lf 129204227498147) (lf 9150611975841031946284) (lf 129204227498147) (lf 129204227498147)) (node (lf 131956429357200) (lf 136355548954736) (lf 131956429357200) (lf 131956429357200)) (node (lf 17248952497) (lf 999900283486847014) (lf 17248952497) (lf 17248952497)) (lf 900825483422728199))) (node (node (node (lf 9740061023700435124228) (lf 918834390011314230) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633159703) (lf 963886874261880890) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 7305766411889671651336) (lf 16711950553) (lf 16711950553)) (lf 3293449)) (node (node (lf 12013723795) (lf 94561892663336) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 8855491103254022799424) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162520133) (lf 828753600833699860) (lf 59930162520133) (lf 59930162520133)) (lf 3260741)) (node (node (lf 4228112411) (lf 1008900880973905964) (lf 4228112411) (lf 4228112411)) (node (lf 128106595131529) (lf 8486511196778003169364) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 7969759136447480545306) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 97318390292621) (lf 7379562420672666271798) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7969624018563054534664) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 855785096081817648) (lf 1728691) (lf 1728691)) (lf 963880280480464968)))) (node (node (node (node (lf 155659) (lf 14362402902) (lf 155659) (lf 155659)) (node (lf 11879702699) (lf 8265096208204882935862) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1044917586049024008) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161204) (lf 972881985465417790) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112711552835717) (lf 1008911880117026880) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094124077) (lf 1080992560946430010) (lf 4094124077) (lf 4094124077)) (node (lf 1810637) (lf 7231799293808627335180) (lf 1810637) (lf 1810637)) (lf 3227927)) (node (node (lf 14295474325) (lf 1035933474257109032) (lf 14295474325) (lf 14295474325)) (node (lf 7822338331541218279556) (lf 9150611991234194735176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288199) (lf 1044943975133790228) (lf 135805324288199) (lf 135805324288199)) (lf 3490133)) (node (node (lf 6644097059) (lf 9150485875051465343020) (lf 6644097059) (lf 6644097059)) (node (lf 14832738507) (lf 8855446079352376918102) (lf 14832738507) (lf 14832738507)) (node (lf 62129856897071) (lf 972885277557686304) (lf 62129856897071) (lf 62129856897071)) (lf 112159246352424))) (node (node (node (lf 1597603) (lf 16107044875) (lf 1597603) (lf 1597603)) (node (lf 91880723694654925561987088) (lf 126456051843126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 972852292208590856) (lf 53332287348821) (lf 53332287348821)) (node (lf 761917) (lf 1071975470918910040) (lf 761917) (lf 761917))) (node (node (lf 1433745) (lf 1053954473460580428) (lf 1433745) (lf 1433745)) (node (lf 106115691389105) (lf 8855355995265201438784) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967038111) (lf 8191102043237306908684) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 14563844233) (lf 1080980466318344232) (lf 14563844233) (lf 14563844233)) (node (lf 127007083520195) (lf 8855401037858544992332) (lf 127007083520195) (lf 127007083520195)) (node (lf 132506789388489) (lf 7969741119849947774998) (lf 132506789388489) (lf 132506789388489)) (lf 3424613)) (node (node (lf 819750800901554310) (lf 9150539918246993887276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101173961) (lf 8855491123045232099428) (lf 15101173961) (lf 15101173961)) (node (lf 141303419363561) (lf 972886377069330468) (lf 141303419363561) (lf 141303419363561)) (lf 11543085067))) (node (node (node (lf 13221666949) (lf 864785696924631084) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 1080973869248479290) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 7231916385199915925512) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 1044957172494745668) (lf 3252619) (lf 3252619))) (node (node (lf 11879456905) (lf 14362574934) (lf 11879456905) (lf 11879456905)) (node (lf 15235326147) (lf 8412724209487914467392) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7969885229540465754124) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 121506572181645) (lf 819749694074175532) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512069) (lf 9150639015030982262860) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 7969885235038023893014) (lf 131407411962027) (lf 131407411962027)) (lf 3252619)) (node (node (lf 1053936882281627786) (lf 8855491092258906521644) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14430150867) (lf 107764488511556) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 7969876236634862157862) (lf 974931) (lf 974931)) (lf 954868679756480519))) (node (node (node (lf 1138699) (lf 1026920781068402742) (lf 1138699) (lf 1138699)) (node (lf 105015777091763) (lf 1053958868151468090) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832722075) (lf 7969876220142187741192) (lf 14832722075) (lf 14832722075)) (lf 3244301)) (node (node (lf 151734014066692) (lf 1053936877918584872) (lf 151734014066692) (lf 151734014066692)) (node (lf 117111478853827) (lf 7822338331533634011208) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382180388) (lf 1044926382947483668) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3260743)) (node (node (lf 10671579287) (lf 1116987273641410604) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 91262015537184) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 96768634470540) (lf 8265006136212335362102) (lf 96768634470540) (lf 96768634470540)) (node (lf 102762974726248130400518164) (lf 5534689829625983565832) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 999900284157935664) (lf 958549) (lf 958549)) (lf 954875280248963148)))) (node (node (node (node (lf 548883) (lf 15033171979) (lf 548883) (lf 548883)) (node (lf 11745452199) (lf 9150539923744552026166) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881991) (lf 882780298318970888) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956054201) (lf 891820490707484740) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7527046280383705464964) (lf 1080969474155085888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864796144030826654) (lf 7822320312737077985344) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101304989) (lf 7453178237092054122508) (lf 15101304989) (lf 15101304989)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 954873077803057192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670172896167501956) (lf 131954818023496) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870068535266394278) (lf 8191327227616722354196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277145)) (node (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 14832738501) (lf 125358687682646) (lf 14832738501) (lf 14832738501)) (node (lf 132507192090855) (lf 127556636950560) (lf 132507192090855) (lf 132507192090855)) (lf 125353386082344))) (node (node (node (lf 2483101701) (lf 94568469332008) (lf 2483101701) (lf 2483101701)) (node (lf 132504104607919) (lf 918839882200645690) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 828753600028393480) (lf 66526963769431) (lf 66526963769431)) (node (lf 1941725) (lf 7305793463174249873470) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 1008922875233304660) (lf 1433735) (lf 1433735)) (node (lf 140750441922744) (lf 8265096213702441074752) (lf 140750441922744) (lf 140750441922744)) (node (lf 53332555800609) (lf 7453277316283856453644) (lf 53332555800609) (lf 53332555800609)) (lf 3309867)) (node (node (lf 118759605059732) (lf 1117010363385823272) (lf 118759605059732) (lf 118759605059732)) (node (lf 1035937878814244998) (lf 8634085144969901506636) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117024664621465828) (lf 7969786155846221561878) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457383)) (node (node (lf 22542605918217) (lf 8634040091381441675308) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174915729) (lf 131956697071716) (lf 16174915729) (lf 16174915729)) (node (lf 141303419363505) (lf 7231916401692590342182) (lf 141303419363505) (lf 141303419363505)) (lf 12214255627))) (node (node (node (lf 188423) (lf 963864888726962220) (lf 188423) (lf 188423)) (node (lf 12416606357) (lf 963882476215304250) (lf 12416606357) (lf 12416606357)) (node (lf 16711885015) (lf 8191147077034557440008) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 8191327255104513048646) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 15033663584) (lf 1812111379) (lf 1812111379)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 1044957168736649228) (lf 15369789635) (lf 15369789635)) (lf 3375425)) (node (node (lf 990878240020267148) (lf 8264961094718503436332) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15638012103) (lf 136353133035596) (lf 15638012103) (lf 15638012103)) (node (lf 1071986469458493610) (lf 1044953870872805398) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3449251)) (node (node (lf 26941055131661) (lf 131952938975276) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761491) (lf 5682227753418909384712) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 7969885243834116915238) (lf 811059) (lf 811059)) (lf 963875879145439243))) (node (node (node (lf 614411) (lf 112160655638586) (lf 614411) (lf 614411)) (node (lf 12953526455) (lf 1008923970718318650) (lf 12953526455) (lf 12953526455)) (node (lf 14161633435) (lf 7969885227341442498568) (lf 14161633435) (lf 14161633435)) (lf 3162383)) (node (node (lf 14295408787) (lf 1008906378532012072) (lf 14295408787) (lf 14295408787)) (node (lf 125908377182403) (lf 112163608428616) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718603460) (lf 7305703368091958116372) (lf 127558718603460) (lf 127558718603460)) (lf 3490121)) (node (node (lf 14966579351) (lf 7822284272944942678060) (lf 14966579351) (lf 14966579351)) (node (lf 13758980291) (lf 125358553464916) (lf 13758980291) (lf 13758980291)) (node (lf 15906726093) (lf 882796790993436704) (lf 15906726093) (lf 15906726093)) (lf 117656804573195)) (node (node (lf 129754184654988) (lf 7822320307239519846454) (lf 129754184654988) (lf 129754184654988)) (node (lf 121510599237781) (lf 828743704423596040) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 7453367408067613327408) (lf 8121147447) (lf 8121147447)) (lf 13690830859)))) (node (node (node (node (lf 1204357) (lf 1117018061242564708) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 117659958689846) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 999873890375434248) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315055288) (lf 909835988728627270) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 385031) (lf 963880281889751112) (lf 385031) (lf 385031)) (node (lf 864796144030826654) (lf 9150485886046581620800) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826911) (lf 891789696731185164) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 7896026205551422750854) (lf 1008918473160097832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 47834058006599) (lf 8412670172889455689804) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 6272586621870053474326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 10773096719422698307588) (lf 8855355984270085161004) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906480269) (lf 126458870415456) (lf 15906480269) (lf 15906480269)) (node (lf 131957436268718) (lf 127554489204772) (lf 131957436268718) (lf 131957436268718)) (lf 327691))) (node (node (node (lf 4630618117) (lf 112160655638568) (lf 4630618117) (lf 4630618117)) (node (lf 864788446912544912) (lf 1035933474257109050) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 7969741112153366380552) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 1044943977952362558) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731789) (lf 1080980469271363668) (lf 2214731789) (lf 2214731789)) (node (lf 5033730115) (lf 8855392024062220468288) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 909828289194442764) (lf 15101321433) (lf 15101321433)) (lf 3522861)) (node (node (lf 1269787) (lf 1117018059967332392) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 8634103159368411021388) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 972878684648833046) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3285391)) (node (node (lf 58827831877675) (lf 8855446056262632734764) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429390024) (lf 136354877866086) (lf 131956429390024) (lf 131956429390024)) (node (lf 16175177905) (lf 882806693175001126) (lf 16175177905) (lf 16175177905)) (lf 131950455947322))) (node (node (node (lf 1237127) (lf 1116987276057837612) (lf 1237127) (lf 1237127)) (node (lf 1507476) (lf 1053954470104891450) (lf 1507476) (lf 1507476)) (node (lf 14564368585) (lf 891813890416492552) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 1044953874362466378) (lf 3178761) (lf 3178761))) (node (node (lf 5570256915) (lf 15436316774) (lf 5570256915) (lf 5570256915)) (node (lf 46734143692867) (lf 125357211287616) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 891794094777696276) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 2214846487) (lf 900814488306401324) (lf 2214846487) (lf 2214846487)) (node (lf 14564270277) (lf 8855401042256591503444) (lf 14564270277) (lf 14564270277)) (node (lf 7584194667) (lf 7010510430214329516058) (lf 7584194667) (lf 7584194667)) (lf 3187075)) (node (node (lf 33538393350157) (lf 954863182198292534) (lf 33538393350157) (lf 33538393350157)) (node (lf 1744981) (lf 828739306377019400) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 1044953871946547238) (lf 2023635) (lf 2023635)) (lf 918844284206678088))) (node (node (node (lf 1663115) (lf 125354795368506) (lf 1663115) (lf 1663115)) (node (lf 16711622839) (lf 1026943867054456890) (lf 16711622839) (lf 16711622839)) (node (lf 120960373571738) (lf 1044946173351772168) (lf 120960373571738) (lf 120960373571738)) (lf 3293455)) (node (node (lf 10537312389) (lf 116553870164008) (lf 10537312389) (lf 10537312389)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 127555698065428) (lf 61029808136231) (lf 61029808136231)) (lf 3293515)) (node (node (lf 1297089471455674384) (lf 8486367059599694495788) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1053954476615417994) (lf 9150639019429028773972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177901) (lf 891809487940616224) (lf 16175177901) (lf 16175177901)) (lf 126454307283046)) (node (node (lf 4228259887) (lf 109963377180726) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217428) (lf 8191020976244990836744) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130775) (lf 7969885249331675054128) (lf 16712130775) (lf 16712130775)) (lf 14228185172))))) (node (node (node (node (node (lf 155653) (lf 1053959967663112203) (lf 155653) (lf 155653)) (node (lf 4228243495) (lf 8486421108292781178934) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 7305586267904576503816) (lf 52232775721031) (lf 52232775721031)) (node (lf 1117028512710705334) (lf 882809992917844030) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 95118293082253) (lf 918839887569453120) (lf 95118293082253) (lf 95118293082253)) (node (lf 94905178124558541550665754) (lf 1053967664244621370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 7231790286609372577804) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 1745045) (lf 954868679756480552) (lf 1745045) (lf 1745045)) (node (lf 125907840311429) (lf 117661166649416) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726957799) (lf 1044942875622146068) (lf 135805726957799) (lf 135805726957799)) (lf 3342675)) (node (node (lf 2885984291) (lf 7527172396562072010796) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939107644646129676) (lf 8412724221582542372950) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929895) (lf 130854232637472) (lf 62129856929895) (lf 62129856929895)) (lf 94567060045864))) (node (node (node (lf 1597575) (lf 15704342539) (lf 1597575) (lf 1597575)) (node (lf 62125695672361) (lf 123157516910646) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061472918) (lf 882780298319003656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007725) (lf 127556906319946) (lf 1007725) (lf 1007725))) (node (node (lf 1187979) (lf 963882480913006668) (lf 1187979) (lf 1187979)) (node (lf 1441187619047702576) (lf 8412634137495366893632) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1576312102153994270) (lf 7231871351402665394188) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3162407)) (node (node (lf 14563860617) (lf 1008922871206674472) (lf 14563860617) (lf 14563860617)) (node (lf 98531217821732469624815622) (lf 116561923440716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 972859988789985302) (lf 132506789404873) (lf 132506789404873)) (lf 3514795)) (node (node (lf 56628540137507) (lf 8412670155297269645356) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989319) (lf 136354475212896) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171696) (lf 15570763812) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1035922481355735084))) (node (node (node (lf 13221568645) (lf 1277992) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 918844280247222330) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 7305676339897124077576) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371))) (node (node (lf 9731940489) (lf 1035945572509204566) (lf 9731940489) (lf 9731940489)) (node (lf 13356277955) (lf 8855401031261475225664) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564942040) (lf 7969876222341210996748) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359031)) (node (node (lf 711654513434574986) (lf 1117024657037197352) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1477229061188665412) (lf 9150621000632472748108) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030076604459) (lf 8191237156723686408214) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 783720904639398026) (lf 125355869110316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 891789700288266252) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 127555698212902) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 900825483422728203))) (node (node (node (lf 9740205138888510980100) (lf 954863187030343734) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578662) (lf 1008922871206674490) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1044939576281907208) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 14161207443) (lf 864785690750451752) (lf 14161207443) (lf 14161207443)) (node (lf 97926090784102505085681668) (lf 128655746220096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382426180) (lf 7231871355800711905300) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439)) (node (node (lf 6375596059) (lf 1035922479140782124) (lf 6375596059) (lf 6375596059)) (node (lf 15638143177) (lf 8634085149367948017748) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 8781415875692177211418) (lf 7584194637) (lf 7584194637)) (lf 3441021)) (node (node (lf 130304007577771) (lf 7527136373262611120182) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400632900) (lf 8190984947447971807240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135255098540210) (lf 882806693846089776) (lf 135255098540210) (lf 135255098540210)) (lf 1026930675263766600)))) (node (node (node (node (lf 286731) (lf 1035951068658057312) (lf 286731) (lf 286731)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 747672307484590088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583256) (lf 999903583229689918) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112711552966797) (lf 1026926278626541632) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362575917) (lf 15704342586) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 7453160222693544607756) (lf 1810589) (lf 1810589)) (lf 3277079)) (node (node (lf 14295408773) (lf 1116998268757737512) (lf 14295408773) (lf 14295408773)) (node (lf 8412634141899923931268) (lf 125357748158536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 8781541973183208931348) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 11476983971) (lf 109962706092076) (lf 11476983971) (lf 11476983971)) (node (lf 15906480331) (lf 9150593984532266614870) (lf 15906480331) (lf 15906480331)) (node (lf 61030076833839) (lf 999906875724562464) (lf 61030076833839) (lf 61030076833839)) (lf 116557292929064))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91882494582086001678942224) (lf 128655075131446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106603593) (lf 127552475922440) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020074998952721350716) (lf 127558248497246) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302667) (lf 1117004868243882060) (lf 1302667) (lf 1302667)) (node (lf 141300197744817) (lf 9150503900445091135552) (lf 141300197744817) (lf 141300197744817)) (node (lf 123160269340830) (lf 1044926382410612748) (lf 123160269340830) (lf 123160269340830)) (lf 3162411)) (node (node (lf 14564139157) (lf 1117009263874179112) (lf 14564139157) (lf 14564139157)) (node (lf 127008023060679) (lf 117661435084876) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 1044926383081701398) (lf 136904835899593) (lf 136904835899593)) (lf 3457381)) (node (node (lf 1035927981061849222) (lf 116559775957036) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174915785) (lf 9150639028225121796196) (lf 16174915785) (lf 16174915785)) (node (lf 16175194345) (lf 999917870841004068) (lf 16175194345) (lf 16175194345)) (lf 963870384875814966))) (node (node (node (lf 882786900221427845) (lf 900814493943660588) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1466515) (lf 1117002666804314170) (lf 1466515) (lf 1466515)) (node (lf 15101272279) (lf 7305703361494888349704) (lf 15101272279) (lf 15101272279)) (node (lf 3260675) (lf 1071984267817238596) (lf 3260675) (lf 3260675))) (node (node (lf 1187977) (lf 1026943870812586080) (lf 1187977) (lf 1187977)) (node (lf 13624729795) (lf 8486511185782886891584) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 1044943974596919308) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 86321998758028) (lf 7084369473998944649260) (lf 86321998758028) (lf 86321998758028)) (node (lf 119310502125765) (lf 128656551526476) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 8191246163922941165590) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 1053937981793255562) (lf 9150638997438796218412) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1745107) (lf 107764488560708) (lf 1745107) (lf 1745107)) (node (lf 1007715) (lf 8191237165519779430438) (lf 1007715) (lf 1007715)) (lf 954868679756480523))) (node (node (node (lf 106507) (lf 12215091254) (lf 106507) (lf 106507)) (node (lf 105015642841239) (lf 1080980466318344250) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005387) (lf 8191237149027105013768) (lf 14967005387) (lf 14967005387)) (lf 3260685)) (node (node (lf 1243039678052057092) (lf 1116987273641295912) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125907571876035) (lf 8265060189303468556360) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132933) (lf 8781397857995132813332) (lf 130307766132933) (lf 130307766132933)) (lf 3293511)) (node (node (lf 12819095707) (lf 11543199788) (lf 12819095707) (lf 12819095707)) (node (lf 58829174317131) (lf 8634103163766457532500) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315497005) (lf 96760244764704) (lf 7315497005) (lf 7315497005)) (lf 10470121479)) (node (node (lf 129754184655018) (lf 8412580088802280210486) (lf 129754184655018) (lf 129754184655018)) (node (lf 119311307530437) (lf 666607513789169672) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 127555698294832) (lf 2023543) (lf 2023543)) (lf 963882476215304203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267681312868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226795) (lf 116560447045686) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 891787497707929608) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 999906881764573252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 385041) (lf 12886179904) (lf 385041) (lf 385041)) (node (lf 105565935550638) (lf 7896107289032050409536) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832804045) (lf 76968230125580) (lf 14832804045) (lf 14832804045)) (lf 3195163)) (node (node (lf 10256777044239291965446) (lf 1026930672914726952) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1630279) (lf 136352864600136) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 1044953870738587668) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162463)) (node (node (lf 15235113123) (lf 8412634126500250615852) (lf 15235113123) (lf 15235113123)) (node (lf 15906480325) (lf 8634103170363527299168) (lf 15906480325) (lf 15906480325)) (node (lf 132507192090799) (lf 999917870841004064) (lf 132507192090799) (lf 132507192090799)) (lf 131950455947304))) (node (node (node (lf 4630585349) (lf 100066027552808) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607917) (lf 954868679756480570) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882121) (lf 7231871349203642138632) (lf 66526426882121) (lf 66526426882121)) (node (lf 17181802716) (lf 8191237178713918963774) (lf 17181802716) (lf 17181802716))) (node (node (lf 1433759) (lf 1026937273742819412) (lf 1433759) (lf 1433759)) (node (lf 140750441873584) (lf 8412670166292385923136) (lf 140750441873584) (lf 140750441873584)) (node (lf 1585320401457348696) (lf 8191147079233580695564) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326251)) (node (node (lf 972878684649324680) (lf 1080987063388209192) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8486466154191170060422) (lf 8855446073854818779212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 855785094336987158) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359083)) (node (node (lf 26940786663433) (lf 8412724198492798189612) (lf 26940786663433) (lf 26940786663433)) (node (lf 16175079625) (lf 136354743648356) (lf 16175079625) (lf 16175079625)) (node (lf 16175194289) (lf 7969786164642314584102) (lf 16175194289) (lf 16175194289)) (lf 116557561364538))) (node (node (node (lf 319495) (lf 1008900885000749100) (lf 319495) (lf 319495)) (node (lf 1507506) (lf 1008918473160097850) (lf 1507506) (lf 1507506)) (node (lf 123709622493385) (lf 1044931879700398088) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 1044953874094030918) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 1053967667600113764) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7231799298206673846292) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 120956816359564) (lf 8855256905078282829868) (lf 120956816359564) (lf 120956816359564)) (node (lf 13490512009) (lf 8265105231896812109908) (lf 13490512009) (lf 13490512009)) (node (lf 1062978719843958954) (lf 1071984264730230806) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3473785)) (node (node (lf 59926672416811) (lf 136350985551916) (lf 59926672416811) (lf 59926672416811)) (node (lf 14430134467) (lf 630578716770140168) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8191246172719034187814) (lf 679987) (lf 679987)) (lf 1116998269764829248))) (node (node (node (lf 1155211) (lf 116558702215226) (lf 1155211) (lf 1155211)) (node (lf 1515703) (lf 1053959967663112250) (lf 1515703) (lf 1515703)) (node (lf 122060556353738) (lf 8191246156226359771144) (lf 122060556353738) (lf 122060556353738)) (lf 3211535)) (node (node (lf 10537312403) (lf 12214255656) (lf 10537312403) (lf 10537312403)) (node (lf 117111747322053) (lf 7896161336625625464904) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741859012) (lf 1044931880505704468) (lf 129757741859012) (lf 129757741859012)) (lf 3162443)) (node (node (lf 14966841503) (lf 7896071249239915102252) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 9150621005030519259220) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 891803990382395424) (lf 15906726061) (lf 15906726061)) (lf 136348502523915)) (node (node (lf 1433647) (lf 7896107283534492270646) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 7305577260705321746440) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986798647) (lf 7969876242132420296752) (lf 7986798647) (lf 7986798647)) (lf 1026937272333533268)))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 8412724203990356328502) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 127552475889672) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531562716496056) (lf 972886383511928902) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 385055) (lf 1008916278163537992) (lf 385055) (lf 385055)) (node (lf 105015575691422) (lf 109964048269376) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690001999) (lf 909804095509102604) (lf 53332690001999) (lf 53332690001999)) (lf 3211553)) (node (node (lf 10134659209) (lf 1026932871938015272) (lf 10134659209) (lf 10134659209)) (node (lf 56630151028807) (lf 8486457149184428113996) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 882787994900365334) (lf 132506789404901) (lf 132506789404901)) (lf 3342687)) (node (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 8855491120846208843872) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131957436235950) (lf 101166881308708) (lf 131957436235950) (lf 131957436235950)) (lf 864785690750451719))) (node (node (node (lf 4630683653) (lf 116558702215208) (lf 4630683653) (lf 4630683653)) (node (lf 1080969475564880044) (lf 1053947873035026490) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526963769417) (lf 8191102041038283653128) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952545) (lf 7453376426261984362564) (lf 17248952545) (lf 17248952545))) (node (node (lf 3288473613) (lf 1117009266290393172) (lf 3288473613) (lf 3288473613)) (node (lf 5570601027) (lf 9150539929242110165056) (lf 5570601027) (lf 5570601027)) (node (lf 141302345490649) (lf 127555697999884) (lf 141302345490649) (lf 141302345490649)) (lf 3178801)) (node (node (lf 1270031589404983306) (lf 15301640232) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 48933166964805) (lf 8855464088253328293964) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 999900282413105174) (lf 1925227) (lf 1925227)) (lf 3309935)) (node (node (lf 58827831861283) (lf 123156845821996) (lf 58827831861283) (lf 58827831861283)) (node (lf 123158994157712) (lf 9150666053121420951658) (lf 123158994157712) (lf 123158994157712)) (node (lf 17248952553) (lf 891813892429758502) (lf 17248952553) (lf 17248952553)) (lf 136348770959418))) (node (node (node (lf 1368199) (lf 11544002604) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 1080976068271767610) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 999900281473581064) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 1044957173836922968) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 15704752234) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 8634112159970596012096) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442819) (lf 999880487445200916) (lf 15772442819) (lf 15772442819)) (lf 3547567)) (node (node (lf 4228128799) (lf 918828887084318764) (lf 4228128799) (lf 4228128799)) (node (lf 15638012101) (lf 9150548947436481200212) (lf 15638012101) (lf 15638012101)) (node (lf 7315742821) (lf 7231889373497756303386) (lf 7315742821) (lf 7315742821)) (lf 3219847)) (node (node (lf 90673421238059478307651620) (lf 1008906378532044854) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972369477) (lf 7231754255613330292744) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 891813892698193962) (lf 2023603) (lf 2023603)) (lf 918844280247222283))) (node (node (node (lf 1155085) (lf 128653330300986) (lf 1155085) (lf 1155085)) (node (lf 1581241) (lf 1053965465221333050) (lf 1581241) (lf 1581241)) (node (lf 122059885199514) (lf 8191327221019652587528) (lf 122059885199514) (lf 122059885199514)) (lf 3326223)) (node (node (lf 1286293) (lf 128649974464552) (lf 1286293) (lf 1286293)) (node (lf 117111478853765) (lf 116561655005256) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219142) (lf 7305766418486741418004) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342667)) (node (node (lf 10625756967207516225552) (lf 8633941012189639344172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1679437) (lf 128657088397396) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 104465953177632) (lf 15906676941) (lf 15906676941)) (lf 136349911933048)) (node (node (lf 7449485359) (lf 7822338321638029361206) (lf 7449485359) (lf 7449485359)) (node (lf 972894631594852500) (lf 1044916486537379848) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130743) (lf 8191246178216592326704) (lf 16712130743) (lf 16712130743)) (lf 14227767307))))) (node (node (node (node (node (lf 286725) (lf 1080981567373705302) (lf 286725) (lf 286725)) (node (lf 7449468967) (lf 8855355989767643299894) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 7969669054559328321544) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 891817192172601406) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 954868684588482624) (lf 95118293049477) (lf 95118293049477)) (node (lf 94905178115550791936065562) (lf 15301640250) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843421) (lf 7305577262904345001996) (lf 1843421) (lf 1843421)) (lf 3162391)) (node (node (lf 10537312389) (lf 1008911876090232872) (lf 10537312389) (lf 10537312389)) (node (lf 125908377182341) (lf 9150593976835685220424) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 7453376399873705295892) (lf 131407277777095) (lf 131407277777095)) (lf 3375445)) (node (node (lf 2886000675) (lf 8265042159511796252716) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285601103884) (lf 8486511197877514797142) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856929871) (lf 891817184522125344) (lf 62129856929871) (lf 62129856929871)) (lf 9060171816))) (node (node (node (lf 1597579) (lf 1117024658043895920) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 8855464076158700388406) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 891787497707962376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 893021) (lf 999917876880851032) (lf 893021) (lf 893021))) (node (node (lf 1187975) (lf 1008918477186793548) (lf 1187975) (lf 1187975)) (node (lf 1441187619047702560) (lf 8486421113790339317824) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321431) (lf 7305658327697637818380) (lf 15101321431) (lf 15101321431)) (lf 3211559)) (node (node (lf 14564139159) (lf 1026937269984591912) (lf 14564139159) (lf 14564139159)) (node (lf 98531217821735768159698950) (lf 8265105227498765598796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 828753600967917590) (lf 136904835915977) (lf 136904835915977)) (lf 3375461)) (node (node (lf 88858040197222780681601030) (lf 8634031084182186917932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 127556100014116) (lf 202317723713584) (lf 202317723713584)) (lf 1080958477629521964))) (node (node (node (lf 10000375941) (lf 819749700650844204) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 954873077803057210) (lf 3959873587) (lf 3959873587)) (node (lf 14564384981) (lf 828759097586614280) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 8191327254005001420868) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1080981568782991446) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 9150548936441364922432) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1044942875085275148) (lf 1859683) (lf 1859683)) (lf 3522871)) (node (node (lf 86322065875085) (lf 16107044904) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477229061188665352) (lf 126457528238156) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 109412288167125515646877738) (lf 1044942875756363798) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391859)) (node (node (lf 8633859947400709554314) (lf 8634112148975479734316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 101166210785318) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 1071957877524906022) (lf 1007735) (lf 1007735)) (lf 918839882200645639))) (node (node (node (lf 13490004101) (lf 963870386285101110) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503578646) (lf 1026937269984591930) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9150593986187843240136) (lf 7305793433487435923464) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3178765)) (node (node (lf 12013756563) (lf 954857684640038952) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 9150666030031676768320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426148) (lf 7305658332095684329492) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211591)) (node (node (lf 4228112407) (lf 1053936877918699564) (lf 4228112407) (lf 4228112407)) (node (lf 14564270217) (lf 8855446078252865290324) (lf 14564270217) (lf 14564270217)) (node (lf 7584194605) (lf 7010555466210603302938) (lf 7584194605) (lf 7584194605)) (lf 3473789)) (node (node (lf 130303739125901) (lf 7822284278442500816950) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 1044912088490803208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991349) (lf 891813893100847152) (lf 991349) (lf 991349)) (lf 1035937874518523976)))) (node (node (node (node (lf 548875) (lf 1117015861950873696) (lf 548875) (lf 548875)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 792708304429383688) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307144792) (lf 127556101013566) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6346382602072256233604) (lf 1035933477881299008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35738356244535) (lf 16643981370) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 7969669056758351577100) (lf 15101305045) (lf 15101305045)) (lf 3293463)) (node (node (lf 1237015) (lf 12885426216) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 126457259802696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941383) (lf 8191264177221939052564) (lf 135805726941383) (lf 135805726941383)) (lf 3178841)) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 13758980237) (lf 123159664394326) (lf 13758980237) (lf 13758980237)) (node (lf 110620845065368920025317422) (lf 127556502716448) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 117656804573224))) (node (node (node (lf 872488965) (lf 16643981323) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 136351656640566) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882133) (lf 6272640657369000624136) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105581) (lf 1071978769453793374) (lf 2105581) (lf 2105581))) (node (node (lf 1433739) (lf 13691486284) (lf 1433739) (lf 1433739)) (node (lf 141300197695665) (lf 112163071557696) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (lf 3195179)) (node (node (lf 101165137297544) (lf 14227767336) (lf 101165137297544) (lf 101165137297544)) (node (lf 127008023044291) (lf 8412724216084984234060) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803273) (lf 828759098526138390) (lf 136905372803273) (lf 136905372803273)) (lf 3506533)) (node (node (lf 1035927981531652230) (lf 8265105209906579554348) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758963857) (lf 128658162139236) (lf 13758963857) (lf 13758963857)) (node (lf 132507192074417) (lf 828755801064947750) (lf 132507192074417) (lf 132507192074417)) (lf 1116992772206690358))) (node (node (node (lf 1105927) (lf 918828892453175340) (lf 1105927) (lf 1105927)) (node (lf 12282388643) (lf 13422362682) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043081) (lf 7453277314084833198088) (lf 136903762043081) (lf 136903762043081)) (node (lf 3318163) (lf 7969903275824812474438) (lf 3318163) (lf 3318163))) (node (node (lf 1450129) (lf 1035951070067343456) (lf 1450129) (lf 1450129)) (node (lf 14161600707) (lf 8634085138372831739968) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 7969903243938975268876) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 120956816408724) (lf 7527091331768779194412) (lf 120956816408724) (lf 120956816408724)) (node (lf 128106595147973) (lf 9150666036628746534988) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071986469458690250) (lf 1044943975268007958) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408249)) (node (node (lf 1417261) (lf 128654404042796) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 127556100513854) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 1044942876830105638) (lf 1007699) (lf 1007699)) (lf 954868683447631936))) (node (node (node (lf 221195) (lf 105563585773626) (lf 221195) (lf 221195)) (node (lf 135802505322647) (lf 1117009263874179130) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005339) (lf 1044942874816839688) (lf 14967005339) (lf 14967005339)) (lf 3293453)) (node (node (lf 151738241949700) (lf 11543085096) (lf 151738241949700) (lf 151738241949700)) (node (lf 117111747289283) (lf 8633995070778330677320) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070778040516) (lf 1044928581970771988) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342663)) (node (node (lf 14966579355) (lf 7379562415175108132908) (lf 14966579355) (lf 14966579355)) (node (lf 12175202411205714526218) (lf 8855464092651374805076) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177963) (lf 792724797103849504) (lf 16175177963) (lf 16175177963)) (lf 10470088715)) (node (node (lf 1062946280693907596) (lf 9150449851752004452406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 6124985639985762959368) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 8781505959779352690736) (lf 8121147495) (lf 8121147495)) (lf 1026932874287022156)))) (node (node (node (node (lf 1106053) (lf 1080989263955099748) (lf 1106053) (lf 1106053)) (node (lf 16040452267) (lf 8265105215404137693238) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 909801896485847048) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 127556503666756) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 647185) (lf 918844285615964232) (lf 647185) (lf 647185)) (node (lf 105565935550622) (lf 8265042170506912530496) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832803997) (lf 747674506507845644) (lf 14832803997) (lf 14832803997)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 13422362664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 47833655337027) (lf 7896161338824648720460) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076843046387410583718) (lf 1044957169273520148) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211615)) (node (node (lf 1017911383730471075) (lf 8486421102795223040044) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13758931085) (lf 9150612004428334268512) (lf 13758931085) (lf 13758931085)) (node (lf 131407411994799) (lf 101166210138148) (lf 131407411994799) (lf 131407411994799)) (lf 136348502523944))) (node (node (node (lf 1409392645) (lf 10469457960) (lf 1409392645) (lf 1409392645)) (node (lf 132503030833297) (lf 963875879145439290) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332425) (lf 7305658325498614562824) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018097) (lf 1044942878440718398) (lf 17249018097) (lf 17249018097))) (node (node (lf 783713206245867654) (lf 1035944472997576788) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1597507) (lf 8486457142587358347328) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098144) (lf 855785093665898508) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3391789)) (node (node (lf 118759605059720) (lf 1117015860944044072) (lf 118759605059720) (lf 118759605059720)) (node (lf 1035945575462789254) (lf 9150593979034708475980) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1117020816129425608) (lf 882806692101259286) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391851)) (node (node (lf 26940786647049) (lf 8486511174787770613804) (lf 26940786647049) (lf 26940786647049)) (node (lf 16174882961) (lf 9150639029324633423974) (lf 16174882961) (lf 16174882961)) (node (lf 16175177961) (lf 1044931881713664038) (lf 16175177961) (lf 16175177961)) (lf 125353386082362))) (node (node (node (lf 581639) (lf 1026915283510263852) (lf 581639) (lf 581639)) (node (lf 12349489300) (lf 1026932871938015290) (lf 12349489300) (lf 12349489300)) (node (lf 136904298930389) (lf 855785093397463048) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 1044957172628963398) (lf 3547567) (lf 3547567))) (node (node (lf 3422740499) (lf 1080989265364385892) (lf 3422740499) (lf 3422740499)) (node (lf 8338874188302428700867) (lf 8634103152771341254720) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772475619) (lf 7305586274501646270484) (lf 15772475619) (lf 15772475619)) (lf 3440961)) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 128107668906183) (lf 8412679184486756958292) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071985919098699946) (lf 855768595756777498) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506553)) (node (node (lf 24741897609229) (lf 864791188308705334) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 6124949611188743929864) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 1044943976341749798) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12886007872))) (node (node (node (lf 1269899) (lf 117658213859386) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 1080981565829988410) (lf 16711622839) (lf 16711622839)) (node (lf 122060556353690) (lf 1044943974328483848) (lf 122060556353690) (lf 122060556353690)) (lf 3244303)) (node (node (lf 117108525670547) (lf 105557411708968) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907840344261) (lf 8265096218100487585864) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757943210180) (lf 882806691967041556) (lf 129757943210180) (lf 129757943210180)) (lf 3195211)) (node (node (lf 53330676293649) (lf 8265006130714777223212) (lf 53330676293649) (lf 53330676293649)) (node (lf 15772262603) (lf 126458065109076) (lf 15772262603) (lf 15772262603)) (node (lf 16175177957) (lf 127554489204768) (lf 16175177957) (lf 16175177957)) (lf 116558702633044)) (node (node (lf 3288719403) (lf 8265042165009354391606) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 7453151213295266594824) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 8191237171017337569328) (lf 7986667575) (lf 7986667575)) (lf 1035944471588290644)))) (node (node (node (node (lf 1597573) (lf 1117019160485757030) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 8486511180285328752694) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1071931485487104008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058409375531192) (lf 999907981276201030) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 647199) (lf 1117002669220626504) (lf 647199) (lf 647199)) (node (lf 1581121) (lf 7822338327135587500096) (lf 1581121) (lf 1581121)) (node (lf 53332690001951) (lf 792710503452672012) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 12416376981) (lf 1117004865827602472) (lf 12416376981) (lf 12416376981)) (node (lf 56630687899719) (lf 8634031101774372962380) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 891795194289324054) (lf 136904835916005) (lf 136904835916005)) (lf 3408225)) (node (node (lf 30239724216359) (lf 112161729380396) (lf 30239724216359) (lf 30239724216359)) (node (lf 5302214727) (lf 9150639026026098540640) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877742) (lf 972874282441244708) (lf 131407344877742) (lf 131407344877742)) (lf 864785690750451723))) (node (node (node (lf 4630814725) (lf 117658213859368) (lf 4630814725) (lf 4630814725)) (node (lf 1080961229026328720) (lf 1080969471201902650) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691792317210438565960) (lf 1044926382142177288) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248952513) (lf 8191246189211708604484) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214731785) (lf 14228357204) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 116561118134336) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 7453340366678639755276) (lf 17248821471) (lf 17248821471)) (lf 3211569)) (node (node (lf 10671595675) (lf 15435874344) (lf 10671595675) (lf 10671595675)) (node (lf 40136939708425) (lf 9150611993433217990732) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030211084363) (lf 127555698081814) (lf 61030211084363) (lf 61030211084363)) (lf 3441009)) (node (node (lf 90068884478223274941366282) (lf 8634103141776224976940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955087179920) (lf 131957099724906) (lf 131955087179920) (lf 131955087179920)) (node (lf 141303419314353) (lf 909828290939273254) (lf 141303419314353) (lf 141303419314353)) (lf 1105978))) (node (node (node (lf 1630343) (lf 100066027585590) (lf 1630343) (lf 1630343)) (node (lf 30239992635415) (lf 1117004865827602490) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930377) (lf 127555697967112) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 1071984269159415896) (lf 3227913) (lf 3227913))) (node (node (lf 10403094675) (lf 16107405424) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 9150620994035402981440) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442787) (lf 127553281196052) (lf 15772442787) (lf 15772442787)) (lf 3195205)) (node (node (lf 6375612447) (lf 954857684640153644) (lf 6375612447) (lf 6375612447)) (node (lf 13490495625) (lf 117661971955796) (lf 13490495625) (lf 13490495625)) (node (lf 7315742797) (lf 7305676349792728727578) (lf 7315742797) (lf 7315742797)) (lf 3375485)) (node (node (lf 90673421238059478307651596) (lf 1026920777309962294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132995625029) (lf 7305541231908302716936) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859795) (lf 7305793452179133595690) (lf 1859795) (lf 1859795)) (lf 954873077803057159))) (node (node (node (lf 9887652990688889487364) (lf 131951865233466) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16711688377) (lf 1080987063388209210) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1044953869933281288) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 14295474325) (lf 136347495383080) (lf 14295474325) (lf 14295474325)) (node (lf 125907571875973) (lf 8265105225299742343240) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 1044939577087213588) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375437)) (node (node (lf 10625756967207516225552) (lf 8855301941074556616748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 107764488110112) (lf 15906676909) (lf 15906676909)) (lf 1278087)) (node (node (lf 3154468903) (lf 7896125297933001785398) (lf 3154468903) (lf 3154468903)) (node (lf 990909030104334484) (lf 8781316786604770230280) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 1044943977012838448) (lf 16577781975) (lf 16577781975)) (lf 1008923973335646294))))) (node (node (node (node (node (lf 155655) (lf 1117010364392734806) (lf 155655) (lf 155655)) (node (lf 7449600047) (lf 112162400469046) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 8191029983444245594120) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 909831590682116158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 112710479093893) (lf 963875883843240000) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362575931) (lf 15435874362) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 1044916486805815308) (lf 1810645) (lf 1810645)) (lf 3211543)) (node (node (lf 117108525670533) (lf 1026926274868150312) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172896167502018) (lf 123158724870216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407277777063) (lf 8191246162823429537812) (lf 131407277777063) (lf 131407277777063)) (lf 3391829)) (node (node (lf 3422871587) (lf 8633977040986658373676) (lf 3422871587) (lf 3422871587)) (node (lf 13758980293) (lf 8634085150467459645526) (lf 13758980293) (lf 13758980293)) (node (lf 62129856929839) (lf 891820483057057824) (lf 62129856929839) (lf 62129856929839)) (lf 105562176487464))) (node (node (node (lf 1597587) (lf 16107233392) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 125356540198966) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 909801896485879816) (lf 1777753) (lf 1777753)) (node (lf 892989) (lf 127557845844056) (lf 892989) (lf 892989))) (node (node (lf 1302673) (lf 1026932875696308300) (lf 1302673) (lf 1302673)) (node (lf 1441187618913386528) (lf 8633995066380284166208) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101321375) (lf 7453232280287582666764) (lf 15101321375) (lf 15101321375)) (lf 3227943)) (node (node (lf 12416360585) (lf 1053958868151468072) (lf 12416360585) (lf 12416360585)) (node (lf 118210990497987) (lf 8412679180088710447180) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803301) (lf 7305658333195195957270) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)) (node (node (lf 88859811084653856798556166) (lf 8855392013067104190508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 126459138850916) (lf 7449862223) (lf 7449862223)) (node (lf 202317723697200) (lf 127556502716452) (lf 202317723697200) (lf 202317723697200)) (lf 1116987274916986924))) (node (node (node (lf 13221601413) (lf 94568469446700) (lf 13221601413) (lf 13221601413)) (node (lf 1499315) (lf 1008916274136809530) (lf 1499315) (lf 1499315)) (node (lf 123709622509769) (lf 7010555456314998652936) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 1044953873959813188) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 1117010365802020950) (lf 1187981) (lf 1187981)) (node (lf 14161584323) (lf 117660629778496) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 7453376395475658784780) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 121506572230805) (lf 16643981352) (lf 121506572230805) (lf 121506572230805)) (node (lf 1477229061188648968) (lf 8855491109851092566092) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407546245347) (lf 7453376400973216923670) (lf 131407546245347) (lf 131407546245347)) (lf 3473779)) (node (node (lf 1053937981860438154) (lf 9150620983040286703660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12470386349580669698066) (lf 101166210834470) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 974947) (lf 7305793449980110340134) (lf 974947) (lf 974947)) (lf 918839882200645643))) (node (node (node (lf 900799099506311300) (lf 1008906382558887990) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512780695877238806) (lf 1035944469373550650) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967087307) (lf 7453367386077380771848) (lf 14967087307) (lf 14967087307)) (lf 3195149)) (node (node (lf 1220629) (lf 1008900880973791272) (lf 1220629) (lf 1220629)) (node (lf 112713432342723) (lf 136352327729216) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 8191102047635353419796) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 6375596055) (lf 1080958476085575724) (lf 6375596055) (lf 6375596055)) (node (lf 15638012041) (lf 9150593983432754987092) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 1044942876024799258) (lf 7315693645) (lf 7315693645)) (lf 3506557)) (node (node (lf 130304007577741) (lf 7896071254737473241142) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726246480931749908) (lf 8781280757807751200776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 972878686393663536) (lf 958565) (lf 958565)) (lf 13422878792)))) (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 8855392018564662329398) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 101164196823048) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956299961) (lf 1071961177267748926) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7526974222789667537028) (lf 1053947876390813760) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738356211759) (lf 7527172407557188288576) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305037) (lf 6272586616372495335436) (lf 15101305037) (lf 15101305037)) (lf 3326231)) (node (node (lf 10256632915856606773254) (lf 918844280247222312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172895966150788) (lf 128656283091016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 1044946174157078548) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227993)) (node (node (lf 15235080355) (lf 7896125292435443646508) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 9150611998930776129622) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143398363182) (lf 972886377069330464) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 123154362794024))) (node (node (node (lf 1409359877) (lf 16644137080) (lf 1409359877) (lf 1409359877)) (node (lf 132503030849709) (lf 900825483422728250) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348809) (lf 6494001586253917896712) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105565) (lf 130857454469230) (lf 2105565) (lf 2105565))) (node (node (lf 1302663) (lf 963886878959517780) (lf 1302663) (lf 1302663)) (node (lf 106115624272048) (lf 7896161332227578953792) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 7231916387398939181068) (lf 53332690018337) (lf 53332690018337)) (lf 3260715)) (node (node (lf 118757323341960) (lf 1008923970718318632) (lf 118757323341960) (lf 118757323341960)) (node (lf 963880284776317062) (lf 8486511192379956658252) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 7305703369191469744150) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3539301)) (node (node (lf 26940786663461) (lf 8412679162496524402732) (lf 26940786663461) (lf 26940786663461)) (node (lf 16175079629) (lf 9150666049822886068324) (lf 16175079629) (lf 16175079629)) (node (lf 17248952559) (lf 828759099599880230) (lf 17248952559) (lf 17248952559)) (lf 12214919222))) (node (node (node (lf 73735) (lf 954857689472204844) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 954875276826345530) (lf 12282388627) (lf 12282388627)) (node (lf 14564384969) (lf 7969786148149640167432) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 1044946177512521798) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 1080987066341130336) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 8855446067257749012544) (lf 15235342531) (lf 15235342531)) (node (lf 15772459235) (lf 8191327223218675843084) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 120956816408716) (lf 7822239236948668891180) (lf 120956816408716) (lf 120956816408716)) (node (lf 14564270279) (lf 131955086458956) (lf 14564270279) (lf 14564270279)) (node (lf 1071986469458690218) (lf 8191327228716233981974) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424633)) (node (node (lf 26941055131685) (lf 9150666019036560490540) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 8781532975879558823974) (lf 811091) (lf 811091)) (lf 963875882433953856))) (node (node (node (lf 352267) (lf 109961632350266) (lf 352267) (lf 352267)) (node (lf 9076626847213796245654) (lf 14227767354) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966939803) (lf 7453376393276635529224) (lf 14966939803) (lf 14966939803)) (lf 3326221)) (node (node (lf 1220755) (lf 954863182198259752) (lf 1220755) (lf 1220755)) (node (lf 125907840311491) (lf 9150503904843137646664) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757943210210) (lf 7231916391796985692180) (lf 129757943210210) (lf 129757943210210)) (lf 3457353)) (node (node (lf 12819095703) (lf 7527136367765052981292) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 101166210138144) (lf 15906726117) (lf 15906726117)) (lf 9060024331)) (node (node (lf 129753983303820) (lf 105565330604086) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510599237829) (lf 6493920521460625080328) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 7305793455477668479024) (lf 8121147479) (lf 8121147479)) (lf 1080976069815566412)))) (node (node (node (node (lf 1138821) (lf 1117018060974129252) (lf 1138821) (lf 1138821)) (node (lf 12819226791) (lf 8412679167994082541622) (lf 12819226791) (lf 12819226791)) (node (lf 119311441649815) (lf 972852292208558088) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315186360) (lf 1071964475802632260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 647179) (lf 954873082634993736) (lf 647179) (lf 647179)) (node (lf 105565935485086) (lf 8855337980866691924032) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832738461) (lf 792710503452639244) (lf 14832738461) (lf 14832738461)) (lf 3277083)) (node (node (lf 14429905047) (lf 954875276826345512) (lf 14429905047) (lf 14429905047)) (node (lf 56629748359235) (lf 8265096220299510841420) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266164902) (lf 1071984264596013076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151)) (node (node (lf 55528357437477) (lf 8633995055385167888428) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832738445) (lf 125359358771296) (lf 14832738445) (lf 14832738445)) (node (lf 131957436268774) (lf 972868784883023908) (lf 131957436268774) (lf 131957436268774)) (lf 1105960))) (node (node (node (lf 2483134469) (lf 105563585773608) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607889) (lf 1008911876090232890) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 7453232278088559411208) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 7969885257028256448574) (lf 17249018081) (lf 17249018081))) (node (node (lf 1140957193) (lf 1053958871507091540) (lf 1140957193) (lf 1140957193)) (node (lf 4765294659) (lf 8634031095177303195712) (lf 4765294659) (lf 4765294659)) (node (lf 15101321437) (lf 891813890684928012) (lf 15101321437) (lf 15101321437)) (lf 3457325)) (node (node (lf 118759605043336) (lf 15033172008) (lf 118759605043336) (lf 118759605043336)) (node (lf 1035945575395639430) (lf 123158993305676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465800) (lf 891813891356016662) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457387)) (node (node (lf 1400875) (lf 8634085127377715462188) (lf 1400875) (lf 1400875)) (node (lf 16175079569) (lf 128658296356966) (lf 16175079569) (lf 16175079569)) (node (lf 132507057856689) (lf 855785095410728998) (lf 132507057856689) (lf 132507057856689)) (lf 126452897726522))) (node (node (node (lf 1122439) (lf 1053936881274535980) (lf 1122439) (lf 1122439)) (node (lf 1458324) (lf 1035940071326974010) (lf 1458324) (lf 1458324)) (node (lf 15101272277) (lf 882806691161735176) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 1071984267951456326) (lf 3383707) (lf 3383707))) (node (node (lf 5570224147) (lf 15302099044) (lf 5570224147) (lf 5570224147)) (node (lf 1613893) (lf 9150611986836148224064) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1044917586854330388) (lf 15504007363) (lf 15504007363)) (lf 3473729)) (node (node (lf 2214846491) (lf 864785690750566444) (lf 2214846491) (lf 2214846491)) (node (lf 128106595147913) (lf 8486466160781729382484) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 828753601236353050) (lf 1941613) (lf 1941613)) (lf 3539321)) (node (node (lf 26941055082509) (lf 918834384642457654) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651)) (lf 12885426187))) (node (node (node (lf 1400971) (lf 123155772080186) (lf 1400971) (lf 1400971)) (node (lf 12953526455) (lf 14362001466) (lf 12953526455) (lf 12953526455)) (node (lf 122060556288154) (lf 7969903241739952013320) (lf 122060556288154) (lf 122060556288154)) (lf 3260687)) (node (node (lf 14295408787) (lf 112155286781992) (lf 14295408787) (lf 14295408787)) (node (lf 112713432342661) (lf 8412670170690432434248) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 891813891221798932) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 1297071879269629968) (lf 8412580083304722071596) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15772246211) (lf 8855491114249139077204) (lf 15772246211) (lf 15772246211)) (node (lf 16175177933) (lf 882802288551657504) (lf 16175177933) (lf 16175177933)) (lf 117658214260822)) (node (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 7969660047360073564168) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130791) (lf 1044942877501194288) (lf 16712130791) (lf 16712130791)) (lf 1117009264881107028)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (node (lf 35737416622121) (lf 8855446061760190873654) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061571222) (lf 765686706262540296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007723) (lf 127556637884486) (lf 1007723) (lf 1007723))) (node (node (lf 647215) (lf 13423050824) (lf 647215) (lf 647215)) (node (lf 35738356162593) (lf 7896125303430559924288) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393488019486) (lf 909804095509135372) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3277089)) (node (node (lf 14563860629) (lf 13690830888) (lf 14563860629) (lf 14563860629)) (node (lf 98530627489893313900199942) (lf 8855392030659290234956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608659657) (lf 972859988789952534) (lf 128108608659657) (lf 128108608659657)) (lf 3440993)) (node (node (lf 56628540153895) (lf 7896161321232462676012) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 128657893703776) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 127555160375332) (lf 1974385) (lf 1974385)) (lf 900814488306286603))) (node (node (node (lf 9463472261) (lf 123155772080168) (lf 9463472261) (lf 9463472261)) (node (lf 1080969475564880016) (lf 1116998268757737530) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691900407449987498056) (lf 8781397851398063046664) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17248821441) (lf 1044943978355015748) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 1008923974744932438) (lf 3288473609) (lf 3288473609)) (node (lf 5570617411) (lf 8265105220901695832128) (lf 5570617411) (lf 5570617411)) (node (lf 15101305049) (lf 8191210129628363997196) (lf 15101305049) (lf 15101305049)) (lf 3260721)) (node (node (lf 10537361555) (lf 1080992560946429992) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964745) (lf 125358016593996) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930565173291) (lf 7305793441184017317910) (lf 59930565173291) (lf 59930565173291)) (lf 3457393)) (node (node (lf 129204361732267) (lf 8855464070661142249516) (lf 129204361732267) (lf 129204361732267)) (node (lf 131956429389968) (lf 136355146301546) (lf 131956429389968) (lf 131956429389968)) (node (lf 16175145137) (lf 972878685722574886) (lf 16175145137) (lf 16175145137)) (lf 475147))) (node (node (node (lf 1122313) (lf 864791194482769974) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 13690830906) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1071957875511640072) (lf 15101272265) (lf 15101272265)) (lf 3260681)) (node (node (lf 10403111059) (lf 16644276344) (lf 10403111059) (lf 10403111059)) (node (lf 55531042054213) (lf 126456722931776) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 999880487445233684) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 2080595991) (lf 963864884029112364) (lf 2080595991) (lf 2080595991)) (node (lf 119310502109321) (lf 8412724220483030745172) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 7453250302382673575962) (lf 7315742765) (lf 7315742765)) (lf 3391869)) (node (node (lf 90673421238059478307602444) (lf 12214288438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51133264076869) (lf 7453115184498247565320) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 7969876238833885413418) (lf 1859763) (lf 1859763)) (lf 954873077803057163))) (node (node (node (lf 9887797105876965343236) (lf 1278010) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2039993) (lf 1117015860944044090) (lf 2039993) (lf 2039993)) (node (lf 6510321749) (lf 1044957168468213768) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 1220741) (lf 475176) (lf 1220741) (lf 1220741)) (node (lf 125908377247941) (lf 8412679177889687191624) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 7305793440084505690132) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391821)) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601153092) (lf 131955623329876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906480301) (lf 108863999754272) (lf 15906480301) (lf 15906480301)) (lf 1277963)) (node (node (lf 4228243499) (lf 8265060179407863906358) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573102740) (lf 828744803935240200) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16577781943) (lf 8191327243009885143088) (lf 16577781943) (lf 16577781943)) (lf 1026938369496236043))))))
set_option maxRecDepth 524288 in
private def p25932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178a3aec21b05311d6e0358ed08eb3014c73e475181723b4a3a4c05d1d151d060688ee88cef015c33b473b80ba3bd239cc1591ddd0a3e0ac828e8e6f01ac778472983fa3b32030c04f00c1018e02780628a8b187c2a244e78bce139a040c06b010106f603781bc827701b409d432380aa0c8a190c055064101f6035807c86df01c41b7431f80aa0c7a192c0550649069e02981a682230144088411380a2044a087c051021d0db6038836c80ff01ac03f43e98bd20fa21f3c5e907cd0f962f483e48c13179430442818c420a02142c62105090a0e31082828c1b179430643e38bd20f8a274c5e709d1138e2f384e289cb179c27247238ea21ca2387c7610eb91bfe3b086fe8d6b1d8435a46478e92191a379c7490e1d1a063a486808ce31d6433846438eb2190a36dc7590de51b6636d86d88d731b6c35c47218e461c82384c7230e111bc639186f08e671d0439b47318e821cc2380c7410e011bbe3a086ee8e571d04395464f8ed2193a367c7690e650f1e36783c68e371b3c38d47198e321cea38bc7390e2d1c4639c87108d3f1ce434f46458eb6191236ec75b0db91a863ad86a08c571d9c315475d8ebe18aa3a3c75d0c551d0e3b2862a8e071d8c31545d58e8e1752327c7430ba90f1e38183c68027193c009464b8c96004a323c6470025191632280128c87190c0094ee5817a013c7724ebf81a6014475f4f1b892a3a8a105c05b04153a5631a8e949cf3017473c4e77819639da048c073012106a602d81a886f301e41bc41ab80b606aa0d6c05b0359072e03b81ca838701dc0e141c580ee07120e3c077038d39c603b8e70839301dc0e4433180ba0cc208cc0590231023e039808e811b01cc046406780ae019a0a1c07502850cce02e8332866b017419a46d18bee1b4278cc2cb065d3c5e10d80b49e2b15ec3194ee59dca0182773c4db00551af601780bf1dce1af235bc7410d6d3c4e05f86bc9e2318fc733422983f2030414f82289e1f18fc734433780ba0cda786c3d108f11ac62b981ec8d2f1ac434b46fb8d9e1bea348c7590d213c2e03580bb03ae00dc03e4f0980ea05b477a4f07842a167233bc52300cd028633b80a09e0b032405a4ed19da20202341c7390d053c0e14f81769e03160c4a24eff8dc6196277ec37b07793bee37286f58eb61bd277cc23501691a1634287591d791b0605086c102213bde1078ef5819a02d2779c25f00093bc601680808cf719ec0504eef809e0442765c2ef09e53ad61118225121919c633880a09cfb39f40d3474582120ff2354c7610e8a1752346c04f036200c4030428f817a06cc0fb8004834b0a3c0bb4005809e1a3438c86a9034a003c0028eb48d1b013c330868d1d953bb62df823e9dd71a2434a46df8e921b7a376c6cf0dd93b4676880a08ce719cc0504ee9805e013c05e80631dcf19fc0744ee59db205da771c65d0cd10a9e1458221054d1b263b086c88d631ce4357466d8d621c6433646d58e0e1b52105c20b03513b863048edf8c561d343b0875e8ca7194c3844edd84f6094a76dc35107791d3e11382a28e0f1d443a746798cf20282363c7610e0d195e15186570d8d19fe33f875b0cb51aae3ac86aa8d4f1d243534ed98d3a19763a4865c8d7b014c0d98ed8822b014405086c102291ab63b486c684571ab435e822a9db300bc03046678eb6199a35dc6bb04553b360378053030a3b340de86a51daf1d6c3564ed580a63b32769c157014201fc768c6710eb21992767c0bb03ae08aa33ac67501411b9e3a486e69d9b06140d34ecb80c2000c08746bd8eb61af2764c07901691a263a486888d831a243a486748c9b19343604ec78eb21a12762c0610e7f028439f86589d871ce434b4ec186920c2a75fc15f021d1a8e3ac86a28d271d6c34946e38eb21b8a75ec69902f13aee0608eb982ee028439f86989d6f029c11c4eb5821e018434287590cb13ace3ad867e9d63193435447358ec21cd273ec6a90142193433c46498cd2192434080e88d77028435d873f8eb219c2328c6510e7d39ee02e8e7c852b010c73d4293852a02cc14946c588763a4a32ac6550d89063e0c6818f0bc5185629286148ca7194c3aa4eaf822e09ba756c5ed0c0d3a6674c86c69d57091c12a4e9782e612aa368c6351d2d195e32b86d09d530f2474f4ea7854a0994752c6d10d871da43614ea381fa0532750c3c9088a3a7e24a80fd07f13a7624486329d3717e4228863904fa186274cc7690e953a5e29086149d2b14b430a470b8ed21c2a749c6071d2312cc747c74f0ea21c7a746c5e908560f141f1468b8e721a2a745c3310a03140428485e29d1318ac39487510ec50cbe02e832e9d0f17dc30d47138eb21c4a742c05706ce019a741c57f0c653a0629c85330bee178a211c0570192019a1b0c05706c2019a20ec4230bb2107273fc4bd096e18ca73ec2c3066139ee02b80cb06ba019a73cc353065d39de1a983c09ceb18ac151875f0ec21b4a739c4970c6539c60c581c29cdf179430484e51cdb1d34393c7610e4d39ae0ed862b0d6e1d043b24e698afe399e24786329ccb18dc13c8b8988c218625accb5916ca10b45c44b59886210dc5ac460b8bca17c4305487d91220a1c43e4e6395720a2c4d343cf879a0f3c0154e618aca08942d34e5f8c4209141468287050127ce72f89f30876285272fc431086627d2303c5e50c0d) (q (ReplayFast.packedGroup 6 0x1f9405784ab0c2601747538e2d9c3a13e471647e58b32184c057846308b6114425580a5004600541e085210a4e1f943fa8813061a0b7c709459984fe166405784510956118c830905e8b3302c402e805b0bee185c28a85170c6a1662830c7e7103e0c74404505f80ba387282ec1af18a5416e2458632a0b3016c02b8c311b5e06d46ca4d9b836606c46cd50578afa41567cf825284df016c02c824704dd414e2668514a037017402b8c5903663792753c0a520351bae0fb86ea8eb307dc3ac416182be05847535051856e0cec18f504f918210c4465504d803a008c0128029079e0fea825c1fb017619d2824c18f03511be61b7858d0e321be2169c2d30bc5411e0af80d31d1541160618066a0871d3439384e2a073159c81c5041879a0c2a81fc2df207b1324271503b84e63aaa81cc2dd09c540de16f8f98a06b18c40a7814d008a0242819c375073540862669020a063133c0df854ea05f1d0c380838481ef092c07b825683db15fc04581eca05b0bac17e802a83bf15a414581970442077a815c4571f353cce03c80771e65385e70b8c5f067a3882814cc311b720cf46dd50279b5a36f42a18dc48e7b1c8c39e50258c72185a811c2d707f534b66968daf04be37823b2c48f0c7e1d92810c51f09d9405e80b84eea03f065c2744ee582ae3b9280ec5f70c2d406e2d583c0a033149c1e0444988923fa2805c29b0561005e03c80771e4e01cc01280170ae2402a80bc5df04a5405638483e2a027120c7ba50118aea18ca807c70f0e9a1832806c4cd09dd402e1cd83a90619402603980770afa07ba803c45307ed40160398075092a04240a84441891a11047c65003815601e403a8ff3200312ac23b4ee18bca3b827ffc4c909c93ff62bc81ec9ff71d0c39584e29ff3099432a86089fef177c12b4feb9fd61e027fac5f104ca181c32ac6550ead3fce03c80751e193fc601680631dc61cda7f7c631029d3fb603980750922053a7f5c07300ea03ec0a546538ca60f927f4c5f90c3118ae31583e2924b1c9c38785cb09c92446492891705ba24420c8c1910326178a7f3c0a7077d190e02981810c853f961d082bd09f20c927f1c0d30d813f86038839f0ce13f7e05d80c117a53f7606281e101213f6e2df83bc9fab39b430447ed80b23f523f1c4c909cd1f663f187d905be1fb23f1c2e105b61f8a76fc5e50c160a2c76f4fd98516089473a4fd78ca21d4a7eac05d083933ae0fb81fb19d53f4e2a1836e9fa33b0c335807e9f9f3b8c03e4ed180763b427e6c077042602d210bc21703513f2e24581509f930f8421e467f86820f84031867f01d53f1e322865a8d8301443604fc589ae17fc2f14fc383ea060c0e781bc81bf05a406f81189f83104419a471d82d6084c148424188fe1c74259423b848202a411d4fbf892e022c0a94fbd8986117c1de4fbb841a0a6a7dccef505653ede26384e49f6b0f1421483e49f6711847d8c49109853ebe1e884749f5b03740a14fab8ada18ca7d4c0c7077d3e9e1658330862318d43194307860e00741884fa58e8619442d34fa3818e02427d0c047071e0b141844f9f8bbe13ca315c7090c553e7631b86329f37121c1e583f89ee7156c7b94f998d8e1c9c27185cf07c50e0e24182e107053e5e1e583fc9f2b14a42764f9384f6096217cc2f91f230f241fd4f8f85f20ffa399c7430e6615127c6c3c907f13e2e17f84f29f1318ec3194f87899e15327c2c63f05613e0e244837508e53e06269802a8e3f1c243aa8606852f084c14b471d8e3a1c7c363870707ca17243034f7f8ac60e027bec10707f93dee26984d100553de621b83e501ce054a77cc22f1df10a9636a82a49eef042412b4f759dbe181a7b9c07100de3dc626485449d6318fc31946eb80a61bac3738eb1001719d400581a69edf01c41d086709edb122423c45d589fa1cc42ea4f2982ee3ca403e4f6b808e023a7b4c4d50a993d9e2488152864300cc19e83211dfe018a6f7cdf31bf20d046f74df3867a0cfc6f94f65807e023a7b1c16901be050a79fc57f0735166626a85988557083411c823d05563cfa7b0c07d1e5205e27afc0e502850d86064804306c105960b2825f021d3d761e88485094a11ca7adc2c308320cba793c56f1e4d3b9e26086328a1b1374773450b8a1614342f14f5980e605427abc2cf059a178a3b4c1e70ed13d5615686329ea70aa41068eec9ea3091c1294f4f847a18f41584eed819a3bb27a6c0631e973b8c03f4f498b7a18ca7a3c5710aa53a9675282a29e8b083c11c4f43841e16b411e4f418b8216e43194f3f8aee18ca79ec05902de02d279dc23f0af207ba79cc5c10c653bd61068ef49e6f15dc7394f3582e63c5a799c4d50aa53cc615b831e9deb05cc77a4f2f81b60462796c16f00b23c5a795c17900fe3ca6333869a9dcb00b47724f27899e154a792c6810cd13c8e2b685529e430d741dd4ed39da603a23afc65d0d021a243af80628cdb030401a866c9d0b032c742466d83a219b278fc02d00c13c762dd85b50c653bc632c8f129ddf031c0a48397011d3bae01d80e89dd300a41854ed39d8e19f275ec6711d793b461f080ea9d9b086c2cd4e8b82223bac09d4e7d85860cda3b4c399012108ae0fa822b03791d9e2b0870e8ecb15c43194763818e0e54048476185860c32336c07d0cda06f23afc0eb08560442164c2c9058e) (ReplayFast.packedGroup 6 0xafc6898d0319d2345425c83c107761f941bd83870722343c838880b09f2145c68b42bf86720afc67c434783661e3a15fc33903120cf419f82bf00b634446738d0119b602f41a3837b070e34341ce82bd06da1bdc32e868d19bd0d1e011801508ae0c22160c39d03390afe02b805904c312e4097418980ae2fec1a3826106720622130c05900ae112c09741898802015c3788bea830f06240c3864e822b13e410286750dce0c9400882c1057e0454130825d0c0e193c3a5434780ae2fe402c812f0972015c8308bf884830ce4052805d00b6016402b804d095a14f42cc834704822fcc5f48bf707820eec1bd8beb02b21dcc232849307960ff41c3839517ea2f3c038839d057a0fc41b680b90b7e3a9c37d8bef19d619ea3b9c057095a0ce42008bfb0de3016402b8be902b202941e0805b17da01745f9804d0b7e3a9c5f78bfd19d603041d284f90b1a0c9400680110d81163637486e70d1619d4004811087e3015c5fd4241868e12b429e805d00ae090462c812b18e10d1e25685990a7a017402d8057084e10ec21a842f1a761fdc403881d180e18047cd87ad048230d40cf8794848316643fa853d0672029402b83f10782317478e824108fa3a42120c5990a7a33d41f88057014a0ce41e08c5d0b7e3114060805b18623a9c62f84f9074a41ac02c8bff02b2316c057804d0482183439687730de20d1c15b86750dce41d419243f182560fc429e8057185109062cc853d19ea0fc419c80a500b6016402b804d18622ffc1e081590b3e183462e87731d4e16fc8358c5f188a0e9427c80c10cf2090438c851b0b1a205c72ec4c90ab613921f8c53d0b320fc43fa8cf580ae303c0958c1687e314f419c8599014a016c02b83c10fca33d472e85af0b6630f462981af0f2a10ec63e83f120fd397619c87e5014a0eec1e0805720f6170462e8599025618cc24b8e5d0ef541ee02d859900ae1dbc0958e5d0f2a417682e8c3c9cbb015c21d8c7c99eb0ce4052853d07823a9c2df8cf502561dbe02d805900ae30c45ff8c5f188a06040ac83a509f206bc060876f0eb139662498f1c99eb029419c853d078216fc2cc8cf51cb210ec21a87f69cb3016c02b8c39189e06bc83f4cf5867202941dd8493078216ec3f286328ea314e429b84cd09e5150605880a50b6e14e42be823c8a7b33d429e812b0a811be603687508a83150419c86f9067e396430687550e4212cc23e8e5b9e3a02941e04e59867202941e086f9067e15042cc805b0f2a39640d881b50b7e36ca72ccd97036616fc6ce46f98a7a166437c87f5887610d408187f68df3150419c8599014a017402d8dd1078216fc8418df88a8314f467a85990a8204ac3fa86f91a7710ec21a842f100e1fdc2fe8c068feb0ce4052833d067e391c72d83bb06f60e1c8388e588df302bc02e8e51095617f469d45418a7a33d42a083390b3202bc052805d003e0eec37c843b086a0d043fb8e3f07da03f41c381431ed91be602e812b1ca5150629e8cf5067a0cfc2a0812b1c8d150619f8599067233d429e812b014a0eec1c887e50782016c6ec824109f2145c72e4241903a09043fa80fd0ef114f619c8599014a016c83d908d067a0cfc6748d151a060f041dd87e5070e0e442cf837b1a1e0e7415e90710a2e345c10284f90df2207429e8541048218343fa874d05fe1c9c27188129d8b01340ac8ec4a0e30af41ce80af09ee12ac20090710649423683d908b80ba342228bc5af0c65144e28b85d70a2542262498f8ca10f0e34642508383661e5430687550e4212cc23e8f1ca0f70ce467cc0a5078216ec82f4cf787123c7267ac339014a017483d8cf707820eec19e8cf519f20e4478e507b80b2015c09a907b0672166402e846507e6420c842ce15067a387a841c0a506720f0402d85bf210641f419e9084a107015c02e83391d4e385c05283bb015e42042558e12a1030dec02e805b00b2013419e80331b7634dc6bf8205017a056403086590cb63dbc3338e19071a01fc65b507b884e0ce4222907b067a0ce405283c10776420484185bf20b142166dc81b31bc541666cd9058a107016c6e18e1503660e447a08deaa103166483fc79504821e2a375c6eb001a0c9283ec05d00b636ec80d85bf1c3d41ee05283bb0782017424490799e3a387a0cec06b005a01fc33486650cba1a243388061033a043a83bc3750a9941d620084aaa0e7008c00a85770aea0c2a838cefb06d91d1624a8744a0df0af41b64fe382be3f8a792c07f1e4a03aa836c5770ada0de2835c20503ee317c2d68c44a0d33f1c031506789563062832c03300c60b9436e865aa03f15a480f506384660aca830c0af09551eae40285210f5540662be86329c4b0f141f142758bf609d41374321856e0c826ffc7cf044e20126f4c1af0362313a69dc0af00ba016483084aa8a5702942954c0780ba01641e484208a5714ac80c48019cb63bb46ff47e180ba016402b8c7b180e101c639459984fe166402b906318b61664831805900ba107402d8e251c3a34ec6e0833f080e1f846f485f70bf61eae40087ab033e1e326f4ce2500ba387402c8d3b080e107405886190c363a5431c88050f9e3bb43c682271bd1418e057805d00b212ac2fc906187a2108282fc0a507761f9474e43f187e218ca3f2c0a5078215dc1dd459988c611442cc8613015e016c2558dc10b32))) (q (q (ReplayFast.packedGroup 6 0x16fc82c878b0f2a1e3c306847f057d0fbe3c98ee6868f00141f982ad80b2015c096424186720014011801507de0e441844005800a121412042798bde181a120c005067218bc82f40058482062419c80a500b201341568005067a0cfc13c83471a6235046a880bf03663c7469183bd1a3e00c41bd839502ba205c64643478312001420484990f5509e624c87ed00b601646948409101100160c484990fda017402d8059000a374413c8d26800b062412082ad0672029402e8059009a00146a48d2f068202fc0d981f71a7e353478e83bd1a4234741c3803102ba351c0308fe10cb100160c4824109321fb402e80051bf209e62028808800b07dc15681b3017e06240b382410f4209e424c87ed000a3bcc12d851700ba38dc26180b1015e18fc14c42798672396c13c4003817e06cc0fb86710d821964001806084f312643f6827900b601641a38e011bb21e346a8434789321fb413c8339014a0eec1e0859f00ba016c02c804d1bf235246e884b7017e059c0d981f7070e0e547268cc900e20e7c35d81d71b5109e602e833f068e1ff413c84af1b210d1e19f805d00b60164202842f1a5e0d1c693427980ba016c3fe8279095e35ca3d0c2ad00ba09040c484990fda016c02c87a11c3634e46df8de70f1b10240d9878c8f4301740c484990fda016c02c833f1a6e36ec80d8517880a1e32156c05900ae04d40c484990fda016c02b87a10fc2145c20182ad0ffa09e42578c0a8a2f017402c80570a2d1f8619c80571cb631f23d0c1890932017402c80570f4231c460284090f571fb440447a18312090424c87a10c76130a3d0c4990fda0ce405880a500ba016402b8021077a1fa46258c03080a1eac319857f0ae20e643d081c50fc22f723f4c4990fda100c40447ab8c7e1d766ff878c84f30ce405283c10ffa167c21d880704f21eaa3acc05900ae04ba28bcc031826101425787fc855b015c20187fd095e306a120c05900ae04d40c48241055a12f605880a51e8208fa25bce3f0682394a1f8c33d067e391a120c499067218cc26187e483130ce40c483f10a2e1d64120833d067e12dc3ae8339067a0cfc25b84bd180202c40528e470b7e202c1de44b797c212dc722475d8eb209041f88517097a0cfc19e83390162029402d8059009a008431987931a82391c6e48df31e3a1fd405f81f71b120ef4721815906f615fc2b88399073a071466187f31bbd090628b805d0eba0904729428f83fa3b52120c7590a2e01743ae8d8f017a016c6e88241051e1a346d4428f80b201746a48d8f02b202f402d8dd1016202bc32f869f02fa0a747768df9051e0a7c12d82991c6d1d763ac834107e2062428b87e9096e12f419c805d0eba38fc600c6330f2702941c9907307791d763ac83f10312145c3f484b71e3a1d641a083f10312145c3f484b7097a090419c80b1014a01741de87931b0e1d746f7880b9d0608f23aec05d00b234fc0ac80bd00b6371c05283bd051e06cc12d825f1c621d7414e817d0c661a741cc865d1e3e33023aec05d00b6371c0fb80a5077a0dec05880af009a00843ae8e410c661fd42bf8571073238ec0e28cc1074237743f9c02d0fe51e4e0528339077a0fc40c485170eb21fa425b84bd072618ca3c3c793044a1e1a400c1d70e6e3b8c03047e9897a0ce4052805d1ca20d0471e8e5510161fa225ec0b100ba18fc6008801097a37ec7768e54900318fc058833f097a2002600c63b0672029402d8059009a02fc600833d067e301c0d984bd1c8a353c1de8dab1b260dec1ca803102b2205c6674c07897a375a600c05d00b62fdc25e8dd297ef06cc3cb4be1804600541fa87cf891e0c223acc3f10312145c3e7875917c2029419c83bd17ee0ce405283bd20e639fa5fbcbf700ba015c5fccc75067631b25fbc4b71e392f860528339077a12dc02b8f1d18f9207600a8fa30fef15e4319475987e2062428b87cf0fee1d6240bc1f70302075c3ad8081063619a435381a68eb30ebc1bd84bd096e0ce405880a500ba016402b804d00421d646388c05182e30a46348159007a31f431987f50afe15c41cc8c77047a07145f0839d189e205c05c87e10eb51d661d784bd096e1d6473f805700ba309402d8c3501620294010857f0ae20e6411e81c517ba312c3f081af0f051d6619c80b1014a016c02c8057067630cc6008c11184631b40c081590c661fd42bd857f0732319c299823d17b601c41ce84f7189202e40d78758902f016c02b81f703ea30b23fbc18907260fc428b8e7f0f9d1f860e881d7183d1f3e19c80b1014a017402b8c7b18e61fb43f0833b18fe31ac40587f70c5a18fc31d8eed0f9e0ef44028c51072a08940f887a09017008c00a839107ea0c223fbc05700ba31cc63d833b18d631fc19c80a50fd33c7431983930779145e1f8818900ae145c25c87e88fe707443ad47e98256316a3ecc0b1014a08fa3b9c7d90fd20b743f9451787e206243b985168feb02942da838b07791dce19e805d09721dca28bc3f10972145a3b9c12b1c39145e19c84bf0982115c28b46f79c663d4c6fa4517814a145c7248e130c263c74319853d877a15ec29c4517804600541868f1506110fc6120880e857f1d3436383e88313015c02e81891a0e016413082410312422c02b805d17e6016c6728339014a0f042df834719e106261208339014a016c0c4833d067e) (ReplayFast.packedGroup 6 0x115c22584610eea1ddc3bd85e9078a17bc30387530e961bbc3858343081a0b6c16c80cf07d619146528bc3030d19be2568005071702f40bc400580ba015c001833900b2300c0678005071631c4609815902221a2434e866f097e1dbc05c86ea8edf12b402b805d00b2300c378c15902f11bae3ad8bdc8cdf015c02e80591806000c0028c1302b2033c0888687067202941dd837b1d66199c02b805d00b2300c60980cf0b1a2f741ca8eeb18c9163601a83eb817201fa1c5c05700b2109c073812e84bf1a0434a42418046005424687ce800b0904001805700ba01640028c1301ce0fac12f812e868b00d413bc0b91e49097e001805700ba316419c80b1084e184c1a286ef0ea61834412825f04ee1e5477687d3044e312a12fc05700ba12e46398613098202941de848f00b2300c0ac805b186a1eb412f8c611ea6312c060875b0c662f7401a838a87d7000c00280e70b1a1d62002c40100ae017402c8c0318b20ce4052800518e20eec1e082410c263964232424180ae017463a41898bba0ff2002c405085e10cc2cc880c8007017402b8189000a000c1f582410cde04ac5f9466f867219bc02b86ea8cdf016402b812b17d22fac20486f084830fac05283390782000c120818900ba016c02c8057009a00545f88c5918622ffc62b83a318ba059c20482b71d4e16fc70b8c4509f20c94376866f17b23bbc78e453d8b5218ca1f5c003000a0fac29e80571836184c26084bf0672145a337c06b03ee02ec33d453d87d6000c02b8c0e87d714f40018241000a062419c805d00ae05741f58c5918ae0e8c62e82b7097e1dbc337875b17b119be33780a500ae013403580b9007219ec83583bd06f601fa3b7c05700ba316402c8bff08120e8c05886ed064a13dc27c85a518bd1d6e260876f0c650e2e05880a500ba015c0268021077a0dec2bf8571071607146378c43073e07f43ad81d1047a312a3b7c62d014a0e6440e83bc87d7001400184bf0ede0ce402b83eb17f611841f745c180ae01342e0867b1fbe02e45eb45c183ee1702297c3a30162015c376832509ee13e4297859b19011dc619c80a5077a15d419c87728edf3b9c00246eb82562fea2e0c1fd188116962d5859a8a5f02943188f1d077a15ec29741158672016402b8115181114f600180050672016c02b8c31187a045625f84c10c26145a001c00500ba016c00181151b7604ac672451787de18ca08ac0050a2e0454154c4c1097e18ca08ac003000a0454154805d02563362154c00300ba35fa08ac0a506720f041dd81150066000c120800503120174154908520fa3a9c8408e208553057405e80a507820eec02e804d025634241548ea70b7e342c67883a70366018432c8fe10ce2341403590868a2f000c00283390a2e0fac02e8d090c260fba28bc1150066000c1208189067202c4052805d00b2013401090851a6e16d43fa8167077a38646bf837b0afe15c41cc839f017a071465b8ddb03fa1d6c0e8823d1bc90fbe05285b50a7902060eb8080822b000c120800500ba38440958cfe80070fbc19e8189074609040028339014a017402d8057009a17040b384090a2e42146dc811507823a9c2df8e171bc613e405f81b30dd6000a08ac05b1b722f2c5e4840902ce0e8c213804d075e35f42258461017a20143b8878d100e04543068fd70b49145e0c48339000a090419e83ef0b82016c0958ce31a061dbc309848f0896145c3c68cee8edf33e46814737893e1c6c34745c180b234d40958cd287df0ce40c4800504820cf41f785c102561cda2e0c05919a610242e047378e6e0fbc19e824103120ce4052805b00b234d46dc83bd0f1a16fc6f14737800a0ce405286bb88960eea2e0c3a3014a016c02c804d19a6338c67c83bd0b76059c25f85bf103a33bc641806b0005163625f8f1c87df0cf4120800500ba42140958d02857f0afc1844241800a0ce4011801504820c2405282bf88ae0eea120c241000a04ac00283ef057d145e2a0852a87df123c19c83ee857f0afc19c818900b2145c2048cf919ad145e0c482bf067233e428b452b9eaa3d243ec45178a2e0dec1d180a500b601646748cd7070e0e541e081671a1e321c03882bd005a02dc2958fe51a2e16cc67981b303ee3b1466e452b816e01c402d8ce90162013401086e50dce1bd4333867506de1cdc0fe853b039a0714676451780ae0e8c02c8be90a2e0e1c1ca816717ea2f3c5fd80a50782015c02d8bed009a3a9c2df8bfd17de3f94373904a8a2f01ac0388bcf071e2fd2154c05b00ba33940fb8203040a33c467d8d0b055216b43ec43eb825600121a3c1b91cbd0afe0028339057e12fc1f742bf800a0ce40c484990482017402c80a5077604ac66a8167070e34141cf82bf07220fac23942bf80ba02941dd812b072a321403583910f2618cc02e805919aa016c672805717e602941e0804d0c2217042328cf10802000a120c339000a029402e82410f260afc773907907810afe19c87930482001415f8ee700ae02941e08c5d1d4e16fc610876f181d0afe0c483a30672008c00a834706120e541c38241000a029402d8059009a0afc7118d3d1b8632ec0388167081202dc1f783c10a2e000c6f5451780b6370c02c8d3d0046005418483871c4601342d98e2f040a16347f242bf8672008c00a8347061a090416b8005084e0fbc05283c10a56)) (q (ReplayFast.packedGroup 6 0x2f8c0d08c3a87df0564067805b00ae0444343866707d62f545eb8be303ee0e8c1f7452f88d214ac06784ad0972115c29782b7007615043b882a88a83056402b837b071a150404a83a31e562f8a2a0c05b00ae01342a08c2f03422f5a2a0c159019e016c02b80c11e562f542a08be28a5f056402d80571866312463581f7018210241d186c08a570ce402b8c1b0a2f1fd405282a9077633dc1e041c5800a192400584690136000c067805b00ae01340e28c15186e319c6268159056e00ec06081f7071219140c08c2687df056406086c0838b0014324800b08d2026c0018339014a14ac0e283bb0fca12241cd41c588d2015c25f84b90982115c23081c502b2059c60c41c58c660ce40588057004216ec1bd8f3f075e15c40e2851707de306a28bc05b00ae14bc28b8c3c8a5f0af41ce8057009a06842e08be3081214ba2ddc339014a015c1de87711e3a31b2295c0cf06720b64295454182ce102406081f70d8114ae19c80a500ae0eec1e083970a8205642dd852b0182184462945bb9e3a016c02b8c5303ee30f22a0c0570c22306a295c339014a0eec1bd82bd073a013425ec6ef071111a623480710672029402b84bd072e0e341cc863305b20f042dd8c78897b0ce4052875a88d301b4038806b0672029402b8bd117be11a45f28f1d0fea3b9c1e043898d0e0e243394317819e1b0433884010cfa0c5a1c4c3190221026e005864904c2026c002416581723ca204dc339014a017402d8057013605942d9851319020b0425f83bb092e1de427c8c3c85833d040b2c339014a0ef41e08165033b12fc2608e8282cb02c4052823c813702c4052819c80171924130800500060ce40528015067a002c04d82411b1a05946bb87690b7e14ac25f83c082cb016c1208d71019e029478986591d8e079c6c584b907760f041cb8f1c8137002c002833d000600bc324833900b6026c6ba8d71192a0afc05b8d6906f616dc6b681b51001026e0058005067a192413083390162029404d81651b1a067630985bf1dda15041e084bf1ea9059619c8793057e0e447aa84bc8137002c32480050006059404d80b7017e325a04dc339057e0e1c1bd819d01350afe0528023002a0afa04dc02f019e013464b809b1ad5067601780cf1e2619640ce8c9b00e20af43218c92833b3c4c32d8667005e01fa0b2c00b000a0cf45fb8d768017001419e8003005e19240678339014a013405e815902ca12fc1dd83c106f60e441cb83890d7a002c0ce8caf058237c20b2c005067a000c32482610672029402686a3001605943f283c10d1a3ce419c80a504820f0478e8df6833b056405e80cf0b7e16cc6628e4b074a0672346c339014a0eec1bd83c1009a002c05e802f0dee1a1c34586670cbe0fac3468f4119391bde19c80a507760dec1e0804d0016033c05781e70e72100418a8319034212ac66885bf196505960ac80bd005e033c0118015095a12e422b87590dee0c241bd83af1e561d7c0f3816519a232fc7a98cb28ebf02f405880a50d121a2c34e865f02fa1a3414e823f19391bde0ac80cf0ded1d662568159017a090437bc68503ce059437b8e488d47056405e8005067a000c0178649019e0ce402d86a30972115c3ac875f03ce09046e5475f895a02f434247598c9212e425681590006033c002805b0eb2372c34281e68eb3192425c84ad02b2000c06780050672016c011801506120dec1c38f2b194e32a41ce82bd03ce1a1c377c6f506d91a8e01780cf014a016c1dd837b0d46396c1a18caa8dd701ac0388ca68d7b02941dd837b0782016c0268dcd19463a9c2df806b07d6373c6d88665074a07ec33846a3814a0f041dd805b072a3c746e64317862e03aa005c159017a033c78981b303ee196432e8ec70d461ce418e831900150c5e1ec8464813701ac0c0809b0d1a0c547e3409b830206c403580b70d1a196476386a30c86044418b809b034d192600180e70eb1191e1bd8308834300d403580cf02b20fac05c86690cca1a2432386710342043a120c793014a0e541dd83bd0c76090431945b78f2602c405285bf1dda0ef41e083911d6104ce02c813283cf059c2048110830f0e1c7cd8308800b0014001805d030e35fc35e8d790c9216dc0f386eb0dde36423adc2d907751bbe0528015011e0ce4295849107751bae2db81e700ba36441cb852a8b6f017405880a5002a023404884971b2214ac2db823c8c9301740178c99016e1bac334807d039a02c405286488dd7017402c8d1d019e016c6b9868902ca36147a98d908d7b000c0c3800500ba016468e80cf00b61af46b9466f892a0c22324c27b04710ab6255847284c3000c07382ac830f061c0ac805900ba05746a5800300ae039c130805900ba0ce405283bb07823534308c4891e39061e0028003067202940c383bb07821844324848906f6017478e8f41005e332c6fe83eb1dc63c4a324c0a506720f043f283bb071a0e5c02e86331e3a3d042d78e57040a02f402e804d1c9e37f47b78ef08c23029419c83c10776001402e800300b636ec3088ca5072e3c746ea461180b2017402d8d27019e02941dd837b017a00bc1f58f250cd20f64344875f0e72374420084650c22417a1a1c64907d5061e001866f030e015c073833900b204bc16cc4bf0eb5061e0028003005e1a6c33380e700ba016c02c8057009a3d9c3b6812f084e) (ReplayFast.packedGroup 6 0x2c1457e842a960b2d4c5b3843315e92bf6216843915f910ae582842b171510be5ad842f15f130762f885ed1451306e08484951f2d30662bd85dd1f15305e03a8f58982b054c061812e982717c42f789e6982317bc2f88a14981f0bfc606c2c506f1301e603855d0abe2672603c9cd0ad62d2a4e8cc070abe15644e84b47968e15742af85591331272e4e5855f0ab2273a4a9c55f0ab2254a605c57506211fd62bd87f49813118c74349cb977615944e54c07977a15944e64b47980e2d1c2b589c8980f158c2b2899697532ea42b2856113792ea65d4856913913016022808c980715a40024c0191a615a442b4bff8bca3dd25fec2d717d52fee736860697ef156c2af885492ef156c4bb4bf588b20fe2453c8cb0902229a5f9c8890902220a5f8c8d1090222b25f7c2211ce92fb62ae855b16312fae2ad8fd520792fa62b4870e97cf40f4396d0150e592f9626984f297c7159c170862a97c30b847cc4bdd832e39ba30ec6350a5a18725edc437143525de2af897697b314b4231861c97af0f143274bd589061d0a27dc31d086613ea5e9c47f10cd13ee30387530e6213ea5e8c4c70bda39ba5e7c4f509de0c0c7c0462b8bd218aa5e5c5fd0656106a5e4c5ed0c110b4e16882d2978710b421b8b829757156c5d54baf819a08e259ccb390ad2159c4cb4b39937a15ac59c4bab8abe15744c94b9589e613bc294830891432e54450848111612e56241847f11492e3e10e81ea96e706bc1514b6d8aba156c5964b018aba156c453451b899a146c2774af3972a10a45c7490f8bfa143a46ac2cb06f122fe21688be89cb3a24272482580f20f3c1fb83f9058a03d401547e780061f9a3b7c5ef0edd20760658066900f10dc403860c902f04e40a743ad875a02d2406c55b1ee1202e2f88608900f125c3a686c71ef120162fe841a8fdb187c26585ed0d521fb2400c7090e591ff60c984ee8feb0bd481047f3885a3dd23f6c74d0c111fa6066823e8fcb10c421d8af28fc73e643a646d58daa18223f0c71f07d11f6621b83e88fa714bc09a4021804202c40e547cf896a3a3c30647ad8b062dd23d5c2f509e51e86152860a8f2b0c0c27947938d92397a3c7c559175d1e363a686068e67179c399478b86c60d3c289477b886a10dc2148b008ef315642ad88d48ee715642ad8b6c8e67187c2ad84c90e651dc65dd856117551dbe2188f748cdb02e47b040158172005225bc1f50cd910362f7840c868701cc1a14081806e02021f8c3f1096d1db62ad903e8ed31224819475f819a3f6a3adc03500f91d6624690068def18f483146ef8ae640c200bc48f002d1af62ad87e28d4711fc7da468d818e1da233ec56f1f0d112631b84488c9303ec81d4645807e4112321c0451ddd184e1088e708c2300741bc45c1842a02d22ddc1970ad23eda2dbc56109c516d63aa8eac8b33133c2b784ee8a83169c7eb860c8a5f3cbc09b452b90e60a1c4424517850e221a26cc4d90a2e158c2b08b388a2f13645d48567168d13662ac855d0ab62cea206c42d078a103225ec48d07f111a65868583161d0fbe064823e87d70b8416f890e87132dcc1708b42848300b4120434380ae030c78b4319807e0d9c822431581863d9216cc84d10aa0b8442742c182da3eb215fc4d9005509de161832e84c314141984241816e3f3c03041c58c6a09fc30b41a18ae2136c1b9854c822b124404dc63b0fed01360b782988017159c27140058bda131c821860880071924026800b000a000c0738339013604540d0809f09120164052805d00b61f941e086331e3a16bc6958d530a2613e43bc41a1822a0e5c19c833d00b202941e082411e3a351208ac339014a0eea04dc04d067202941dd800b009a0ce405283c10912015c02c809a813f125c0a9409b9e3a3022026c00b000a000c19c804d067a00bc25f84b9098212b402c80a50c660b643c98d1b1a86351464480bd02ba16d477e8f2a809b002c08a82608047124c1fe4015806a3caa005c64900060014005809b03420ce415f8023002a0c3422b8445013e09dc185837b019e015c026824117be07145e9427780b6015c1208bd4813f005419c802306160dec18683d9019e016c02b8035013e09dc605409f80f6005419c802306160dec05780a500ae013404f83c105820c546068fdf0632059c83343158672015c2db8c1a858307dc1028c0d0b66307215fc31506720afc1bd839105fe0b0401a80cf00b6015c1c4834318150e2601a807b0672015c026809f181a30547ef81f70632059c60c84b90b32119420083170dca3f9460e8ea718350c66026803500d6033c1c483178cce01fa04fc03500d6033c0ac80b9013e0faa18ac0cf0672016c02b804d04820afc5ef8bd317aa0dec0e2c071073a0af40ac81c517ae03040fb84bc838b0ce415f83910581068604d86490672071204fc6690cce1a241c48111013e0c540d041c5870e0afa04dc00b0c92000c06780050672029402d8057009a026c23481c50a56056429783bb06f60e3418b8c3318922f6c0fb80c10b1a199c1c44317867202941dd838d06f605640678057009a0adc01d83190932166418b809f012a0e941c4866707d62f947538be6862f02941dd838d00ae0c5c28b8be4862f02941dd837b02b2016c02b804d0172068418b8c3d185e07ec7538c3e863300ec15b805b00ae01341f784090632)))) (q (q (ReplayFast.packedGroup 6 0x170e122828d04c508ce2bc863d0466170a6a8c5ff04dd16c62bc85b103e12d9e2b68b66997f022c65f445b892a116a6a7c57f0f2935362ad903c868715ec7c540bb82e60d0a040c0bb01011da62b887689a9718dc7d9475f86a21d7a3adc0b90eb5348e2428d22996f122c65b4d498afa34ba6a3c5fb1cc905860ab81609a8b056467b4d4380da3f8a5f4c5e717d124962f389249a8304e475144d789ae0cba69fc2271897312c3044c2d890630b269ec049061134ee22b84bc854b0a943044bbb9a762eec2b18b489a7715642ae8b4c8c27153c30985189a7301cc03c839a98fb0fc463e4d35851a0a8a061c0c301211f96349865a8ef71dec3f24d318aba1dbe240876e9a5f134c2774cef99de2b9a695cdb7036231525cac4d317290f4e1e982d4845f07bc0f8822f039534a654f82db1525349e1238fc483b706e40ed4c9d993a10b421c8a929a4712947d74d2180ce04ba68fc0fd2055073e0e782a29a3b188430f8a8a99b70c1466d4d1b85e20f341fe4d178ad6157c52c4b678b22153a59ac56b0abe2a9a590cb3516ce12045904b3588fe120c59a4b958aea2e5268ac0f90095008624580211a291bbe3778b6909062cda67cc07919f1345607d81529a2711fc49648f791ee120c47c4d119e1a4002687c47f0969343623f84811539342e2898c971e3132de09f8cb69a130824107854e9a0f08240e14d05814e0eea681c0b31d6d34061458cff850e25aa67dc0a9077533e6162802a99bb09ec54a4a4799ba291c21c8a6299bb10dc66e4b95803600a45ca4cf7819e044267ac23303e100860108cf502923e4a67ac5750c7a18ca4f8c543037914f6267853c8ef71dec21d89f095fb0a2c57e4cf385b60e12678c3af1f45335e66b89d299df2a341468a2c99db17948074ceb899e13ca674c4971e39008601085df189127de24589f6804315d401084f293ef0f5c09f837908f127d609e847493e327c44fa843713ed339e2b5891e94830a241458a4099cb17fc12685e28043146c0104ce3851a2a2a360c0cf02b21b0266fc2c3049d308647988ff051a2432607cc0f1842366c6ca4cdd8876291266bcbbf03722a32010c0210ec5164e2a98593038532ce27785df09a2134c12b8c4581e600aa127c249049600aa126c24d049d1d8e02387628fdb17943f64c0f99ae311229eccb30a9d093e127802a804314f40108c0f1f410b1e24084b4804315d401081eb058e12547a040218a7a00840238073058e336e17880fd104933662ae8aa0904b03dc12b824900550b1e29e804701160b5c2ba8309058e3344045807b197612645a98649104a2b9c5568ad315c61834240855d190b1d3437f8384904b2d4c4128b9f16d22e6459b8a811746187c2ae84830bda0a1c5ff48258dde3a446428bbf185e2e045468b510aba17a4143902e8ddf11fc2408b228a7b011c045853d0aea133c33e854f0dde07044124cd7836a06bc6184cd5851a0a1c3d048259f42020c02380730fce125405a8825027a0fcc0a6466f827a053229ec5750a7a3c1c0f585ad0b6213bc268866f0c6514f62ba84cf09de122c29e4cd38a5213ba1fcc495079e00ac07a83f899a312447c44b5399a633445a94b058c023aba54ac0fb04b11f965828a10886b1f9454c8abb086a2b423f2c7e5087210dc54a4cd396262e0421a8ba299a310e421b8b06999f09fc12c4c459b5e366c6224ccb942629bc72f8abc99930a1c1424cc389223e72660c49502a532fe24b8f3e9977122c2394cb3899e15cc277857303d616b46594cb787ae11d2659c1ef03d6020c657c20f047d32ae2f2842d202532a604581ee994b1aac34c4ca3841208f264eca9108662aba64cc2df18b1325e2fe8510992b037c0974c93899240e2646c0df0299321e0db8c868483075c1204c898bb20fda643c3690a89321660e860695df0b8457746158bee18dc22e861495df0b7c5774c83886e2dc2640cad90516270a63fc55f138531ee2188b548edf17943b74c7980f6054a63bc5fd0bc60afe26b82be97bb17c45ee42ed85da0ff25eec4c90ab62f724cfc431086e267a63ac2d707fd31be2ad8c6e97af110c7c6472597ae1c92633c56918cd31ce36d866498d7065c635860c98e315a42ad89a498df181c635ce6d1ffd31a617082df15d5319e2f38fd8813f0414043809e98cb125c62d4c6185be2c8a226c5f9089a3a5262fc44d0c352ea65d485590abe156c4df445b81fa116c1fc4c5b8aee0c4262cc61f1d1240f236bc6d70b4d315e36b82a28e7b1cf42d349c9844e272227ec4cb0be6160c0cf84fc975704240a9480187ce200481e4b3997562ce2629cf57066d314610c90488daf194436b4541844e1502627c2250446240a626c22712d9312e7eb85a6989303ec12b4c438446168a620c6c707ca039c12b4c3f9d661b9261ec10504ad30ee81684ec986f08942d14c3589062cca619c22504462412617c61f177d30b616d8e8c984f13345c54c2582720532611c5751f29243e4878c1f843206a25c5c32b121d1fce2f787f28a3715d428d4b5b96b615ac2ae89a496b72c742af898c936f006c01483088e131c242ae855f13211c26598856b136d16d638485b496a72da421d8afa960b288421a89f68fcb1f945584afd84420a8a3f2c43b15211dee504843913e910be05183c0885710ac3bd87e5085d1f6623f87d88857) (q (ReplayFast.packedGroup 6 0x378a7efc5f31ae13f6e2b48bfe9fb317bc21b847f1d253f5e5ff86070b96410a7dcc3cb17e93a7e2b185a09a8f351c08c4c098c7e3ee47c24be188ae3a7a2c1c48317c114962928c0883332ee45e08583177d00de0d7818103ae00dc0cc4fd58ab615a44bd4fd38bce17a457b4fd1899e00847e7c2f518453f2e2a9854d042a166a7ddc6351f3d08f6106823d014e3eea7e3c27d1f8b094c2ed86189f6f131c7aa4ceb8ade33aa7dac621048a1aa27d9c3d11f053ea679285dd1ba93e7e2288fe89e272c4c5838431160537360d88dcc86bf0d7c1834c99848e178a283c55b19310866283821899bf0bd4709484999be2124143884699bf0a2c144886c9237017466f491187423c4a1f5c3eb1222246a489cf57065d244648883eb05b6244a1f5c3eb12211bce2948598812b10f438686f30dc61a7418f809d012a05e271fc3a3095e100c18f8e3f08793e761468a9a893f0e7c257849e9f330d046c38ed91ddd19fe068867e9f2b0e7c1b64f8d8e06172c271480185c220027c5c5670aba2eb27c4cf7b1e713e1e022808e9f03090c12b43f58c620fd47cf82569ef318ec7d54f75894e27d27b8c57120ed07265fd84e8834300a40e181c9042a06827b2c43717fd3d8601c80b91fa204ea774c5791dd1399e2bb863b1ccd354e2fa842d1aa53d66127825689e33fdc2784f5585c2002a011c301004539be2e58e6e9ea709cc7a84b05848e09cc5824c578656414a2d1cc570b4536d61128db49e9b15e42bf83bc9e9303341e04f3f87920fda412c4451f190fd6178830507ea2092079c24b01e6095a179c2f31bf53ce62be84f28467148c1194f2f885a0f14170848307c53ca61458be89e4b0dd47a34f238216095a78bc0c701193c5631781528c230e343088fa29e270ae47e94f07808e33e2782c5711ed13bfe2188437155d3ac61de8eff078215fc7584f01870e0ef2657c5ad195d2506780894084c30b0c1304eff877a123c1e04efd82ba3f82779c57303853bc61a8832e9ddf02f403149f1840227c26fec5b307811c5e1438dfc817f06440e54031817e00c2250c4031b26128438b86e89dd705bc08c4e7985720dba2cec0571e09152e1658e78869b08542a5859c84530e1c606417b84520a7c0ad817a84c30d341304ee98aee40d2773c5690ace2672771cac9086e2aca76ac43713653b1621b894e9d6f2b7c543828d14513abe5138ad9051a2a12756c98112aa0a344b54ba58c16289a4fac48b13e90e261c48ba49d5700741984ea7816e3fc2751c15f1d8604ea6d1c011063d31766d18dc30362317274cca1314de0a3455e4e9594ee28641468ac690df2a6c143886e9d2318845264e8f8086019a35bc0fb182d077635b81dc995717bc6554e8980f201dc7914e8780e601d47e54e83878a10b41f24d398af634e2738c60b1d32397a69cc49305fe34e2358c07300ee1ac2736c44502064222732c4850c65396e2b98f329cb315fc739450f8bb6177c28748198ac2156440c8e491041395e03980771ff92f3e2bd8bce9cab176c12944ed8af613b2729c5790621062624982ff03120d0a728c87708fe21ca727c02707aa3db46efcddf08e539365fd8d4c9c9711fc4594e4980ee01e47934e4783de0316062808e9c8b187c2ac8bfe9c870b846a64e41819e059c0884e3f8dc61c3271eceff1b1d0f1e1c681f7818e0ef2009c3c70025069e0fb81a69c77199c2c64e37818e0e547b54c598ab63162152c5f1054938ce322812e8f271e4c3694b8f850e0a3472f82a3036e2e3a718c28d1c5f18841438e74835306a40c682529c47104478c42c19eda0b0423941db8512076a710cf990f1938762c085a09c33006c7744e178c422ffa6dac28b0545367e12482529b3315f427743f789260bfc1fb473d8e7a13a26b8c19f1ae130ae6cc905d185536666cc81b30362367a6cccd99036a36d2472c8e5044e269a6d8c45707fd2d9e24a8db0818700fc06146a58eda10e45fd46a189aa2d9a0ccc6a50d420662709c57b09e9384624a83fc9c0316447b44dff8be6067c2e14dfd9cbe0a3432b4dfb89260ffa6f5c32f003a019a018c0311bd51afe018806282f705ec34f86be8637015418d86709bf300b403e4df584f604d26f9c0d3022137c60c881c281db1a040764def8c0a14e26f5c1b500c109de1a482769bcf00b40314de5814e0ef2071c0e302310c2e00c830a9bc709141414ddf82da050a647c06f00da323a185c027061537762b98cc28423133428e84ee8317062c10881a89bb70b2c19b4dd786a6019a6bec3a70965099e2b78d7c80a7014402982669bab0dd47b64219843206b208bc1170269374e081825898bf17e462f4dd1849e00ac077825487f7040c22c83fa9b9f122c1884dcb82123e6a6e4c0fb1829371e24f813b0d261c526d8c3cf07ed36ae1bb847284e309c47554da984e23d426cdc38d1f51192e15c803d0c95063e0c781aa9b270e8c8284d9180ee084405a4d8f873a0af418f4d8b86923d6a6c4c0d102ae04ea0e3c34106fa3d320c9c1c70386064c2a64d87895e05741c5467f805e19fa6c2c365019612e41dd4d7d899e153a404c4810e1d180630088089af3383c27c8e049aef0da42a64d75890212ca5fac49501fa2fd26b9c4591f3535c6122826288170f142054d6d9d12002a6b5c4091b8135a6121864e9aa70f14329c6530c0d) (ReplayFast.packedGroup 6 0x209e0018c7687eb000c1fa481f80063b2240ac0031e0d204e0018ef6901f000c67247f980063dea3f7c00316cd1f9e0018dd08fab000c65947bd800633e21fcc00307f1093e001824e8f73000c66d424d800609321d6c00307591ede0018bce8f6b000c81647af80063f323d2c0031df11e8e0018f348f43000c77a479780063c2205ac003016900ae001802a879f000c1e747918aba32aa3c6cf190a311cb62648e4d07ba3ed22dbc62905c21e1c2e385c90e5a16da315c62b0b922ffa3c4c0fb1f7d002e24182e118a2171c2e4872d00151e1e2c1878c8f0b0da4700461389aa184a3c1c57f19511df67a4902a8e5f17c477041db8b76065c11081db0e5d1dde1e28be68ebb0a24143896c8c03000c1ea8dab00551436001850c8b6b11147cd45a3844e168a25ec2e1152111d62b88e9c84e300cc05e9068803f000c0828c448007007c3f3800308c63f1a137c57d202d04ce13d8f84816315ec78840af9c3636fc27c8e2880af1214808401f8fce12f4407800304f604cc02b8427003e09c41378d5101ce20ac30087f9103e16d4351401f815e000c13d801f0c5e02c480542798bb63b720b2c3c51f69007e001827b097a1d7413c80af003e12ac12981430bc211d202cc03502c9015e001805900ae37d23aec00304f61dda13cc00304f609e2296c5730a9d116622c8256897b14b413d800288b3178425e4291890a3de20e7c4871f2d029631d901080bb0a2c14681cf1cbd016e2b986328007029413987e700061fe402c805708b21e5a001c7af0efa209c696800300ba016407d82570bc2176c02d8427085a10843ae405b8be2181c3a6805b0b061d5c36c874d0d921f543c1822704421ee43f782910f491e0e3ab86d90e9a1b243ea87870f0a1e243c182918afe2e3a02dc7570db21d3436487d505221e1c3c2879100b61e0a148c7570db21d3436487d5044e08843dc88150f4a016e2be8b8e80071ebc69685f1104e08743be87d5016202bc1d9880f086e03ec12b82910bbe334c001852300b61e4440986550f69016e2f887d5086e181c3ab86d90e9a1b2423f8c5100b608843d087a30f6e15e45c747a18be219543de405b8be21f5430387570db21d3436487850f12188414385771fb62e3c3c140038be21f54303874d0d92000c02d805718561e14143828d20361e84631874119f940ae045857f03e138862be8cc2904f209c3d7877d105617c43ea80fb00b2015c09784270c0e1d5c36c8e2105460a343de4e218faa0a1c3de4d6d8e0e1822696c827105531462b38e20904f09fc0524797820604ba3bac567098e35b213ac2872035029605282750eea09e602c805704f109d63f3813388b2040c09940a5814a20ac13a880f0fce14b602c805708be04d213ac2750fce14b43bbc05900ae113c09a452d80b2015c3bb827981f604b213ac43708fe016402b8279078a1d3436383e501ce04b2052c2750fce02c4628852d014a08fc3ea80af00b6016414c88270f5e1e5c1138d2c98a31f9c62f80af00ae118c3e94c39836a30e228ac1032055143e2ef85db0bc21454628850e8267015c0994df18a9a154c10a8df09ae3084c8004d2f82063e4a2c2c5850b410ffe24a83fe935b34bc0d54655851a35c432a8bc8933f267c4d6842d1341414e02080668d7311942158e2683b71ae40ed4c9180d601c464849cf8442089c4e750518bce17a45b741018bde0402825c06f00d601c46564e3f87c238fa69bc4031a6d40562f183d587ae0f52693c49102990f561ea802a88cf119c237814c85a30b44693492f885a10dc497494384f60aba475c94311d608944854f438c422a320fec18503fa06f23f2cd890fca018226ec57309ba07042a745c180ee1702758c16b1ebd32be2df80cd1e863ac46574f4fa02a21fa45dc3eb1c29107e1e8841e915722ec24188aa9a0702cc053816f1e9e340a824cf5f015e1224727824e80c300bc05e80609df73ff477d8d8e89eb15f429484f51a9240b259ec5db0bbe14424e0d049167a15ac4e050498ad2159c4cd504583820652821c3751e09306660c83f6a07f11641794ea5851a3a946ff4c598bce31627c7c5671f1d403628f900ca07b2ddc2ae8b1ea06b22f421c889ea067158c2b08b3ea06306fc2a8502f8b2a3da261dcd491875408634e868902bd405680a88929e3f02dc78f42858d920a1280dc28d1bc54056146886aa027221423f8888a01f2dfc23f8ba0a00f293c21b8a5284072c742ac8b1e83ff080c0ff8dac84d309a414950018bb6178405f40e181c23baa6efcddf08f104062f88a1881e303c4080802a9be7055c6f94c378aca30da2c1c5670b053e660198f989fff05640894e4f86e2393a0edc55f03b53ff61ce906e9bfb03346fe4fb18c7e3ec27a2c57f1d39334e2ba8cd29bcf03347a242ed89260bb26c9c0b71bcd36462018d928887016c6c842f988860be267ac57919e938062b68e00991f01ac64747f38bd21fca2c9c56d0b2508be2bc822e97cf156c5f344fb8bde13ea660c0fd198119be245866e9eff12047bf4ff185860b341fe47378e6e33da6f9c0b902f1057e0af8df29bf307446fc4fe582d63f327e3c6391f8d3b061618ec09c43120417084371c41209608188249f1f17943818bff0e46171c81c47cf88b23e3a150c2a10f9d1f8e3f1860c9fc717d418e84c7033e13fa7f0c7470d5a))) (q (q (ReplayFast.packedGroup 6 0x29ba327c6070e9a1c9c31486271c9a40dc649864f050e2a727d7cad91f3b0a1c5424871850e21c27bec8ad0f0e22f21e9c5fd0bbe3df4127432d865a0f4a7c4c37901b9178e2f182c907da34f2327c2df05ba293a1eec5e509922fac1ee864e9f0b2ae45078b77134e386c5354b5d96ba2c0c2168afa9efb0cb428c48279fe60f444134b5d886610e45ae4f7b96e211fc5cb4f6d9236209a50dca0b08fe286a659ca010902286a011c24901e2008c1274a1782023b8241ac5e50e063b8439185c70bde17c42718a16906320c441a47e18c521f825ebc879050e222a5e5c49517ad111e2238bca984f120c6a849239966248c2408916983f2b6c60f8c269ed32dec5378abd068e26aa775c1351ed23baa5e5c3d1094a2f2a599c203086e2e6c2ae8b32916f218c2168864915322dc24188a896531574594490f8bde17c450b44cd86563524266890f15b53da609b80db0269322608182568f17144c3c5851104ee32227acc4cb02c931de2b38b1c976f13d46118a3981de095a4b1ca3905160a1c4b14995976e26545ff4b8594ca120c52a4b61959211fc5594b5796ae2e145b04bc3978631da611c5df0492092c3da8c2297af04245eb4a0d943a10dc50649c5868e2a024cac9c513293cfe7148a269e6b0f447d784731ec6235420e4f139d6205ac788cfad04a93c261448a3685d30bec174824e9e0f3a642418a071dff2ab41468a5e9df3279424189e29def2cfc2418b7094133bdc4ff848314113bde240847f13f53bd6569847f1579290652089809d93288c21b8a129ae7094c12c8105049d33fe00f825693ab290467f8980929705cc0b7841c9293252c14582871291252e4ea8289129531c645e848311592f4e5e9886298030a2c42d4bf7820635ca56acfd512ee2b52433cbf718012186430848110cd315e1708aac968331c44d1855f16d52bb6431848310c120e641c883a95b717f462b49c58ad615744e249959682280c4ca8aa51c36295a4bccadb0abe25e253ec48d1049260e53e89830aba261a53ec55f0ad62bb251ec993090226ca50fca79090229524b3ca1f050e0a2c4b34a1f92fa0a2451e462b97362b3c50f89b91c3629f22e6c62b0b9a0f8a74ec47f107d234623f88d09c9712146ef414187aa05047b64831851220c25aac43308722d52714cad9175a270c5428e1b837239c26face7115b1374609582b09b57188430f896489db0bbc27642038406158c81e4cfd8c42187c51d4b85885a2e1266dccbb1ec530d666d8b2f09062d825dbc61f176d2d9661a8b6509022c7a61ac47f18692ef630f8bbc9073120c41c4ce78afa07c2499c4d119f924a6499847f125124be05483be924324bc49048ed99ce23b21dbc3b71e79354621b842d164935063108a6e9a5b29842188a629a473bfc55f842d1561342e384843716b522fe45f88b099fb134c0784cf9888a3cfa1d8c3b101693396145885499b711fc2408b1a947325e41448a3896af10c421b8b5687f30ba41fc48098ace202240ec131026a010440e40dd8796121c6ef80dd08f132ce23f8483123132ae05384aa9953121c1fe4c7b8796178a1e7c3cf101d31de63d8b5e92432484218892298770a2c4b04be99d1e04ba26bc51309ae144257bcaff085a2bda584c01f02a52be60b980b4849b12542f0824d05f63df2577c61f17592a6672588ca91330b5c60d477d85c22faa353c72d162513862708fb4883f129420f428f8d4e0a3a396c89f03db1cb469781ed0e5a1df44fc85f11d2229345858afb16a62c1c23f86070e9a22644c5863d00163964578489985122fa23bec72d03da1df431e88988efb1cb40f689f90be22c2c57d877d0c7a1e1c57885771d3926261bb854c8e5b28bc0f689f91312293454d872d15323a847894a99850e1254305874d0d9235046f1498993f228bc0f685f11d2229345858afb15360a1c4c48b53160e182c23f874d17fe1b245f485671bc6262c57881390116125c0a74989892218ec1438e911f562c3c2ad872f09063cdc578472d8c7622620f6cb13113e07b469789f903da1cb45268109145e26242138dca9497190473949898be21254303874d0d9230946f148978316342a396c1ed149a0a1c6978a9a8b6f18fc15941ed9626227c24581ed084e16dc07d827b02a6191409b45b783da29342db89f915f62a6c5a9842d112e2c0c3a68d230d9230ea0f6ca4d0b6e3f4c0f68b0b1622158474889f915f617c43c3860717fe2bc43a6847f160e18fc23a872d161d07b652685b7145e2c2c58889f915f62a6c2f882450c161e1c3a6875715e21b2436c8281054606dc10e822503da262a2dbc89f0b6e2624525477d884e1df24c4c28913122c2457c8a9901f63efc29c830715de385254cc28704f62a622dbca4d050e16dc2138a9b16a61df613d8b668b6f0a241438b0b16222bec54d898b0b6e2bc47a2863f0ef92d9e7f68b671f61225e30485f113f117062e088968b2b165405a4a2f98ee278463b8f9d145d31de526828d13f11e363c68f688e933d5c3a44c63820640ea622c04702a530ee09c901a92b306e438b475d8eba28bc1458958913312545f080fd08ae130c236814c8b83227421688988007000c2e04c09800640521eac00307a903c600180f089eb000c27a4be7800630ea5e7c0031fc92d9e0018c0892db000c7ac482b80063e2215fc003057d) (ReplayFast.packedGroup 6 0x2a5c1d480c2896b2af424ec49101fa115c3e7814d07fe037c1828c151a410ca6194849d085a2b1a24ec5f10c121d343a586290c3e179456c8c41158d126e02987271a3e17c42f2849b085a2b047218a9e8937126c30f8c4115b10ca602985f10c121d343938d1f0e6a2acc1948c9d1afa402c7f943298be218243a987311fda12441d9845f157203ec0a680df025e019412b8903049e13f455a832906ce143a24dca8f1581014e56984f112ee17c425a8d230c3e1814029849b08fe3d94722849d09ea008456144f58c0a0f14749802112f912762f8861f1eca1814010903c8937348c2f886070ea6194430284f500422ae42ac85a7043a313c815897080a713c44bb85f1096a348c30387550e421d2c36187530ca21814313849d093600842c3808b100e174c1e280530fa22b0c2c287908b0f189c30387550e421d4c328861f0c5616142d085a711c6343c2c380c104461e6c3ce88f4893717c425a8d230c0e1d4c32887550e4225dc278849d0c52189c3a686c70dfe1a8c073849b15262a7c16d8385091631e224dc6070eaa1c843a986510e9a1b1c3028fd9093600843e08c2d0f8e1f1455487918b42169c2c38d0f018223d2351c6a31a521f8224ec6290c4e181455787cb0f922a44010849d157113c64bb85f1096a348c303874d0bca13c45588abf078a1e4455087f51596132c51b479192ae187c3c849578be2181c3a686c70c523a0c0738a970fdb3c244ba44f192ee17c425a8d230c0e1d3430f85e509e21fd43f680fb157a3d947df855f12f225cc7ac89568fdb13c407d8fbf148113c64bb85f1096a187c27880fb09ea3d9454b905089eb187c5578d31153913c64bb85f1096a348c30387530e6203ec27a8a97146a2a5c31486070e9a1b1c71283c505ae095c27882430a3e1fb44ca4a97a01203cc12b85df04921ed479c44f59fe603cc27a808500ca0bf402544f58afa1f343fc84f517ce2ae4481851f09fa2ad24bbc4b512ee2a5a6beca9d19262a4254bc5f11a46181c3a685e515622afc56483c5099228de7da8a3692ef17c425a8d230c3e2a5c6be8e4f15662b047b283c512ee3a4e04588069c9f181c3a687350c3e156c8058f6512e231ac4714d7d9a46181c3a5874d0c3e17943148d7d19023fcc6208a35946a0a244b94d7d8c4e181c3a687351c9e022c5598ac1078a201a54bc4b51a46187c2f88a971afa2acc551855d1ec935f6303874d0c3e156c5478f650ede2a7254bc4b51a4618a456c85f10c0e1d342f2861f0e962a3c6208abc951f2a7c2c18aae896b1ee47498ad885ff0bfc60d449d8b0a1b142d085a7096a127475c47c18f821f0c54b8a8f058e3a7c6ba85a702ba35f475cc5871d753a4e2f8889917d5316662c8a2699bf14a466f4d358aba1cba04dc485013531de63b89a491d323a402e88fa99c724fc67189c995fa2724151493f91d224fc47d82251a6931de57e828d14d12dae63b8b6a98d7157c6354c1f8756008256dc24f04a523d623f8d0f1d26057475c418d8a3e2b6c60f818d1891238e482890311c623d41448f648c572ae44b3862a899b147c2665001850e3f4c3c38a5a9ee72d848164c3585e2093a27fc4cb033e0c7427f499592c630d44ca48e1850e0a2c4704a658a52008215dc61f17da2994143872e846b06cc6f0403d8af202a411a900103d5004e2f88e4d0c161d342f2861f09921aa415d874b0ab6004c3c383dd20361cba009c60b0e9a1cd47b985f11c9a31bc01e84c90ab6187c7f9872f0026248c0cb895c92df41740cb89710f0e25ba82ec9030f0e2402576cf4515d9416658e848116c525f62af855912f941462af855d12dd27164e289ba8c57187c4be862b0abe3d9281ec5590aba2aa281bca33037225c2816cc811dc1406e143828b12b5405e4b782891461405612283dc83771e1c3528a8e8027182c3a586c30e9a1b242f885e5048a09d473881bb1f6a014c06c8012a017156c72745cd8ad6120c16d85cc84bb0f142f8825c9653182c3a686c70be2187c722872f1c4a2ca2791d0090afa13bc2ef87d49cdf157c2ae894c9c9f13247268d3985ae321a4afcedf19da0a1c4af4c3d89021cba206c28b109d097626587ed063a13fc12e840c8fab30f43ea4d17850e21721a1c28b108906261a18d39031124ce68b8964831324cc0c440f781ee20ac79c85df1e45071e05b81c680471784011472d8c0a1cb2005c437001519562f686549bf302dc6fc47b78b8a39ba276c4ed0f6d1ee63dc8c1a95b7147c56d4c918912393a4fbc02713ed13b626884ec879b01b4648426b8bca4142070c26b01c10bb61e682ec900f11fc4034f8d8bce3e32150c629054120062b388009ecb11fc7b24ea381a63a8a0e3c039038d371e0b18dc69cdf188c737449f82ba127a250c3a3094105ee060817a85831224160464b80e2192a29ec5730a7932fe80483f4905740244154a1593fa120450a4c878f06321c65f48bf917e10dc21888ae90eb21cc144884e8a2f145c43a4ff39ad225c41448a329ad30a2c143895c9883132462047b9a00a1ee2620c3c51ad2310251dc77712f60a2451d477785160a1c4b242d99fe60b64609878711090b6626f86290516214416c8777109d3fce441828b10993f96447828b10ad3f6e43887870a553f565348287156d21c643888829fa729ac1438ab89f9b0a1c52f4fb1850e)) (q (ReplayFast.packedGroup 6 0x97473388bd09fe156c2ac8bb089ff17c4304874b0e9a187c2f28ee1119231045eb425d84060c0430f851717ae2c04397420382ca09747f682d9040509760b280fb04060ebc7df805306022ea427f825d1c5113fe2f886090e961d3430f85e512be3b847f98c411901080e02985f10c121d34364816501f612440a6813904ea037c7b38fed06021d5c36c861f0c0a080c24d80210c8a04bc25d8b4709fe18a447b87d1044e3c1c15144ff8be218243a686c712be3b847f9901b185a1d72101c0530be218243a686c902ca03ec248814d027209d4180874b0c3e080c5c28c4904860f74537420380a617c4304874d0d92059407d8491029a04e413a85410602187c10184ff1dc115062ad855d14a913fe7d787871f99080e2f8861f17da3ec477041658602014c0b282030cde13fc42485411ca2386c427847f10a515062f886090e9a187c770855f109e157c4238851078a0aea27fc57b0be218243ab86d90ea61cc43a686c70d922e3c72885411c8a13fc1508a7689ff29ac53083c30a36291447c84ff14cd19be33786a915321dbc74e847f17ba214a3b7c83b17ba213a354c5f10c3e1aa46728c7f1dc11aa62f886090e961d3430f85e50ab63ca4397840d18822142337c57f0cde17c430487570db21d3436486a3971e3942337c5f10c121d3430f851717ae3b8445988c1078a2a1415dc5f10bca0aea28bc5f10c121d2c3a6861f0bca156c397852b1882145a101c165092e03ec60b820305b315ec62485df0496092427982ef060600aa12ec6290be218243ab86d90e96187c624824307ba097470d828d11ca0a8a12ec95d17ba23e2101c20302ca1e2479f830102ca1e242f886090e961d34364861f1892090c1ee8f688407014c18081650f1217c430f82031dc2156c79f42038be218243a5874d0c3e17943138ff3190231044af41658602014c30f85f102ca080c450825d10920b64770425d914217c430487570db21d2c38587530e621d3436386c90c3e15f45c785411dc239142ae8a51149e296c1e1851b1486097452b45418a56145c150c79b1c49080e18080530c3e080c15082d90a7f1bbc39742d98be218243a685e50abe15745ad898f12b60f1415dce710a7e3ed2150c2031a02014a101c0fb02ca0c042f880530c121d5c36c874d0d92181454b857d04ae2e3c2ef84f305ae00841508203055b18942a089228407187c2f88ee11652080a150c6090e9a1b1c3138629055a0a845248a751d1a3f4a156ca631c4a29c20b2c30100a6187c2f881651672004c45086a305b23b82009cb390c3e17c400987c52059004e07d85f10c121d3430f85e50992095c12180130d520f146b4872f12462f744c6876f134105960b288d7060205942f88f7c82cb0c042f880530c121d34364861f0bca03ec43c82ad0cde09d47388139029a11f439782bb0aba14fc0b28b268cdf187c50f8d3514a90ab607d85f10c121d3439a861f0ab63b84491866f1d0e095c15685418a822d9243cc053050e0c042f88a8501f63a1c33782870c121d3439a8257055a4004406885594c61e1c529480d8c4e0a82156c5e1091615e415687a503d50ab60db880d06d20ab2180c5150601115e2468103191a115a351cb3919ca3b82249c0c319290c0618081890925174e146874e892717c418087b90926040c07b861f17e23b842af855d1099124e08186a28603014c081888b112240fc2e988af060210be43c8e1b10a90c060818493207e174c45782ed0be21824217810305da124c3ab86d91d5e0a8c10e8e570601255e09c8275150910be217830186023e5a448c88b020622442f8861f115e229c77088f58aba2cfa457c61f0be2156c726872f05ae11f47cb489182062fdc2e9c5f10ba522360818fbe9117014c2f886090e9a1b24445827502723c6a445c495020617c47cb82d717d62a12219c605115e10cc2e048378c3e31c43974807962e10c458a47e1884e3e6a3e8cf850906266470d8a5a8f9f120c4c847cb8902293a3e4cb5515ed0a861508c4a8f8f1f1c5c1843b15fd1f1e2198b0a8f8b287c70d8a3c8f3b402482b825305d60bf4127405380a6224a3cdce8305ae039c3c8cff71e710c06180896c8edb0b5c41546a3909203de65f900901ee095c68d8305049d18ae08181cf05ae2fac44545d397ae181c3a6872717d60b5c7cb849310de324c43844f190923b821e1d009176d0a167c08284865320dc44884fd11190a16264861f0e4e1aa46a683c32045014e0298491050a03ec0a9814d01be126c322812f0b420ca225ac2ef049d0ca62f88053050a03ec248814d01be126c3028021065212d430f903d155a120c77044bb892200842be82570c6602144b68f230ea2178425d82c51975126e07d849102a6117c27842858be20a141ec849b193a181c3a687270e5a1db456c449b80a60ea42f882850c121d2c3a6861f0936120c551901514610a161948053092217c407d814d0272037c31585d308ae32743038a33206e1d34122828488af124422b83ff182a2fa2315c45f08b22af22e9cfbf0a1e32745fd84f48a1f12440a980851f7e2f8422b904107fd13d66be8ab28653014c248832909ea03ec0a9814d01be1914097850f148116862bd82a88b0b15ec3a88e128a1f12440798257010a20ac2f082490f7a406425d8cba89eb124422f80fb02a6053406f84f1825e) (ReplayFast.packedGroup 6 0x20fc1e184cd119e13f44664285886e14aa0f6c427020615047c882d717d62f5a0b2c053002617c475080fb050a18243a687570d921b6415681650afa2a5c5c78a4682cb17c430487570db21d2c361874d0e4e187c0f68b6d0e5e248c1638165031a2cb2163cb5f14c639741468b730b8507b621b81ec855b0a1407d80531d42004c14382ad152e291a156c285050e17c4304874d0e4e014c16382ad14a6390c53c42ad8c121d343938ea116be2c5c64982ad15e90b1e142828700a63a840098a47002610dc14282870be2014c7508b71055b3a845f582d70f66012a142c01300a63a8407d8605086a2a5c77185f1050a10dc3be8aa0850b014c75085f10f9a2fac16b804a8377187c2ae8c3c80b3187c30482850e9a10dc66c82c68027014c30f85f10376004c42481d91142301c5ff401383760164029861f1d42004c193853f00b206ec0298ea100260c9c19484010abe256c12282ac8653187c2ae818d0e5e12044d08e1b14c50c9e2f88605050e0a2c4708961101a0c9c4b342ad8c161d34364855f12b60a3413a90471fe906ee02c860b0eae1b643a686ff0d92187c2f881bb055a15f42a08b8f11420ca45ff855d0c161d34364857d0eae103636c83df971e297a194c541114221dc438880d10fa15045ca83c30c4e103443942ad8376014c30f85f1055a07644508bff0ab623d2156c1bb00a617c40ec8fdb17ad076608185b48377181416a80531d42016430f81bb03b21364156872e83b301640298ea1037615e40ec81ed01f617c47438b3f0c3e156c7268f6505ae012c63441ed8c3e2fb429f41d98c161d5c36c874d0d92187c2f8855d031a1cbc2408b5f171e21520ddc05300b217c40f68f9c831b187c2ae84830e5d016630f85f100b241440c68bf310922ffa0c6c05920a2014c30f85f11d42181c3a6818d17fe0b1c54e8481156106362f880590c3e014c75090510376238c30387530e621d3437f86050c523fcc80b832712ce13f44b1818d0eba161c16d8975070a07646254327804215d4227818d0a52258c0cf89ad1bb101661938bf30c3e17c402c8bff0aba2ab202cc327037617c4303874d0eaa1c843a986510d8e1bfc02981cd065221c41ef842b0c4e2fcc02c88888857150455e43df8a822e543138bf307be1036117886f00f633ca1efc5410a550ca62f886070ea61cc41e184cd06510c9e0dd82f38c0a0b5607d8a970afa122c31980210c810b1e2f2870f1eca120c55042858c3e2ac454e855d09023b8202cc0590f8106ee029861f0be206ec56a828515922a8c24082a799022ffa142c5f1050a2fcc42482a6850b17c4750896f18dd06ee2f881bb17e60a9c0dd805315b217c4303874d1fb6111414241bb80a6187c2f88ea1058e06ec5b08aa30aba2ffa0ddc2c70ab6014c75080fb0c3e17c43038bff1c9a1d3423e82d70e4e305c02581bb09e90b1e2f8805303da2b62025c44f01f6312402585e10bb6177c163896c83db181c3a687270c4e3a8407d86050992138c16b8c490bc2176c2ef864f03da113c163804b12da01dc03980a3015a3cec0f4404b810a019402542c7864e106c23382d480b30b1c6ba82db070a057402c87d8854f187c5808bfe840703ec7b3814d01be126c71941658c3e156c5f583df1dc1014e029816504060a9c17983a916b90bce1538103084e1162153c4270be218243ab86d90ea61cc43a686c90c3e0bcc2158c19133e0a2c2af834712421cbc15384b114c610b453842f385e62f0c21985f105e62f0c264855b17d60b5c304874d0e6a321c45f42f3884e17c408182f31bf62ff43e3420382ca080c2e0840d0abe15745ad842d131d103602981650406109c33784930b8220dc145840d085a2142337c20302ca17c402986090e9a1b2430f866f133e342c14583470e5e309c696466f82ca170608187e08927124407d8f6709260532219c99f17ba2482101c165086610e42168203084e17c430487530e6210ac354866f0a8215f430288c50b8220f480684fd118510ce0b28203084e17c430487530e6210ac354866f0a8215f445c84331076403427e88b48d5303ec6938f67152e037c719466f8be218243a98731013610ae2a0857d0c0a10ac1e1900d16b2248427e8b568a83040c07b420382ca109c2f886090e9a1c9c10185410cde22f421686a9114519be08184588a83080c0b285f100a618243a686c901f6347c693813904ea29bc2168a768a2f2dc42168b908407059421385f10a2e11f4101866f209d080e0b28517184e18a42a084270be2014c30487570db203ec1018beb05ae0ffc4908b590ba634b22a0c57901361502354ce43118115060b284270be2145c23e8541114e19be4508beb020631d22a0c1650a2e309c21385f100a618243ab86d90e9a1b2407d820317d60b5c1ff8b8f1a59145e0b284270be218243a68517209e22fc142c5e502060a1228bc165084e17c402986090e9a1c9c30f80fb0406156c2648beb1dc20b5c14383ff1a5a3d5480342038f8e3ee45e1416582ca080c029885b1c3621fa180c5f10c121d343648f6884bb1a941d4872c82cb080c2f880530c121d5c36c874d0d9205942be8b8f10fd059610183010be2014c304874d0bca059412e851711920f1446b84c91f6a21fa28bc57f09ff17c430487570db21d343648b8f14dd0976101830118e1059610181650602))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc59841518b9618840a88a5883932ce407d85f10c121d5c36c874d0d921ad40e78f9b19820b5c78d842700f6072409c88e904ea077c4b2425d8c121d3438387271f1906ee3db8ee081b303640c6c01311b505465348f55150504ae216871f0541047639386c709c6173c1f340d9802617c402986090e9a1b2407d80d9092e022c08e815081b3036400980530be218243a680fb0d92349c08ec13904ea2a2a06cc2f300262d2c06c8ea10026014c2f886090e9a1c9c383812b17262d8c2b382e109060472095c0130256159c5d6412b8902036475080130be2063421b812a831b120406c80130be2063475085f114d23f5470b40d98026014c06c81bb055a2cc423f825c855b036424181bb0be218243a686c700260ab45c382bb885a0a82156c48300a6004c12ec4370afa17c430487570db21d3436386c905422e3c53941bb80262d2c2f886090e9a1b1c06c801303762e1c7978b92837717c40c6cc511759036600980d90a822dea06cc5f1002603645b18b1d16d61204095ca691faa1884770411d97263e341438a7a81b3125407e805300262d2c7c58f9705ae03642408b9e81b317c4304874d0e4e1c1c5d68f8d050e2a2a029cae3002717c40c686090ea6194408e801300a6398442d405381b22374009c01305b204ac0dd80130be209740098053025639b445e41bb80a6004c0c680d9023a04ac7368ba90be2187c0dd82ad0e5e3d9454c885317ba3a72156c18d023a04ac60041bb889e0aea095c11d0026014c24b80fb025606ec0a9412b80a606342f886090e9a036408e8ea117521b2430f83011a023d944e2411d81b217c40c686090eae1b643a686c70d92004c02986050afe0ab467c842b064e402407f80ef171e13b441582ef05ea093c1298537025604742fe841f1ca2291c194852b1c8a29aa215c2ad00260f0e07d8326855b004c02980d9031a0ab42f8857f1cda0f0c45e825d84ba235a1e1c5f10c121d5c36c874d0d92187c35183470ef21cba1a3c28710fd0aee30f852b0ee61cba156c0130be210ac0c640d9831a004c0298401055a33e415d83c310920ebc1a3884f137617c4304874b0d861d3430f84371eca036442343478be218243a686c90c3e157c1a38e510e5d0f0e00982ad0c0a307a06cc6c9051a09d466a815701b10aee0298013055a33e42bb85f1031a18243ab86d90e9a1b1c3648605183e10cc1e18327171e0ebc5238e510651036636485f1048a09d415d826501b23a2a219ccf90aee13fa217c64518610ab60c6801300a6187c2f882ad08660ebc4248e6d089e3b842ad855f16823b54217444f8be218243a686c90e96187c54c8e51048a0d1c1ee884e88670ab42198013075e063415685f10c121d34364861f089e119c6408f6508b1119e2f886050d4a0eac353445994f20d1c4d9444f80a63a8415683008867156c63f42ad80260ebc0298013031a10cc2bb85f10c121d5c36c874d0d9239b4351844f055a156c46b42ad8be218243a686c90eae1b642bb8e6d0d46187c3978bd70d4a0ab2227c61f0a563b842ad8b70886717c4215c6090e9a1b2424b808b00b203ec4ab815080b3156c02c418d9126063400982d9892e0a1607d8c1705b106360c68053002639b4142884915aa187c2f886091dc21d2c56c8abd07ba09144364285831a014c07d8285031a2b5402980131cda187c2f8842b11c62f744c0442b95aa3dca0c6c053002639b43028789031a402419380ff01de13b441582ef049e0bd421583af091e209c29b442b8be2181480984350c0e1d34363832915790c9e2bf8257064e177c765432981ce03fc077876d07d10c9e804825712da177c6a742f99ebe3c420c6c0530026063456c85f11cda097455e418d8026063430286411e89063602980130f12063456c85f10c121d342f286a50c3e39b4809855b0e1e0ab61d5886e831b39b455e40598c121d3439a84c91a722faa009c05300260164163818d055a2d1c30f85f109e10b1e07d82859ece06ee3088f5c831b004c029844b037618ec2258491094a130a02cc5f100b218243a686c900a606342be87570db22e3c009860503da21fa0c6c5f10c121d3439380530026187c53e828509b20634156872f0a562f5c72188ac855b29f4638418d8026014c53e85f100b218243a686c90e4e03ec693813904ea29bc16382ad03190b1e2f886090e9a1b2409c827514bd0ab67218fae850b026c00941eda01215f422580f301f6026c7918c491ece2a5c29b85e1010a1d447b684a51009016602c8892837712142528f3480b3014c0098fed01f63d9c042805901e625b441582c51eb90166029801300b217c4405874d03761c9c39684f50d4a2b620ddcfed1eba08a4025416585ba12f202cc01314fa014a009c0530c3e004c0b28059109206ec68588a10e5d06ee0dd843b0e121cbc23e88248377040c412847d0e5e2ce417c898280b3059400980530be23a840f680590c121d3436481bb055a06341428990855b26841a38a62837717c4304874d0d9210dc0dd898d050b0d1c803405982ca004c0298ea103da17c402c41ed9fe610dc3f682871875059600980530c3e05940f681d911421cbc2ad85590aba2ccc1428b2d162e0f0c21c8aea850b157421d843715d20f0c5f641ed82ca004c02985f10c121d343a987270e6207b414288b1114a10e4721889b1196) (q (ReplayFast.packedGroup 6 0x94c12482591ea203fc05880d90772073e2c282ef1fd61f9a058c465097218fc2db84bf016203347de41c9826a340c3e9418d84aa0384096418588d22c420b0c04904b105461f88bf881ef03dc46f827b0c7e11847e240f781ee237a095c27b04f2409207bc63904f63d2415940d984f63bac0994059856608f4158405381fa143a025c2bf101d00f655082e11561004e01e8013145500f6009886b007a014c025860503da0b1a029c053002621aa029c05908fa012c01e82030b42016407b848308fa012c01e8203084e117c07d81530c1a1d4c32886051fda12ec06c805300263be44a68e61140903de02c847d009600f4101842708be03ec0a9860d0ea619443028fed09760364029801313ca283c730894e81b30164029804b007a004c302863b07660364010885f116e20cc422860d0eae1b647a78afc81b30084576405980b2014c025861f002603640c280f712a6285a07bc013007a012c029805901b20ebc0c2861f1cde218c3f9886481b3218c43285ef02550166025803d0c3e004c302849101f6080c0a98fed084e117c01084bb12a62524676404b802600f402c80d910d60b1c7f6847d01f6054c04d8f5d0452012c1e340d9802621ac0098a2700b200f4009851501f6187c08086090e96095c12183dd142501761d4845680b3014c009805900ba289c01e80130bca284c28383a913f10176009805300ba016606c8059142503664f7828713bd01760b087891291016662c8a2705c2281a029c515007b0164029847d007a004c0c4828517a5016601e801300ba004c01e805300b2036450d80f708fe254463588f081ef253c63588ee81b3004c01e805300b2008c434884518d620ca011c1030045016602c805d9d9239b4081903f13e5016623e860d00b21d34081888d0e4e21a46a682d71f2d0166306874d0e6a1c9c3128bd31436132469c8d4c80af0c9c804905704a603fc25a4053807a004c30f860500a6062402c894900ba1dec3fa8a0d0bda3b842af805680bb004c01e805300b2252430f860519da157c4a98c1f108901660c48605064e039c07d80ef01fe20ac16b82f50ef618343a686c707d2218a029c0d900a6004c30f805902a2156c02e405980a6004c30f805881b3014c01e80130c3e39b4081903f13e60166676855b144d014e01e80131292014c0e480d902c23a4c2e4805913d60a1c4ee40d993ca0a1c4ec4053807a39b444680d8807b004c029803d14121ee4430403d81ee00f40098ec8807b004c02980f7031a187c3028ced0c1a15642ae8e6f0e9a28144fd86c70652095c5ca85df007a08bc79c82d51ed507264f4828713b50636009816100a6004c30282d5129103de07b80530026187c08185411cde1f8467640f780a6004c07b8541030903de00980fd01ee2522029c01300a628244308ea101fa28542f78f9b039e109c16b8e4d1965015e762895080a7187c009805700a633b4764801300a6187c02b8ced084e040c50b8f9105ae31620c2c34310bd014e029801302c3345c4f740d98026345c609862a80a7014c00980fb00ae187c6768ec919da109c75083ff05ae20d2029c01300a60a1c06c89d913b6277400589d682a32f6c50540d981f612547cb82d71d42004c0808beb144d014e4f1805313d501767648cec80af156c2ae8a0080a727a400589e51d42279c60984311f72393416e89e08027004c46d85f100ae014c30487570db201740a8862901b2004c302818482a3015c0b0805d002617c40a886090e9a1b240c685151151063623e80fb05e6063452c848314d105465538483111e347c55b405781b2004c029805702a23f944e689d10be218243a986510e0e17943818e611779015e02b83af02c1015e2f886090e0e036400985e503923f9402b8b470e061884545405782c218ec02b805c839317c402986090e9a1b1c364816100ba03640098605092203ec163818d029a124c09c842708be09d40108b4703920a2c76f8e9114d2173452c41c9932e26944d88c2d130d0636220849c82c3004c46d80130c0a017406c85f1147605440b086090ea61d5c32886d9031a307c49f89c9051a25947308a88831b1ee41504161959a11fc2408ab705fe2a9a0a8c0d9002628ec02e86050be2054430487570db205840c2cc1f19c505862f886090eae1b643a586c30e9a1b2468e872f1266091414682751cbe170c151826503ea06140e981bd1d461aba0a8c0d9002628ec02e86050be225ec67e8ee1166a159460f8ae080bb063402e85f100a618243a686c90026124407d814d027209d454180530be218243a686c901f60174248814d027209d47b3807b0d6a036400982ac80bb014c06c801302a2234c7f285f10c121d5c36c874b0d861d34364886710f6091414682751cbe170c132816101a6215c09d805d15fa1a545e8828e82a317c402986090eae1b643a686c901b2004c07d877702a22a0c57789bd051a09d472f82a30272074c770847d0299054606c801300a603ec2f886090e9a1b240a8849705b20724176847f14f60bce612827485db17c430487570db231dc49341c98026036402987770be20bb431181c885db18243a689251dc218846d5819711f50b6607d81510047125c60b82ed00463dda156c96503be23ea0e4c5f10c121d3479489cc82a31ddc2f886090e9a1c9c59c81c902a23b84150d0590906) (ReplayFast.packedGroup 6 0x237c644825701ba3b7407f8013057e03140c9cc71032a212414240c599d615bc2cc900d01b226dc2f180c50f7a140c8178192856729bc4ef8d5314ed0aae43a841f1aa62322144c85b051221fa142c1010331099e3108a5e8333099c77040dd8c06095c06e8199050a3b7468e88490566004c24d88ab0606251a142cedd04ae180c06e819905560a141a1829119de3d0c45589c110920c12142c84904ce0404073829111420a1477042ab90920aaa0cccedd0c06095c06e8293061a004c6778199172a03fc24e430d8c06095c2678ceb0bc633ac085c35b0b3103760858c7b0a1a0372182c30510b2088418642ab87f622ac15543fb839e14c41358293020218243a68f4f179a31c438741998476165c1c481991bd90e261fd88ea86072ce413587430e560c0c4e38389135112763fc8c088147028c056823f0d61115e2bd845709dd126e4cd8b431692247455581db14b911a60928424861b09ac73a830c88cf13543c6444f88ce2bf42274467909e21344288c2d10950fee4e78ae5139e0fea22cc0ef01fe00aa22bc7ab0a6d113e4408885110e30b4441424f8fea093c1778584886709246244431890211fc4c6442b920e2404482800b120509be3ce853704dd108e2f882451ff1107e42e828910890fee111897e861b2aec56b8ad115562b141e2842917c50c16186830487e3065c11643e79b3e06aa1eecaf316dd0ede0db8e7087130b843ba42e985d20fea1b9ce49056233aa1a1c26b15ae242c51f8abb0c420d0a142c28506e62f0c2b38d5086e7181c3a686c71d060dcc4d78583131d0dce2b4856b164d0c0e0cb83030b760e221a1c97f13da2b745628a3f048a17cc26387250b750c364908935126210a44954305927224c447e891d12560f143108be285a71dc42ad878e810f095c24b81a1010e054a127c57b0bbe1e5412740dd9f120b4c06e430389ce1af42638bb4860307040f542f194fe0a3451040f185e203c20cacee70329095612a80770a1a262401542ff8b8e08b2179c8d111790b1e13a82c71cbd0bb60ab80d302761a5c0fe42d98906298a16ac59109aa2e2a163c1b702723ea2159c0131765065659f856b13850316267819501890aae5e08cef1e862ecc4e98c6715cd0a8615582a085630c1461a42af8b8a3f5a156c3030969085e286821700ee0952155c289051628fa150c969050e25fa10bc5970a1a15242a380ad042d0a6e80d9016851f2dfc3d68b7a850b0a142b38569131907ae72381ea850b268c2b58b1884fb1cbc513427999de10e474c42678c4221fa0e1c5711e8e070c2a6423d8f4e06e43dd423799d615bc3de8df0846318bc30c42039c6e379440980be8343093c0d08202845b179c27242198ada164c2a642038bbe080c12742178b360952101c3731e8d07a63108a84839f073c2b285630ac2264a0e7c1cf137e15ac59d41cf8ace15a44cc4161983a1822046c27b011903262ba84f2817f07a40f88573017d0236064808c822f191412c81f10082108a046ccdd02c2085c13d808d0896045a0b0c21704f616dc0b08feb0462085c31f827b011a0ac422583b70269058610b863f04f60acc10b863f039e39a413d8253011a112411682370406086482b9009089605844a5818c843309ec29c8307043222ea0e7c27b039e085a11bc133042d080e2468202842f3fac10b822f84f6096412980ff1922093a10cc25318ba09241054217842e0ee20b0c1611235085e10b82370775085e31e827b0565080e0668f41077907b612b85df1b3105460a88c7c8393009c186408d99ba02320c6cda905350236697808c8257164470088970d4103de2c8861281b3062c10c8266818b33ac3de8f26811b03dc04640b18d42099c29a408d816218f406c856d053a09ec062818d01fe36a476e812b0b3207b40e482b3056217842ed85df04923fac7898465046e082c6f887e70eca023462e82c507d608f2062c27b01b202c476e8f930496092407f863d0ada1bdc15985ad1a0e0952058cda901b20a7413d8edd1f26092407f821701621664101820b18ba1ae43b28133060e03141f58f130479085e7c980ff1dba092412585db04f6036431c90251f8e374410b853319d61ef4766867c842f3e4c7e386391ba208bc106827b1dba176c81282490bbe036410b8f190a0a15347798554842f3e4c7e386391ba208bc76e82491b52085c13d85db204a177c6578518842b166c2a741c3842a070a12ac54f0aa201e4286422f84fa18e415941ed8c7a33d432187f6836707b46f48c29036636720f6cdb31872365a06cc27b019207b413d80d91b52094c2ed81c50c7a1bdc15981c9045e119211ecd8d1ace33147728c6c831b18f413d818d056108be2dc82a883db09ec06c863d0b7e0aca0eacd95194207546d641d3a0a609620e7c63f00b1036646d80d901ef09ec06440d9816209ec12982491ea203dc30282030416317435c80d9084e07b413781cf03a507b607b80b104f6096407f825304923d44302829d0406082c0f68c5d0d720c1c06283eb026636346628c6d1d623b946b3420384f616dc4a184651dd507b613d86050d7218fc0998e69091e033415540b184f603dc30280b11bdd073e13d825901fe094c12481ce83a720e40e9883283933bac0e482ae83a717c45a3861f10622ffa064cf5104b2010403380a9014e032414d89428163))) (q (q (ReplayFast.packedGroup 6 0x86412c886b0be218243ab86d911ba210c7a7874e84b308bc449421980b20eac117801300b20dd4700821904b23d1413884df0e5a307430487530e621d34364822f002601641398279058e29dc5438fe311fd09e613984df0e5a307430487530e6208bc56f822f121a3f8c563427380b2324419984df0e5a181429a8a19145208bc149831d1e9e38e210cc22f0026016442d83751c0215a446c83750912001416b87691e2e006c00c82190bba377a138c3750912400c1e88f0d1f0605b42b885af20620ec2137c4c709f5096631d8474815713542b8808906ea32448178f25038200ac05583ac845f016412c8489200608ba12ec0e71f25096602c83a90119022604482f70ed109561a388928467164411942539ea6004a02ccf5300b1093e2b382e104550166127811d0026181443585f10c121d343ab86c90db21e0402c887f0ae62e3a127c11d112508ae2f2825d0b8e17147fd41a3834608aa123c43b0ace3e3c16e82ae8157006405542378a460b52116cc970f1505060278270815702ac0a041b383661802106c075209107f60ab8f608267120c400411d99ba34bc106813317e236a47c980e7117a22b42b381fd05c23b2408e874d1015083606288d6831b17c45094133895a023413d8133045a117c106818d02aa05bc0b9813506a60d9c14a8e1f1c2a389c2508e2a845b09ec2db42038f6e0bfc77041fd80161e1c2f88a2283d70b8416e8afa83770b8427441b380ea01e423b4195832e0faa0c9cfa31ecd063e0428d14831303e462241259d3e0dfc2c08d768243125408bc10702a503ce2408fa481e3188447f40d99b4236dc0d78de0818b03140dd809b0c920314804809b03263ce4302819501e63c8c3dc857d1892004c21985e10f6a14dc06c860516a6124407d81531eea03c206cc605013603148048193032a312479180f31e7210cc3da8537049e004c29e81b70bc20a4c06c82d70f7215f4306874d045a1b243638ccb20b619047ba80f119ce0d8478a80e704a20fa478382be81e3020c04280ef8b2a095204dc0c5201203bc28d80f10bc2176c2ef824718463ce41588e7b022e0ab404d41178c0a023411b842704062d7421c842113f229340868422813703c412380c5201203bc611808d0a3617842ed818f0afa045c06280f101de402461185df1b323ce41588247011a004c092901908fa096404d8120824b15f42d485bd0cfa3e840f8412181de031480480f11846023428d8247183a181c3a686c70afa177c79c8e7b056217842ed818f040608b415d81251192108420d84a902421e940d941258c0a023412382930bb6090c2f0812508ca10942548f5f0f4a3d3c0c490471fea21aa0c4cd551aca06bc6ac409b818a026c07740f1818a03bc12b81fd04a607ac06280ef04ae07f428d86f301e23d4c0c48203087227e45868915149a195454d420394de2af45ba892d0caa284a0fec08d19ea0ed466f8f868313094c0c481eb84e6004a0c4c0c504a6095c675860d0e9a1b2436380f103120bbc1398599099e095c80480d9208a11620c4c0490afa31c40f58f53065206dc66540f199d601242be900903120c0407840ef818a40240778f390bbe1344269845904ad03be06280ef0377023413d879c81df03147a980130b32133c0dd851f01b215f4804860503fa09bc02480ef0bc2176c124824f12361ef428c902f0405045e1288117052603142a0857d0c1a1d3411686c718e20afc1948e9884df03bc0248d992012411422c87bd0592140c33e41fd818a15046cc81bb0a3e40d40fe423784f228ba0fec0c504b218343a686c92076366400980d9064e095c0dd851f0a8215f480481fd008e07bc0db887f1126397c435422d8eae1b643a686c911e623fc5c7890c83fb31c430687550e421d4c328874d0d8e1b2412582490bb6178416b81eb12361ef40db85191996160471283e30b92392c46481fd093211a420d41fd83fa2e846ba8b4e83fb3a7c57886c5166d06ee0628d990afa402430284570a6e09bc17e82eb04e625b40f584590382004a062c0c50c9203ec54a827b1fd6095c0098433032617842ed824b19d608dc02381998916054a0caccd30041064e2ef84d109a633fa062cf530189057e31d8e64818b3fac30280590af6031404682f504f64152062c86b108617c430487570db23d3c42d8afd11250166062805902be0a240ca884311ae064c6978c708327064c3108ee10b8e17c4116819712a9064e4ef896b0be2065c0dd415f82be11f44128c7082bf212443f8621032a3b842f8886a80b30314200819302be023476e827b0492092c61187b500b241520afcc71109221fc310819910d61884009853b0be209143048ee10e9a1d2c3ab86c90d861b64155842305020a0c131815f0d0e3b5c0fe8afd05090aae756828d050b15ac556419991e623b43974193818a040c1fa882481ef15b407b40c591be064c7c980e7018a066463882b30c420aac0ca8a16832706640c980c5833203142f08d2f0206212469d82850d4e04040ca8bf10c123b843a685cb0c421c9c542903914bd0a162f082e88333031412582490bbe0664046827b0f6a308c27980598c5a01620ccc0c5050a092c124801319d61ed4424810118e22d74303874d0eae1b1c36c81991e9e113c47642bf9a563682142c3731a5e004a062ca39018903760b38736818b) (ReplayFast.packedGroup 6 0x30c40338db9006602f403186590db60bf46e084891ffa400c6de846f06e2355c22c806d01a605fc0a0414781ae044c0668129186202f40a3830302920f0477483108607051c0338db9022604a4618803301ae03346508fef050a01fc334865d1b26370c81482d90a420eec7d384970735051e0a38dc31e3a0b62142c0cd06f60df46828cfb103e36f206bc11300ce36e40818465080204a408f8d6f1862349405e8033050a018c06b86591d8e3ffc12d80fb04322272142c2d90226040c6b7811f1a4a04a461880bd08ca100403380cd2052370c20885ab0b7e0eec1428dc11b8a36bc1d381fb1a86355c67480ff0419035e01980bd0802033403186590cb63b1c36e87390022035c17242c98a72370a089c10302262d4c6df411385920c0c08942c99b820b24181cfe90c6a0b6606683c0859318146df80671b7235bc25782c906061b4419a8dba8593019c6dc80cd095e0c0c6dd8f191b7a0ae41cf8e77186200cc1a080bd00c6196436d823d86da035e1bd83ba80cf0334024823d1b76019c06b8dbf0592370420182d88593035c0338113895605c440e40d782060c241c880cd00ce119462d83c080cf033403381290776019c200823d1b76114408f8d251ade0356618839519420e1c6de82c91b860e7415e80b70dd60dec5e28bc7062e0c9427b83731e3e056432c831b1d8e1b6c39c811306de035406b85f30996162c2ea43738a6e0cc62df8c0e862f30c405b802d06f60c5c3724067880208f46dd8dbf00ce30c41848395070e32841688dbc861303341dd4067809203340334185830a165c6e242d996060cfc16c423d8206015e02b804906e5015e02482c306121d8403b8e49066236b41978dc30a3a023402b8b05002608f21b9c2c315b50d5674781348667100419742f5823630c2179cdbb05723c646de42ed86a630c216cc06718610b4619f82c99c7a364a158c1d71b290a963a08d56850b0d5420a840f0e910a063428d4484c305640dcc1231a49033606680cb1b5e30c40dc80311b2909161a0833f1b72370c1308dba8373196c33380c7194203340dc42259f5a355a0e1c2fd023e34920dccdaf1e163652095d0471aad027e1428281013e09140dc8225054a1c5c110812b056224a2095c2a504b604ac0e1801305910ac637785771b9e0bca122c225054a096c09581c300261bbc179824518ca0b42112c281054a167c04f81cd0386096c095801305260a14112828d0e2e06e4168823b051309fc6f0428582563bd20e1c6ef0ae20a94095809f039a0bcc142837505023bd47bd82c705ea133c79386cd0b02070c32887fd186e403c2938fd0850b0a94377812b013e0dd41588e0105023bd414282c70d961c8c2dd828885630a0480782a50dde04ac04f86291dea08941468657058d0abe31a901c854b0ed41d64285973211fc5ba4281950211fc537424596ee11fc5cd421d81160dd42bf8f710aa217742eb81bf1baa0dcc05f409f813e04ae66e82f2813f0ed4095809f055e2c843148013141214ec2f886090e9a1d2c36486c305b20a342118e5f04ea170c17682a482570914095847f055e0ed450882b105e60a143148cef043a0f3a122c3c9050904ae157828507ae0ed400b82f30c520ac419983cf025608761228783205606dc10e865705010f5e17983c31ef50f3e536847f14fd0f267a982f30786005c7bd42af855e0a121dac64905e50aee09f83d71ba90abe15782bb0ddd0ec636b874e85770aec17943ad942611fc511409f9a1a027c55042d9875a0b6452943ad88fe1f2a157c635055e11f472942af85e63cdc1574373892e1e5c2394347817a3af21a1cf330b290c0e201833b1b221ba4388843e85e30ae41be8f9518e601fa13cc08d052509562288302849b18dc5c4422d8aca310a0e2c5f7034f14840e2418189223de2095c2f115a1041e02a8071073a19d201bc181006e06bc0d340f585162fba02ec3cb020e0174015834b01ea32a207bc0f70c920486138801281ef04ac13c85ff09aa3a2407b824d18f503de07b84d50bfe326207bc5ff09aa3a242c883c901ee135426e8121079d04ae26a82550d42164424a812b031608b212ac4df002e38042c886a10316148c2b6849502123eac75084671e2a176412a83fc8667284423f8a208653133c7e787f50af63f2a186c5e917a903f607e8f66860b03f46d843038bf2186a180c50506690bfe20c80de85fb3b1c37184090746368c0f340a78166029a11fc23f044e088c4b8423f934e088455c40a7814e08fa0e4c6371cd1006600c81c885f736ec1d18dc0847b08f441042f78afa2f9217ac4cf1ee10bae29180f685d315cc1bb8fca85ab179c40442d196f211fc5ce42c9926a11fc49542bb8f0640ac10487e88567118c0464107820e0bec70842b1957611fc56842af88621f3c4d041eb83d63182156cba309022d42155cd51100d0a266898936850b26ec23f89aa81ef380478c80f682430214090427985a238020d0c2df05ba2a7204fc483156101761fc87ee802f086402e8017092e3d04815405d843209c400984970d6e027a00bc2190f1209e410c80171d42017200bc27104f208640098017013f027c0d08c4884f309c400985710432181452542738f0640ac0df87e88367122c65b81b284e3337410c42598aee18f473942559c320c2c40a422f8ad20fc210cc22f04aa)) (q (ReplayFast.packedGroup 6 0x334018806707523e1c650865f0d3e010469284ad1ade37cc7b18d568083043402b8c31008200e46dd80cd1bad015e01680d2808b00cc7774039802200c403380cd0072015c6508045180a027469280db075e20ac0e483a90591027601c8067005a36fc0088db90676101c04e83a916050276016810d007203340188057194230142bf831300ce39fc20e4057807200b46df80111b720cec18980670752015c69284071606129420e40578072019c1d4801100f60ebc247802d1b7e36e419d811b00ae30c46de839b016e0e742b8832109ee061201cc02d1b7e00446dc8031019a3e1c65080391b7a0274692811b038e30c204ec0391b7a03340188f87194200446dc837d005a36fc19d84071df500e606680311f0e3284189802d1b7e019c25680571a4a101c01c82fb1ade0274052c46f1aad02768108df280af00b46df80111b720cec08d8c311b2619643718d911b8211bc0704039806200b46df80111b720cec03384ad080e3cc4374871100b210fa008c067090a00b46df803100ce12b401c8dbb1c6e328402b8dbd013a00446188d9305a2197c20184070d3e370469281711ade37cc1124011813a00e46dd80571b7a0e740188e37194200b46df8067095a046c6928d6f0172004204ec0391b7600b46df833f00fd015e01c8dbb005a36fc14a8c31067e0a5461882c5070e08a40188e37194200e46dd80491b26197c34f871100ae0f6469e810b061d015e0168dbf00ce12b421e84031b8211bc04e8d56807300b403382770692112402b83ed00720ebc1fb82c880730d240248067019a3b0405283bc805b035401c802d1b720fcc02b402d80ce04a461880d7194200b405b84b91b82039c1788dbc81cf019c06a803908963c6206bc0cd00ce00c4602819d1f0d035601c8dbb00ce00c409484b91ade370406b8db9023e112c2308d250812035402c88c681af019c6b784b91b8204a461880bd1b760cf401980630386196201cc45f00cd00c60188db9007232846b781451aae055c0338491095a033406b8c31006602f40bc869d0cba018c6e1833906823c746df83bd07320aa206bc03919420514033849101ae0e341cc8e7f08ed035e01c8ca1008a019c0668091022a033406b83bc806300e46508d6f028a355c0ab804500ce03341ca8113006201fe14a8c30806336ec25680bd02f21a7432e8d950d7e00c419f8daf1b7e1a3415440398222355c6b780e7186200e46dc804900ce1244066807f1b7e0fcc1ac84c105520e4c1839011077901fe03a80b7095a033403f81131b760cfc6c9865b0cbe199c34f81791b0e056c6e08db7179e1e846d68df91b5d044e1a4827708923b0401083bc80ff00b405b837b072601fc73f866b1b821a7c6c3411180f6019c248881680230564378840700221a62073c0391b720334094835d02360d52025cdc503f636ba01cc039017235ba01cc067009636fc0738d25025200e416b84ad186235bc0ac86f10cda1a7434d865d0cce364c03f90291b860dec3af82b11b5d039e089804b81ce349402582f501c3355c03384ad0682364c32f869f013b37cc6b7404b81ce34946b7804b1b760cec04e837d1b7a046c6188f9908de370204ec03901020bd2025cd6f00ea039c69280db0072019c256809d06f601fc335869f02f205740ad8dc11b6e106417f80e104da03e46298f5708da012a04ecd6f00ea00e403384ad019a044403f86650cd61b6c34f8179013a05740ad8dc11b6e11bc5e787a31b7a409c73c411186fa05246de40e7884e039c20084071b76019c01c84ad025601fc088866a825704341be8dbd0a9604d2073c067084e2d9c01c81470dd219ac073807f1b760dec1be8dbd0256052646a8067019a11bc6e08d6f05223e6417683bc828f019c25681118d3e1bc46b740e7856e0cec01c84ad06460c7c6c784f7013a0e946de8dc51ade19b40e68de71b5e07441a68dac8103364c05b8f4a80cf03ec07380cd00ce0e347c3406780ce020461880d786ce370a040cca101ae36e403383391b860d446dd82b7010202dc02f80cd1b2a303c2df83bf06f63a9c0cb90648103019c6e183391942364c330864d0cb6199c0668d9502220efc1bd80808223167c2df85ab1b5e37140fd8ece81033a9c04081cd03aa328c6d740e781ce0444089c11f1b7d04466e180e7023630c406b8db91b7a0ae4033833906a236ec1ce81131942364c1be8110822736f403383511b760e7406b8db9019a039c08d8c310066013c038833900e6044c0a28d6f1aae02f47778f9902ae19646e0867102e205060f980b4822736f403383511b760e7406b8db9019a039c08d8c3100660ae419c8f871ade0dec77781118cb21b6c1b640e79b7a035c6dc8067067234946e1836306a20d9c6df8dbb1862101c0198d8f0dda198c7778d6e81af019c1ad8dc280231b8c763831f00220442069c05f0269019e6b781130252035c033814701ce034c81482d91b861484228833481cf019c6dc80cd06f63e1c1428ca081a7044c0a3811f1a4a035c2288b03112a019c6dc840101a60adc17940d38206044c20080ff025230c40338db9006602f4031865b0dba196436d8147084e027c07382e3078a0f94382870b01a636ec78c8dbd0282355c1068f951b7610042138dc108163f0423685eb0a16140426b41418db63b1c75f8f950bea102a069c1130252) (ReplayFast.packedGroup 6 0x4dc0088ce1007236fc0208db907c237040198dbd019a01f46e280bb0f46328403a837d068a03446ab407d802233840208db9007637040b980cd0f5e36b40198dbd040201f43d0807500e6355c0a58ca10ed60df437c407d806636f46d685431b72004467080cd1b5e370c1b38d9503063f0c25b86b319421bec488837b077602541de404180fe37040b980cd0f5e36b401c8dbf006636f4038801119c202f4020833f048a36ec6e282771b16080420086c11a49010605e801119c200bc6e08173019a1ebc777865b0cce010465081d500f9010632d8eb30cb21aac0088ce1005e05cc06687af1b5a00cc6de80730ec61e8c0e68dc513e2003c07440398082370407380331b7a00e46dd839d00aa01c40088ce1019a12e41dd83c106f6027481482611b8616fc2d58daf1b8a03040fd86730cce16343228ca0813b370407384b9019a0eec1e083911e3a370a020cdc101ce004467080cd00820274618802f017a018c32d866709720eec1bd839501a9027602080e7019a3a3a020c0e70082020605c80bd085e3282020c0331b7a00e46dd839d057a039c6dc84b900821a6c343865b0022338401d805500e203340318c3104c219cc0f981231a4a033c087808100e62be40d28db6810300446708db9007600cc6de80391b760e7415e80e70972010432d8063186201e609180151941010637a80331b7a033411e40398022033420884b9069e0eec1e0832f1f8212247f88465006b14841574033806600d41a7809d1c46370201ac079194235bc0088ce1006a36e401d803300720dec0208c312052020204ecd6f02ba01e4650801119c202e401980cd069e04ac20084170226349434382810cce12b406b83ba8137048c6184079871a01e204ac315022a030a03ccd6f0066033401c834f0d763c62021c1e708121a3c3768f30806b00cc06d8ca10086046c0854033806636e46b7801119c236fc01a8d5701a23b4434080d2806700cc06d8ca0806b11c40198ca108de37041c68dbf006a27d418a8e371ade30c47cc8db8806b03340198ca1071a207c01a8315027500d60198ca108de37041c68dbf00f232dc6b7815d006a0de409d853b03e600fc061802b039a06fc0bf84dd1b5a06f465280b6806b12bc0088ce1056a0b141658db91b760f8419d8403012900ce6b780351b8202946b7801119c203440ab80d30d0200cc04d40358276004467080351b7e033405c815d095e3cac0bc837b013a1a746dc86e71b2236ec1a982cb077a0eec836815e82930d3c1a9813a828f00446708169054a35ba09dc011026d04ae1658ef11b8504a671e80628223044419c807b03aa36540eb8daf041207340468bae822336540eb8daf0022338401a81111b860d6c2df8361077230c41bd8080822336540eb8daf00f60754066811104120734046823882230d741d98110823f0e441dd848d060d04460e6807b019a044465181d482370d2c78c41138022338420084171c823492088cc311b2a36bc607824081b703341c78f6b00f20b146b9404386b20b14200801119c2042c06d8e23082e3704692816719ee1a1c34586670cbe364c61880431ade1114323858c82170e1c01c8d6e81b70ce47d38f19002203341c38f010776146c2208306802b00446708035019a349406781590122100406d868101d60f64085837b0b1a005433284ad08521b6c6df836508ca3ff46dd8e77065e0cd431a801d0cee4072085cd2501b61a0404881590022338406780e11b720df476880151b7e12b41b2830881c31004692801104ee04c46dd8d851ad5036e0088ce101720334334869d0b1a1bc41bd837d095a3c846dc40918022338406780351da63512020c37b002233841c3838d01ae36e465086690cce01ac05c86890122355c02081230a9634942008d448123004467080d103f901062378dbb00aa004467080cd1b820bec0ae802d0ce633dc0f98d2502d2207a01ccdbb019a00e406d8c3106ca36141de83bb1b820104650803f0122045418a40db817a036c32f869f019a03841dd80e786c6370a070c4ad097205e40ae8dc081b702f40088ce1005e017c066806100c60ce41de83311b8500e60088ce11aae03440ab8033007230c405e801119c2355c0ab80cd02f212b41dd83390e8100e66ab8011019a0d946c283bb1b8212fc01c8ca1007e0534047409b802233840688dbf01363b44618809d1b71035e0088ce106f60e3406ac58d1941034e0088ce101a2055c34a813a816f083c10d8daf00ce36da04ec2c500860d740c3409b8022338404d80bd1b0e19fc6e08db91b1636ec19f874081370044213813080cf03047814041895a01046b740579f863652020c06b074601540088ce1019a057405c8ebd02f207cc34e881f0d1205a4692840919ed00e60088ce1095a03440b18d6f1be600ce34d8693027500c66c88c3f1da100b62018409037236fa008c031008234940088db9005a36fc08d8c31068201146b74031807236ec0208d25002236e40168dbf00ce12b432f871100ae00cc1978401023630c41a0843f0062019c01c8dbb065e112402c83af01360b22019c0570cb61b7401c8dbb008234940088db9005a36fc01880cd056a0b3c16582cd1b7a046c6188dc300663e1c0e38ca0806700446dc80411a4a019c016811b186200cc6df834106f60ebc17284df1d020b242ed824c80af)))) (q (q (ReplayFast.packedGroup 6 0x36f4001839f02ba01c4618804f017a03b433a4025802a00cc6de864500f100560198dbd00e2001c6dc8003073e05740078dbf008a30c40088ce107c212bc017870d002a0ce4012843c802b36fc0088ce1006636f400180071b7200546ab8071073e0574007804518620ae4066803f0062127c38a86f506da0dec1be802c806312640198401080636ec19782cd19b500be0198dbd00e2001c6dc8003073e0574007804518620ae406686db0e260db424f837b06fa0094016c3bb077a0254650401581a23b4412f8d88801f000c06680150802003c6188025004e37ac6dd4027805a000a012c35306ca36ec2018dbe801f0054001800f029236ec20180e71b7d003e02f80150802001c01980cd004a40a46e18335001e141476d85091b8a3c144898207040236dc6b88dac804b001c02f8015080207cc0088db9000603340138dbb065e009405a81470259009e0088ce10076024c031865903e600cc6de839f06420bf427b8d25005e36bc01385b30b35009e6e285891b86003c58840158126004467080071b7200ec0198dbd002a34940138c31006204ec01c8dbb205204a201cc1f3019a105c1978335004a3cf46e18db70a0a081c6e24031802233840038db9007600cc6de8003073e0ce403186590cbe1b8c3888f311b760d3c6df84af1f91009e0198dbd000e36e415c800300223384013833906a60d946dd8e3f1b7d009e00a8d250022338401880d1004e355a018c0151a4a00bc6d78d950132024c0038db9000605740198dbd006236b410081831b8a192c6fe869f095a05e2018c0151a4a00bc6d781f3000e36e4001801119c201dc01c8dc5040e36dc0b7873b1b7600c40918dbe807300cc6de8003073e204c6fe8169095a371c6ab402f819a07e40fa81fb1b6e36b46e280771e5900560038db9002233840018d45002a30c40488ca10c8a004467080cf006636f41cf833906a6010c6dd40158d16197c344869d012607cc0088ce1000e36e401d800302ba033403180610672370c00783c1095a05f414e821f1dda36ba007c5bf0b56012a003c011000e0a540964007852a30c40078d5700ea05a400a80071b7d005602780331b7a000c1cf815d00e203342578141068d001e00382951862370c0078d57017a013c19c80331b7a000c1cf815d00e200546dd802f063a009c1a386730cf212b437a87191ffa0dec1dc859f0b56163c6e2402f852a003c6ab8027006636f414a8c31017a013c001839f02ba01c433d871b0945009e0b48075019a050200ac41704ed003e61880bd0022338402780331b7a000c1cf815d00e21f946c48ec30d22028434c81f302ee0a7410f8daf1dda3172003c0071b7e009c6ab8075001e05a404d80331b7a000c0088ce1019a013c01780bd00c619640a08efc801f000c0088ce11a4a0054618802f017a018c32c8ec705fa003a00ac0071b7e0d640198dbd002a328471b839501c22c0c222844b08a20d7c01083b8804f001c6df80030022338406887411b1230c434a8689024634940f3800f9a8a36ec2008276800f000c0ae801119c212bc03f802f1dde3b641c54003806636f40088ce11b8200e4003839d074236ec6e2800f004e30c40178eef0cb23b1c0018db906923d6c1618d2506663512001cdc1007200cc6de8007073a36ec1d08dc5001e36fc0088ce1004e30c40178eef0cb61b7432c86ab019a0f8415c82e306fa0dac650874100e6355c0b68003102636b402b8dae804f370401c80331b7a001c1ce8dbb06a600fc0b88419065e009c7a98118807f0044098400f80220ce46e18301083204c2003c0071b8a00e46df800f048a30c401f82951b7100fe0038dc5007236fc007824518620ce46e0833b1b76370c03e83011942100420c80911a49003e0038dc5008236dc0ad80391b7e37040198dbd00e2004467080cd007e30c401780bd1dde003c32d865f03f207fc333869f1b5e000c033816d1942355c0f0867f0ec636e201fc0071b8a01046db80391b82004406680a500a200fc0ff809d0005014601c8dc100aa36ec0288d25083236fc0088ce11b160d4c1978db9209a0f843ee40a59b8200e400880b9018232846d78073102602760b88130807f001c6e280411b6e056c0198dbd00e219cc33386710d3200fc033c15b002233843ad806702ee07346d7829d1bcd003e02780a4800f003c650801119c202e40038db9008236dc103815b007237040198dbd00e204c46c58dbb00aa19cc33381110eb5003e0038db91b82033404e83390ec60e54007409d808236dc103815b006636f4038801119c20274618804f005e02f4052c73f1ddd02760038db91b8203343b1839506ba003e7a68e7f0775001e0208db7040e056c01c8dbf006636f4038801119c20b5c1f080451862003c00380551b760274650807d014a0dec18a83ff06a61f72052c0331b7a0ae40088ce100760b8c370868301d502761be8344801f00cc6de8071007236fc0208db702b6081c0228c3100223384007807d194202e41be8e3b0ce501f619c8644801f00cc6de8071007236fc0208db702b6081c0228c31001e02e401fcca10632370a007c0331b7a01c40ad8207008a30c415c801119c20f8401d86750ce63dbc34086df1dae1a64171837b06fa328401f80c3039a019c7688daf001e3f744f88dac808b013c1a080bd0e7e0112020c0390022) (q (ReplayFast.packedGroup 6 0x5ec64d407d88da084c38e85fb017d01de248814f00c311bc6a5401d8082330c07d801d00c20e647b3406188c2330c2ab8dcb00c201dc03e80c3092207dc36880931d5633c203ec0fb1ecd01de03b8306803b0ea407d849102a601a47d1801d04fe35ca03bc63709d609fc03ace550c2d0186035806f1d221f0c3cf89150fbe1f6c145822103ba0c32020c82d007b0acc7e340258af63f44525400b89be181410c802500161254020856707961d1416b86a7007a120421d80610c1900f6138812100ea002c10c81d907961d14020856705ae00142b98c11150218243a687570d921b6401e8acb171e287201ec60504e2048403a800b0432125401e805a80eb01042b3806704e20864005802500ea25d44a889850be20b7430480050ea626d432880f71372169c113807680eb010403382190016009403a8ea1020101d610c898b0902159c24a82dd0c1201863a686ff070a01ec5d5404180ce005c4ce802509be18143538219001612540208085022d010610c8025001609c400b84df03b2048480283cb0e8a010421d8e19061615cc3de850d0a9a154c2c081b700c209bc556807514ae39c450140758016086424a812100b609c4302803c80c32a7c5288e7113f90106005801703b2304430487530e622c944ff80411fc62462020c2710432048400580170c0a125402d8b2f007b03dc320400b802e002c59b801700162da40128c69013e137c2b380610e59002e020800b004a005c578804105be10dc306874d007a1d5c36c809f0fc61b242ab801700ce26741ef8a06808300f4012801700ce010457489fb00ea293c32a891680eb10ec00b89fb0c161d5c36c874b0d861d3436485f1024214ec58d8075163e027452740758d420edc52740418082009426f872c808300f404f8075048d00f604f8025002e048413880670c0a10d401e807d153a25c44f28a910ace05942b985f1000a181c55a874d0ea61bfc020837f0f0a2ae203ec01704e2002c556403d804a09c43028435013e005c550803d16d2159c3f1402580fa0284012801704e22ab4138808715790096138802500fa005c10c8a9f1f722afc0058aae80fb01f4050cfb9043102761438e5f0b86174c39440878bde3cbc216871e80fb009403a809f002e179408086090e9a1b1c03e82ab010e18846768a0716462cac71283c509c1021e00b8a5e80fb159c1158ee105c2350203ac017050e02747e64025804a01d403e80871446002c5094087810e0a1c04eca6f00162a02043c5f1013e159c0438d411dc1021e04f824e80fb2f2c10c407584323a84012827101622b4a012c271002e2ab410c8bcb00fa048429d801700ce027c0438c1d140e2c8c5a2843717921d343a587550eae1b0c39086d914be1b243108287051a170c6ff8e5f00ea00940d182a2810f005c033899d0c0a09c409082370c8204842b9905b043101f600b8b3680cf019c039cf53002d019e039807d00ce01cc2b481cd010e0b5c04e874d0e4e138c80f85cb123e0b5408e89d4813b183430484271d5219240804087983601ca033c08700e615a459b8b9901ee2e8449b81970446019c5838bcb171a17bc625408780e622646014073807207344ea8039010e07347a982190242005c0508073013a1644350818b1892176c1758b3c810f3d4c04f8569039a137c10c8121016e15b405280b9014216443508f331892062c1e98105010e08ac0ca8202817309c4302828b086a027c2b481cd09be005c35381a10fc63fca05bc271013a005c039828b15a609c455680b180162af2039c09f0ad2080c0cb8eb5126e01cc48f40a5824208dc050c271013e15a400b80a1040609c400b80a1183a027c2b4819701e23b82050c56909be0a2c0508bd1032e10aa050cacb156a002c552409d84e2027c2b481cd128a065c00b82030516398c567800b1551026e7a982188133131c117409585a62eec1e189ca81273c740a840918a7214d42c880b0811f0ea402c40818c923374009407f80ae0e5407e407d98c6086203cc9151622088c62640779866239a03ac5e70ecd01ce2f280f30b8a312a033c56105ba1cf2031c4551b95018621c87e280bf096c00b4057892a0c12023c0471f450156324849280a3135410b404f84fe3f12025c649002d010e14982888083158c32887010e5640e416e84c5024900fe70e904280773ee402c40399b5209c2019c57502bd00c62938a64805f1344279402d818a2c4a013c23518a900960ba8d0e802b158400a8f53144d00562b0825b002a3abc012856115b217c430387570db21584313874f127500962b08516802b158400a85f10c4a2dc45c883c504ba194a00ac7c907522f0a008c6351fd1003e1f38002800f123c2488058800735bc001815d006636f40088ce1000e36e401d800f002a009419c8365069e30c46dd80bd00c619740834025804a0f6400a800f006636f40038db905720044670803b00060e7c0ae8031194200bc6dd8081020e00b4373865d0dea0db416d80631b1e009c618402f806636f41cf801119c203340178401082e044c692868701ba1bd4256823c80630ae41be858d18e60db2017c32f003a00c401c8397005d00e601883bb077a3344047403187323d347d1402f855218cc1e0863508c900b600780331b7a000c1cf815d00e201540408672804b0094007801119c2001c6dc803b0066) (ReplayFast.packedGroup 6 0x1b640148fb9039e13a403e809705c20a6c02780530545025e7f9823f05462af203ec25b1d320b8477f402989be17c402f825b00a209c40058219024218243a687270d921d2c36187570db2001c2b9807d04b60a4c6248243005236846d2826504a2043422f8367025d00a612d8e990052159c0dd40078be2096c1388219001612440908f790c121d5c36c874b0d861d3436386c90e4e017c0cb8fb9012e15cc0038e9900523cbc7db8e95088e3ada014ca5f171e2ab2003c4911ef2028c2b9825b1892177c12185f10c121d2c361829304c609940cd81af021a001c6f082bf014e34242ce400789223de40518c4904960924128845f1b92349c00380290055025e12d8c4904860a4c11d8ead04c6066c0d881af01b2311c12880c31ecd021e2b085f11a7d01f62298dca8027027412d8013010e028477b825b0026021c14685f1012e01f44ce84831355025e12d80130a7a025c0db8792814317c41638d6d0d95021e537848314be005c1ba8a850652021a04ec5f10c121d5c36c825b002e025e31480970906247c2e98a5e812f24b42e98a6e81271bfc2f2870f0702099a048c2270761023e7a98086811706343044087818a0142029c221044e2662028c605011a01e410c800b010e014429c801700a60c1c0458e1501f63d9c6c6864518da369c624824904d238d4610829f1b9a082c6fb408b83d60072043c0790016086468f801d00f2023455e8439010a005c3c38aac810b17c44f7405380f2002c10c80fd00ae014c3b1407d8daa36d203cc079011a01f403b849502123a8408086090e9a1b245138957029901f60468ad880f3023456c808d144e01e475785f10c121d5c36c89c315fa24ea03cc08d002601dc07d8a271d5e0a4c7df830716e2181400e8439167e0b6c71a8091076e2a1203bc06f144d01d6081903e80e3086456c406f84b6086456c825b043201bc49d8655150901be2f8825b043218243ab86d900de2f5c75782a280df17c412d82190c121d34364801312762e9c1138bb10d4206dc72f8a848013067c004404397860f72016c48b0afe022c1b882e70735007600e802d008618dc13f84610c3217dc58640439ea6023454d806f005a17dc0d3807100862c2c2f3891513f22c4411385611c622932021c06f00860844016407180ea027a037c01d1619018e2f3856901e9007627b8f53122a27e40cf8f53003a00b2021c915008600b43188e531622023403182271535018e021857d011a3d4c517802d0c62394c5888b0b0bce15fc2ab807115e229341438e2f00de120c44f806315f501c60468a9a8087010c0468a9b131615b4587891500e22c2c526802d03b607145864075803e00b2021c08d008501c60468631005a302c021c23b00f23d4c046802d145e010a037ce9115e203cc583402d805a2c4c7a9872c80d70184035405b8922016a036c947032e2eca035cd4903da13bc2688458809309fc02440699ea60582030c5bf00c2149c29480211c6e339a030c0c909a20bdc80484590f2101467a981210ada3d4c6688218800f001c032808f0312063a022cc83172e019c4dd400180020112027cad918ae2af2024c6350a4e01d2020c63517b1007e13f8dd2803b09fc007400984f6003a000cf53000200243a6880b0f61002600e87bf0d92007c036827500110076020801d0fe2013c03483750092014479281c100c217841ea80ff04ad01861ba84891baa377c16080e504ad01462ee85df0582095a024c489009e15cc319801f053a022c10e85b104e5007600e881b0d6a007c03587a903be1e62020c00100821bfc02487fa809f000400f829d04a50126038806b0ace0e0a00fc7d7003e00041388041818a206a00fcda90fad00760628000801b18dc230804e800300043bf400998c61ec2000c82d0082007400086490f7e1ea43eb89d500da1ec41468de30d921b4c57e8798800301f400083c300e201bc04f80090fae1efc40d8823050e1cca004c48b1ca609ca000c48b00ee053c0388811001201dc035813d00de32b414b8cbd193620442458e530fae0a7c09f807700e201ac0378009195a32e465881e320b6183c000808500c100262458e5308de021c030400187a2122c0a9807100d601bc6568473197232c40c8812704122f7c0e5807100d6326c034806f195a07042b98001003e136c19682e88003100400680090002025c034807100d60124028802b1f960b0c27b8cc7064a1ba4376868b0cc61ce46458413199a0cfc7774085810a32ac043c0770ae6122c0a980f9036607040f7408580d201dc2458e53010a03e40cc40858ae604fc09e8051005200ac0f881c109ba34241a18214805315cc09f8051027a00a407782e880fb0f2c22d407780ee15e46e7407780fa022c2458d9b1fce3442030c7f11052208c038806b1efe1bf436786ad0ac601b403785450f7e1f5c2e88cc8803b0104036807100de0074661806103ca01dc6af807d828a333a03bcddd0c6e396446a8cc303ca12447298e2100da01bc4fb8d4b08d611bc60684a7094a351c68c8d5d00de01b46ad83c70c2a11743ac85971ac2358c203828f0ffe1fac40183e107b604ca030c077191e0184825407788c218dc24884c300d601c403b83cd1986327c0f18cb1039a01f465e83cd02da01ac03884ad010a329c64d817b088606d40658bde810b12b4038806b035e))) (q (q (ReplayFast.packedGroup 6 0x6408f8387028611da008c005000e02cc2138017026a0044297401b800a00340048a951af602cc056804108c6149470480211f3e0f4400d862f026e0be407f8479125e0dc456d402181660034004800f1c1612bc5c68405080634cc70280df01c6376c23d401b800a01947428254802f02a400483c0802b0a4c009c03d00090036002803d1ea62a547a7400b928224f2004c00d0009001e00380cb03a5001e13f8005802e001c3dc8017000e005400d8f530212004c0158059000e121c004801b000a179c01680290ace002a00dc0170046001a00ac0171a3e001a004c0090071004e0048066801f02cc255400999ba005a003c01719ba005c324802b007200a40048007013e0a1c028801b01f6349c09c82750d921b4c15180150906003c0378012800f014400d848b01f60a1c003800b0bd2003c048801280170a1c612806880131e2400d8053001200ec03889590e2e016c00581b709aa3c9200dc02b1ea6005c00d802104d6045401c809f000e122c02a82870e8e1ab407d814d027209d401440218af2013a00dc0390042015c00d848f006618ec13580090076017c1108055000e3eac012804b1cd5006e004802f008e00e404f8007003600ec2f4806701e900be010802f06ea3802017c03b0012027c010805700b600bc0028055013100be7e88016804b399c04f4021802e00ec01680090036120c01080050072015401f8062804301142ba80210062308c3ea4007800e00942b58008804b00940164007804a001c0168043005d013e022806a8087159c2ae8005001601842cc4025804a1e2400b4025804a00142b48008804b005c1e1802504b201ca012c0070086009402e83ab00d9010e019802e800f158c0168557009e15840028559001601d4021800680eb167c0394007864e001c22c4043899e0bdc0e081ef071e154a01fc64900a1005601f8043044e0052039c0090aca00ba00ec33d003901c61438ea480df0a1c2e9406d80920082034c6211fc1019e7a98050800b00145d9405f800a01b202ec0050129016e0028bb880b300141564057800a0a8202ac0051e85014e002838880a30014677404f800a2062025c00519ad011e0028c2e808b00144174043800a2aaa01fc005169900ee002894680730014573402f800a2f02016c00516a100ae0028a8c80530014516401b800a2e0200bc00511bd0056002891c80270014495400f800a2df2005c005177d002600289d2800f15ec177802e800b0314003800500162e9c5e4874b0d862a140048649144e067c7ef800f04f63aba004cf53018a002c0038005144e2e9c004806e8017004c02c80c5000a3d4c03c800b088e031400a8013000a3d4c03c800b08be0152005c0c5002a004c00580051ea601e400b8237039e047402c81e91f72027c640827c802f004c06280051ea601e401d80c5000a004c7a986050086027c48780790016016400b86a10b22148c0c58b3d1891005e009811d002a031400281cf03d20a9a009c015018a00147a980790016001c30280750036005c0218ba50ea619441ba8f050b023804009401b818a00147a980790752005406280051ea601e403a801b000a011200dc00b0ae200542fe80c5000a3d4c03c832b0c26160411b8007174a1d4c3288012802b03140028f5300f2002c00d802900ea3c3c04f8015144e2e5c5b8880b086e1d5439084b309323eca00ac0c5000a002c7a98079003608cc01480751e1e18140218ba50ea619445d88015007d00a608e801b8016396c06280051ea601e426a801b1e4a022401480aa803703147a980051d5e002c00d85810b22001c0028bb1150a2b6481982870b45006e06280051ea6002c72d857300f2135400384dd0a5a15340db81bf03160ddc01585d90bd617f400d8513005a0ecc01c806f00ba2f0c6fa8a8480730014513402d9ea6031401585d9000a01dc00584d50ae615341bb852d037e137472d86050059006e0028eaf00f2181429186090eae1b6400d802d8916416c3208f75016a020c584402b801613547a9852d0316031400280790a220d4428c401b800a01bc0388bd70e9e2892009c9c3045a2ec2005c0c50102001446b4007800a031449d4005800a0f2c00284df003601445fa8218800b002c0398f5304e200144f18007120100160058f53000a04842b98073140e17c4304874d0eae1b24206400b9ea608640028121001609c401680130906093c143808500561822009c02d1ea609c455e82870c42159c10c8005001604542f2808b0e9a1c3c509801316fd00b67a98219000a002c08a8271005a2af44ec8a6b010e23e2016cf5304320014090800b005618242f889de805703ec02d8f1500f6120c1708567190900a601681c1057600aa00bc3a9011d001601c801b0052011c03380170009011e02384ad1ea6002a023c09b005226ec02580048053026c32481210302002a002c09b000a006e324809a800b137c0288605008e1244002845f005203ec02a823b02a6053403d80c30272064c7ae844700360da403485310356095c3a68c2b04861b240498c21050623da023c4df0096155c66881ce8053015c07e807f008d00167a982190016005c04780290c4e117c02a894905363fcc00382e1088e238400289088053023c03a803a800f137c12d85f100be014413881210016086400384911ef218243a687570e4e) (ReplayFast.packedGroup 4 0x23400487e90782031c0068cb51bc200dc6d04007801e06b40018279001a001c04680011c1a3bb4013893c8003003c00684f7035a000c000827900160cd40088d788017000413c8007001e13dc0d68003001a005c7078d791f4e383400c85330cfa0afc00540199f76001200bc00509ee3eec2cd4011801a13dc2d28e0c800300140008e9b0526001427b80010022317c00781ad000600341a88d7880230014226800f0b35000600284f7001e006430e859b0032005c00784f7035a000c00680090022376c00d8e970956383c7048e071cfa05546bd82050742380c0008e0d06ae315200dc00509ee005c00c80111bb6006c06f847b08ee1764118401b802e006400884f7001a006c7048d33080a382a00dc005001e376c7e38299066e05ac166847a802300147e3800f09ee06b4001800d001235e40268e970021005e00284f7002e118c002800f0c3a166a00bc017001e13dc0d68003001a002474b8d7906a2383200bc009002e00645c6801b003a0d44715401d895e0d44713401b86a2360200cc4630009005e002800f09ee06b400180091c5a2e342318003015e12bc6bf84f91b05004600180af1c5a101469b400f802a001454a801f016602a40068009003600447048451001e0f04002800d000e315402481c5066a381400e8e03060e)) (q (ReplayFast.packedGroup 1 0x9fc7a880150002003c0068007035a000c0098a95108203641f782be800700140208002800f00142928003801e06a400382790002003c0028003006a) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25932 : (runProg 6 (evenMask 217) (s25932,get4 s25932 0) p25932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h103 h104 h109 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25932 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4602,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1145 7),Z5458,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z6756,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R Z7728 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z270,(R Z4979 u14 14),Z270,Z270⟩,⟨Z1469,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1469,Z1469⟩,⟨(R u62 Z2362 62),(R Z6883 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3415⟩,⟨⟨(R u76 Z481 76),(R Z5116 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1756,Z5678,Z1756,Z1756⟩,⟨Z2642,Z7149,Z2642,Z2642⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5246 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u40 40),(R (R Z5788 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2825,(R (R (R Z7451 u28 28) u52 52) u80 80),Z2825,Z2825⟩,(R (R (R Z4120 u14 14) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z5492,Z1193,Z1193⟩,⟨Z2239,(R (R Z6796 u28 28) u82 82),Z2239,Z2239⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5002 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1620,Z5601,Z1620,Z1620⟩,⟨(R Z2426 u63 63),(R Z6961 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3489⟩,⟨⟨(R u76 Z580 76),(R Z5148 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1788,Z5715,Z1788,Z1788⟩,⟨Z2697,(R Z7208 u82 82),Z2697,Z2697⟩,Z3762⟩,⟨⟨Z928,Z5270,Z928,Z928⟩,⟨(R u7 Z1993 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R Z7522 u28 28) u82 82),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4916 u14 14) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1234 u84 84),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2269,Z6818,Z2269,Z2269⟩,⟨(R Z3315 u127 127),Z7802,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5023 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1675 1),Z5619,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2497 104),Z7009,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3550⟩,⟨⟨(R u109 Z638 109),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1833,Z5743,Z1833,Z1833⟩,⟨Z2731,Z7268,Z2731,Z2731⟩,Z3830⟩,⟨⟨Z1056,Z5301,Z1056,Z1056⟩,⟨(R u104 (R Z2081 u103 103) 104),(R (R Z5872 u63 63) u127 127),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u104 Z2924 104),(R Z7594 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4421⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4955 u14 14),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1361,(R Z5542 u93 93),Z1361,Z1361⟩,⟨(R u76 Z2287 76),Z6849,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3357⟩,⟨⟨(R u65 Z427 65),(R (R Z5059 u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,Z5647,Z1729,Z1729⟩,⟨Z2566,(R Z7097 u28 28),Z2566,Z2566⟩,Z3637⟩,⟨⟨(R u7 Z719 7),(R Z5228 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1860,Z5769,Z1860,Z1860⟩,⟨(R u62 Z2783 62),Z7339,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3875⟩,⟨⟨Z1105,Z5431,Z1105,Z1105⟩,⟨Z2151,Z6727,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R Z7688 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4618 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1158 71),Z5466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z6762 u52 52),Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7737 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z292,(R Z4984 u14 14),Z292,Z292⟩,⟨(R u62 Z1509 62),(R Z5581 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6909,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3425⟩,⟨⟨(R u90 Z485 90),(R Z5122 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1760,Z5696,Z1760,Z1760⟩,⟨Z2647,(R Z7156 u52 52),Z2647,Z2647⟩,Z3713⟩,⟨⟨(R u1 Z827 1),Z5256,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1952 104),Z5799,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2832,(R Z7464 u80 80),Z2832,Z2832⟩,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4727 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1203,(R (R Z5502 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2243,(R Z6802 u82 82),Z2243,Z2243⟩,⟨(R u62 Z3193 62),(R Z7765 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5008 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1637,Z5605,Z1637,Z1637⟩,⟨(R u109 Z2440 109),Z6968,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3505⟩,⟨⟨(R u76 Z587 76),(R Z5154 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1794,Z5722,Z1794,Z1794⟩,⟨Z2704,Z7223,Z2704,Z2704⟩,Z3778⟩,⟨⟨(R Z964 u84 84),Z5275,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2067 104),Z5857,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2909,(R Z7548 u82 82),Z2909,Z2909⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4924 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5529 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2274,Z6831,Z2274,Z2274⟩,⟨Z3322,(R Z7815 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5028 u14 14) u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1695 65),Z5632,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z7018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨Z696,(R Z5208 u93 93),Z696,Z696⟩,⟨(R u104 Z1845 104),Z5748,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2758,Z7274,Z2758,Z2758⟩,Z3854⟩,⟨⟨(R Z1074 u93 93),Z5307,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2112 121),(R Z6537 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),Z7608,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4429⟩⟩,⟨⟨⟨Z194,(R Z4960 u14 14),Z194,Z194⟩,⟨Z1368,(R Z5547 u93 93),Z1368,Z1368⟩,⟨(R u109 Z2330 109),Z6859,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3375⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z5069 u84 84),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1740,Z5653,Z1740,Z1740⟩,⟨(R Z2586 u52 52),(R Z7105 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3647⟩,⟨⟨(R u71 Z742 71),(R Z5233 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R (R Z5773 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R (R Z7398 u80 80) u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z5436,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2162,Z6731,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4671 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1167 71),Z5471,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2220,(R Z6785 u80 80),Z2220,Z2220⟩,⟨Z3116,(R Z7741 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z296,(R Z4988 u14 14),Z296,Z296⟩,⟨(R Z1600 u93 93),Z5588,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2390 126),Z6926,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3441⟩,⟨⟨(R Z515 u12 12),(R Z5128 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1764,(R (R Z5706 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2661,Z7167,Z2661,Z2661⟩,Z3729⟩,⟨⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1961 104),(R (R Z5806 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2852,(R (R Z7472 u52 52) u80 80),Z2852,Z2852⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4904 u14 14) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1217,(R Z5510 u93 93),Z1217,Z1217⟩,⟨Z2248,(R Z6808 u28 28),Z2248,Z2248⟩,⟨(R u126 Z3207 126),Z7769,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5014 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5610,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2467,Z6986,Z2467,Z2467⟩,Z3524⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5163 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R Z1814 u103 103),Z5734,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2714 u84 84),Z7244,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3789⟩,⟨⟨Z973,Z5281,Z973,Z973⟩,⟨(R u104 Z2072 104),(R (R Z5861 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2913,Z7580,Z2913,Z2913⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4928 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1317 90),(R Z5533 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u76 Z2278 76),Z6836,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3335,Z7827,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5041 u14 14) u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R Z7034 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩,⟨⟨(R Z703 u94 94),Z5215,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 Z1850 104),(R (R Z5752 u63 63) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2769 u125 125),(R Z7288 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3861⟩,⟨⟨Z1079,(R (R Z5311 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6715,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2946 57),Z7614,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4435⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4968 u14 14) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1421 90),(R Z5552 u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u109 Z2339 109),Z6865,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3382⟩,⟨⟨(R u76 Z470 76),(R Z5095 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1746,(R (R Z5662 u63 63) u127 127),Z1746,Z1746⟩,⟨(R (R Z2610 u82 82) u122 122),Z7121,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3658⟩,⟨⟨(R u71 Z749 71),Z5237,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u109 Z1902 109),(R (R Z5778 u63 63) u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z2806 126),(R Z7415 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3939⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z5444,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2175,(R Z6738 u28 28),Z2175,Z2175⟩,⟨(R u57 Z3022 57),Z7706,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),(R (R Z5480 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R Z6790 u80 80),Z2233,Z2233⟩,⟨(R Z3120 u122 122),(R Z7748 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4993 u14 14),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1604 u127 127),Z5596,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2401,(R Z6939 u80 80),Z2401,Z2401⟩,Z3469⟩,⟨⟨Z545,(R Z5141 u84 84),Z545,Z545⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨Z2665,Z7176,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R Z885 u26 26),Z5265,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1966 104),(R (R Z5846 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2875 u103 103) u127 127),(R (R Z7499 u52 52) u82 82),(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4910 u14 14) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1229 u84 84),(R Z5516 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,Z6814,Z2256,Z2256⟩,⟨(R u126 Z3303 126),(R Z7780 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5018 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1666 1),Z5614,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2485 104),(R Z6995 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3534⟩,⟨⟨Z599,(R Z5181 u84 84),Z599,Z599⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨(R Z2718 u84 84),(R Z7253 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3823⟩,⟨⟨Z1032,Z5295,Z1032,Z1032⟩,⟨(R u104 (R Z2077 u103 103) 104),(R (R Z5868 u63 63) u127 127),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u104 Z2920 104),(R Z7589 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4410 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4935 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5538 u93 93),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2283 76),(R Z6841 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3351,(R Z7838 u52 52),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5050 u14 14) u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1714,(R (R Z5642 u63 63) u127 127),Z1714,Z1714⟩,⟨(R u121 Z2548 121),(R Z7075 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u7 Z710 7),(R Z5223 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1855 104),Z5758,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u62 Z2774 62),Z7323,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3866⟩,⟨⟨Z1090,(R Z5421 u93 93),Z1090,Z1090⟩,⟨Z2136,(R Z6721 u28 28),Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z7628 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4470⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4973 u14 14) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z1430 76),(R Z5566 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6872 u52 52),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3388⟩,⟨⟨(R u76 Z477 76),(R (R Z5105 u84 84) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1752,Z5670,Z1752,Z1752⟩,⟨Z2632,(R (R Z7135 u28 28) u52 52),Z2632,Z2632⟩,Z3668⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z5242,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1920 u103 103),Z5784,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u126 Z2813 126),(R Z7437 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4102 u14 14)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u122 122),Z6745,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3047 121),Z7714,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4607,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1146 7),Z5459,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z6757,Z2194,Z2194⟩,⟨(R Z3069 u127 127),(R Z7733 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z287,(R Z4980 u14 14),Z287,Z287⟩,⟨Z1470,(R Z5573 u93 93),Z1470,Z1470⟩,⟨(R u62 Z2365 62),Z6893,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3417⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5117 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1757,(R (R Z5679 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2644,(R Z7150 u52 52),Z2644,Z2644⟩,Z3706⟩,⟨⟨(R u1 Z817 1),Z5247,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1949,Z5796,Z1949,Z1949⟩,⟨Z2826,(R (R Z7452 u28 28) u80 80),Z2826,Z2826⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4719 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,(R (R Z5493 u63 63) u127 127),Z1195,Z1195⟩,⟨Z2240,(R Z6798 u82 82),Z2240,Z2240⟩,⟨(R u62 Z3181 62),(R (R Z7757 u28 28) u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5003 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5602,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6963,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3498⟩,⟨⟨(R u76 Z581 76),(R Z5150 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1789,(R (R Z5716 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2698,(R Z7211 u82 82),Z2698,Z2698⟩,Z3763⟩,⟨⟨Z932,Z5271,Z932,Z932⟩,⟨(R u7 Z1995 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R (R Z7529 u28 28) u52 52) u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4920 u14 14) u63 63) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R Z5521 u93 93),Z1235,Z1235⟩,⟨Z2270,Z6822,Z2270,Z2270⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z361 71),(R Z5024 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1689 65),Z5622,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u80 80),Z7012,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3572⟩,⟨⟨(R Z646 u93 93),(R Z5190 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5745,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2735,Z7269,Z2735,Z2735⟩,Z3833⟩,⟨⟨(R Z1070 u93 93),(R (R Z5302 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2083,Z6075,Z2083,Z2083⟩,⟨Z2926,(R (R Z7595 u28 28) u52 52),Z2926,Z2926⟩,Z4423⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4956 u14 14),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5544 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),(R Z6854 u52 52),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3359⟩,⟨⟨(R u65 Z428 65),(R Z5060 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1734,(R (R Z5649 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2581 u52 52),Z7099,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3642⟩,⟨⟨(R u7 Z720 7),(R Z5230 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1861 104),Z5770,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u62 Z2786 62),Z7342,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3876⟩,⟨⟨Z1106,Z5432,Z1106,Z1106⟩,⟨Z2157,Z6728,Z2157,Z2157⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7689 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4654,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,(R Z6780 u80 80),Z2210,Z2210⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7738 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z293,(R Z4985 u14 14),Z293,Z293⟩,⟨(R u62 Z1515 62),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6911,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3427⟩,⟨⟨(R u90 Z486 90),(R Z5125 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1761,(R (R Z5697 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2651,Z7157,Z2651,Z2651⟩,Z3716⟩,⟨⟨(R u65 Z849 65),(R (R Z5257 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1953 104),Z5800,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2838,(R Z7465 u80 80),Z2838,Z2838⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4730 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1205,(R (R Z5505 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2244,(R (R Z6804 u52 52) u82 82),Z2244,Z2244⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7766 u28 28) u52 52),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5010 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1641,Z5606,Z1641,Z1641⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6969 u52 52),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3517⟩,⟨⟨(R u76 Z588 76),(R Z5155 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1799,(R (R Z5724 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2706,(R Z7225 u52 52),Z2706,Z2706⟩,Z3780⟩,⟨⟨(R Z967 u84 84),(R (R Z5276 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2068 104),Z5858,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2910 104),(R Z7561 u82 82),(R u104 Z2910 104),(R u104 Z2910 104)⟩,Z4334⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4925 u14 14),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5530 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2275 76),Z6832,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3323,(R Z7817 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5036 u14 14),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z1698 65),Z5633,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z7020 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5209,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1846,(R (R Z5749 u63 63) u127 127),Z1846,Z1846⟩,⟨Z2761,Z7275,Z2761,Z2761⟩,Z3858⟩,⟨⟨(R Z1075 u93 93),Z5308,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6539 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2942 57),Z7609,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4965 u14 14) u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1379,(R Z5548 u93 93),Z1379,Z1379⟩,⟨(R u109 Z2332 109),Z6860,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3376⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5071 u84 84),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1741,Z5656,Z1741,Z1741⟩,⟨Z2598,Z7106,Z2598,Z2598⟩,Z3649⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1874,Z5775,Z1874,Z1874⟩,⟨(R u62 Z2792 62),(R (R Z7400 u80 80) u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3898 u14 14)⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z5437,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2164,(R Z6733 u80 80),Z2164,Z2164⟩,⟨Z3018,(R (R Z7695 u28 28) u52 52),Z3018,Z3018⟩,Z4519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1169 71),(R (R Z5472 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,(R Z6786 u80 80),Z2222,Z2222⟩,⟨Z3117,(R Z7745 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4990 u14 14) u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5589,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2391 126),(R (R Z6932 u80 80) u82 82),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3443⟩,⟨⟨(R Z518 u12 12),(R Z5132 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1765,(R (R Z5707 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2662,(R Z7168 u52 52),Z2662,Z2662⟩,Z3750⟩,⟨⟨(R u65 Z856 65),Z5262,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1962 104),Z5839,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2855,(R Z7483 u80 80),Z2855,Z2855⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4906 u14 14) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1223,(R Z5511 u93 93),Z1223,Z1223⟩,⟨Z2250,Z6810,Z2250,Z2250⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7773,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5015 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5611,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6989,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3525⟩,⟨⟨(R u76 Z596 76),(R Z5175 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1815,Z5735,Z1815,Z1815⟩,⟨(R Z2715 u84 84),(R Z7248 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3801⟩,⟨⟨Z976,Z5292,Z976,Z976⟩,⟨(R u104 Z2073 104),(R (R Z5862 u63 63) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2914 104),Z7584,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4930 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5535 u93 93),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2279,(R Z6837 u52 52),Z2279,Z2279⟩,⟨Z3337,(R Z7828 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z5043 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z7045,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5219,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u104 Z1851 104),Z5754,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2770 u125 125),(R Z7292 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3862⟩,⟨⟨Z1080,(R (R Z5312 u63 63) u127 127),Z1080,Z1080⟩,⟨(R u121 Z2123 121),(R Z6716 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7615,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4969 u14 14) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5555 u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6866,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3384⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1749,Z5663,Z1749,Z1749⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z7126 u52 52),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3661⟩,⟨⟨(R u71 Z751 71),Z5238,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,Z5781,Z1903,Z1903⟩,⟨(R u126 Z2807 126),(R Z7416 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3967⟩,⟨⟨Z1129,Z5445,Z1129,Z1129⟩,⟨Z2177,Z6741,Z2177,Z2177⟩,⟨(R u57 Z3033 57),Z7708,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4691 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),Z5488,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,(R (R Z6791 u52 52) u80 80),Z2236,Z2236⟩,⟨(R Z3121 u122 122),(R Z7750 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4995 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5597 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2406,(R Z6940 u80 80),Z2406,Z2406⟩,Z3470⟩,⟨⟨(R u76 Z574 76),(R Z5142 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1771,Z5712,Z1771,Z1771⟩,⟨Z2693,(R Z7194 u80 80),Z2693,Z2693⟩,Z3757⟩,⟨⟨Z917,Z5266,Z917,Z917⟩,⟨Z1975,Z5847,Z1975,Z1975⟩,⟨(R (R Z2876 u103 103) u127 127),(R (R Z7512 u28 28) u82 82),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,Z4201⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4911 u14 14) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1230 u84 84),(R Z5517 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2259,Z6815,Z2259,Z2259⟩,⟨(R u126 Z3304 126),Z7797,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5019 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1668 1),Z5615,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2486,(R (R Z6999 u28 28) u52 52),Z2486,Z2486⟩,Z3545⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1820,Z5740,Z1820,Z1820⟩,⟨Z2719,(R Z7254 u28 28),Z2719,Z2719⟩,Z3824⟩,⟨⟨Z1041,(R (R Z5297 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5869,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u104 Z2921 104),(R Z7590 u28 28),(R u104 Z2921 104),(R u104 Z2921 104)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4936 u14 14) u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R Z5539 u93 93),Z1341,Z1341⟩,⟨(R u76 Z2284 76),(R Z6845 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,(R Z7849 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5053 u14 14) u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1723,Z5643,Z1723,Z1723⟩,⟨(R u121 Z2550 121),(R Z7079 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩,⟨⟨(R u7 Z713 7),(R Z5224 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 Z1856 104),Z5759,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u62 Z2777 62),Z7335,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3868⟩,⟨⟨Z1098,(R Z5424 u93 93),Z1098,Z1098⟩,⟨Z2138,Z6723,Z2138,Z2138⟩,⟨(R u121 Z2957 121),(R Z7645 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4471⟩⟩,⟨⟨⟨Z247,(R (R Z4975 u14 14) u93 93),Z247,Z247⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5568 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6878,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3390⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5111 u84 84) u93 93),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1753,(R (R Z5671 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2634 u52 52),Z7138,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3670⟩,⟨⟨(R Z782 u14 14),Z5243,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1924,(R (R Z5785 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u126 Z2815 126),(R (R Z7444 u28 28) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4114 u14 14)⟩,⟨⟨(R u7 Z1139 7),Z5454,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u122 122),(R Z6746 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3048 121),Z7715,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4610,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1148 7),Z5461,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z6760,Z2196,Z2196⟩,⟨Z3071,(R Z7734 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z290,(R Z4981 u14 14),Z290,Z290⟩,⟨Z1472,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1472,Z1472⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6894,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3422⟩,⟨⟨(R u90 Z483 90),(R Z5120 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1758,Z5691,Z1758,Z1758⟩,⟨Z2645,Z7152,Z2645,Z2645⟩,Z3707⟩,⟨⟨(R u1 Z823 1),Z5251,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1950 u40 40),Z5797,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2828,(R Z7454 u80 80),Z2828,Z2828⟩,(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,Z5496,Z1197,Z1197⟩,⟨Z2241,(R Z6799 u82 82),Z2241,Z2241⟩,⟨(R u62 Z3191 62),(R Z7763 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5005 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5603,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u109 Z2428 109),Z6964,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3500⟩,⟨⟨(R u76 Z582 76),(R Z5151 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1791,Z5718,Z1791,Z1791⟩,⟨Z2700,(R Z7217 u28 28),Z2700,Z2700⟩,Z3775⟩,⟨⟨Z938,Z5273,Z938,Z938⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R Z7537 u52 52) u82 82),(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4922 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R Z5522 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2272 76),(R Z6829 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3319,Z7812,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z5026 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),Z5623,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z7014 u52 52),Z2507,Z2507⟩,Z3579⟩,⟨⟨Z683,(R (R (R Z5191 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5746 u63 63) u127 127),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2744,(R Z7270 u52 52),Z2744,Z2744⟩,Z3835⟩,⟨⟨Z1072,Z5303,Z1072,Z1072⟩,⟨(R u57 Z2086 57),(R Z6409 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2938 57),(R Z7596 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4425⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4957 u14 14),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1364 u28 28),(R Z5545 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2289,Z6856,Z2289,Z2289⟩,Z3372⟩,⟨⟨(R u65 Z430 65),(R Z5063 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1735,Z5650,Z1735,Z1735⟩,⟨(R Z2582 u52 52),Z7100,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3644⟩,⟨⟨(R u7 Z722 7),(R Z5231 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1862 104),Z5771,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u62 Z2787 62),Z7344,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3877⟩,⟨⟨Z1112,Z5433,Z1112,Z1112⟩,⟨Z2159,(R Z6729 u52 52),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4666,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,(R Z6782 u80 80),Z2213,Z2213⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7739 u28 28) u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z294,(R Z4986 u14 14),Z294,Z294⟩,⟨Z1554,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2386 126),Z6913,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩,⟨⟨Z493,(R (R (R Z5126 u63 63) u84 84) u127 127),Z493,Z493⟩,⟨Z1762,(R (R Z5701 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2656,Z7160,Z2656,Z2656⟩,Z3725⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1954 104),(R (R Z5801 u63 63) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2848,(R (R Z7466 u52 52) u80 80),Z2848,Z2848⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4731 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1210,(R (R Z5508 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2245,Z6806,Z2245,Z2245⟩,⟨(R u126 Z3201 126),(R Z7767 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5011 u14 14) u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1650,(R (R Z5607 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,Z3519⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1805,Z5732,Z1805,Z1805⟩,⟨Z2709,(R Z7238 u28 28),Z2709,Z2709⟩,Z3782⟩,⟨⟨(R Z968 u84 84),Z5278,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z2069 104),(R (R Z5859 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2911,(R Z7568 u28 28),Z2911,Z2911⟩,Z4362⟩⟩,⟨⟨⟨Z88,(R Z4926 u14 14),Z88,Z88⟩,⟨(R u121 Z1276 121),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2276,Z6833,Z2276,Z2276⟩,⟨Z3326,Z7819,Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5037 u14 14),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u65 Z1700 65),Z5634,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),Z7023,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5211,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1847,Z5750,Z1847,Z1847⟩,⟨(R Z2766 u125 125),(R Z7276 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3859⟩,⟨⟨Z1076,(R (R Z5309 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6595 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),(R Z7610 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4432⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4966 u14 14) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1386,(R Z5549 u93 93),Z1386,Z1386⟩,⟨(R u109 Z2334 109),(R Z6861 u52 52),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3378⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1743,Z5659,Z1743,Z1743⟩,⟨(R Z2607 u122 122),(R Z7116 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3651⟩,⟨⟨(R u71 Z746 71),Z5235,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1893 u45 45),Z5776,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2800 126),(R Z7412 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z3899 u14 14)⟩,⟨⟨(R Z1126 u94 94),Z5441,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z6735,Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7704,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4682,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1171 71),Z5474,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2223,(R Z6787 u80 80),Z2223,Z2223⟩,⟨(R Z3118 u122 122),(R (R Z7746 u28 28) u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4991 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5591,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),(R Z6933 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3445⟩,⟨⟨Z519,(R (R (R Z5137 u63 63) u84 84) u127 127),Z519,Z519⟩,⟨Z1767,Z5708,Z1767,Z1767⟩,⟨Z2663,(R Z7170 u52 52),Z2663,Z2663⟩,Z3752⟩,⟨⟨(R Z859 u82 82),Z5263,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u104 Z1963 104),Z5841,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2864,(R (R Z7491 u28 28) u82 82),Z2864,Z2864⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4907 u14 14) u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1224,(R Z5512 u93 93),Z1224,Z1224⟩,⟨Z2253,Z6811,Z2253,Z2253⟩,⟨(R u126 Z3301 126),(R Z7774 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5016 u14 14),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6992 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3528⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5176 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1816 u103 103),Z5736,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2716 u84 84),(R Z7249 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3803⟩,⟨⟨Z982,Z5293,Z982,Z982⟩,⟨(R u104 Z2075 104),Z5864,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2916 104),(R Z7586 u52 52),(R u104 Z2916 104),(R u104 Z2916 104)⟩,(R Z4398 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4931 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5536 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2280,(R Z6839 u28 28),Z2280,Z2280⟩,⟨Z3339,(R Z7830 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z401 1),(R Z5044 u14 14),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1706,Z5639,Z1706,Z1706⟩,⟨(R u121 Z2544 121),Z7046,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3616⟩,⟨⟨Z705,(R (R Z5221 u63 63) u127 127),Z705,Z705⟩,⟨Z1852,Z5755,Z1852,Z1852⟩,⟨(R Z2771 u125 125),(R Z7311 u82 82),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3863⟩,⟨⟨Z1082,(R Z5418 u93 93),Z1082,Z1082⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6718,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2948 57),(R Z7616 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4970 u14 14) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1424 90),(R Z5556 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6867 u52 52),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3385⟩,⟨⟨Z473,(R (R Z5102 u84 84) u93 93),Z473,Z473⟩,⟨Z1750,Z5665,Z1750,Z1750⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z7129 u28 28),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3663⟩,⟨⟨Z778,Z5240,Z778,Z778⟩,⟨(R u109 Z1905 109),(R (R Z5782 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2809 126),(R (R Z7421 u52 52) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4082 u14 14)⟩,⟨⟨(R u7 Z1132 7),Z5447,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z6742,Z2180,Z2180⟩,⟨(R u57 Z3034 57),Z7709,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4702,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,Z5489,Z1182,Z1182⟩,⟨Z2237,(R Z6792 u80 80),Z2237,Z2237⟩,⟨(R Z3123 u122 122),(R Z7751 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5000 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1606,Z5598,Z1606,Z1606⟩,⟨Z2408,(R Z6948 u82 82),Z2408,Z2408⟩,Z3471⟩,⟨⟨(R u76 Z575 76),(R Z5146 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1773,Z5713,Z1773,Z1773⟩,⟨Z2694,(R Z7195 u80 80),Z2694,Z2694⟩,Z3759⟩,⟨⟨Z922,(R (R Z5267 u63 63) u127 127),Z922,Z922⟩,⟨(R u7 Z1990 7),Z5848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7518 u82 82),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4912 u14 14) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1231 u84 84),(R Z5518 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2264 u12 12),(R Z6816 u52 52),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3305 126),Z7800,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5020 u14 14) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2488 104),Z7003,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3546⟩,⟨⟨(R u109 Z629 109),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨Z2722,(R (R Z7255 u28 28) u52 52),Z2722,Z2722⟩,Z3828⟩,⟨⟨Z1046,Z5299,Z1046,Z1046⟩,⟨(R u104 (R Z2079 u103 103) 104),(R (R Z5870 u63 63) u127 127),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z2922,(R Z7591 u28 28),Z2922,Z2922⟩,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4952 u14 14) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1355,(R Z5540 u93 93),Z1355,Z1355⟩,⟨Z2285,(R (R Z6846 u28 28) u52 52),Z2285,Z2285⟩,⟨Z3353,(R Z7851 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5055 u14 14) u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,Z5645,Z1724,Z1724⟩,⟨(R u121 Z2551 121),(R (R Z7080 u52 52) u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩,⟨⟨(R u7 Z714 7),(R Z5225 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 Z1857 104),(R (R Z5760 u63 63) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 Z2780 62),Z7336,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3873⟩,⟨⟨Z1100,(R Z5425 u93 93),Z1100,Z1100⟩,⟨Z2141,Z6724,Z2141,Z2141⟩,⟨(R u121 Z2961 121),Z7660,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4473⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4976 u14 14) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u90 Z1433 90),(R Z5569 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2348,(R Z6879 u52 52),Z2348,Z2348⟩,Z3412⟩,⟨⟨(R u76 Z479 76),(R (R Z5113 u84 84) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1754,Z5673,Z1754,Z1754⟩,⟨(R Z2635 u52 52),(R Z7143 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3671⟩,⟨⟨(R Z783 u12 12),Z5244,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R (R Z7445 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4118 u14 14) u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z5455,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u122 122),Z6747,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3058 121),(R Z7716 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4614,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z1149 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z6761,Z2198,Z2198⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7735 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z291,(R Z4982 u14 14),Z291,Z291⟩,⟨(R u62 Z1504 62),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6899 u52 52),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3424⟩,⟨⟨Z484,(R Z5121 u84 84),Z484,Z484⟩,⟨Z1759,(R (R Z5692 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2646,Z7155,Z2646,Z2646⟩,Z3708⟩,⟨⟨(R u1 Z825 1),Z5254,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1951 104),Z5798,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2829,(R Z7461 u80 80),Z2829,Z2829⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4726 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1200,(R (R Z5498 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2242,(R Z6800 u82 82),Z2242,Z2242⟩,⟨(R u62 Z3192 62),(R (R Z7764 u28 28) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5006 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5604,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u109 Z2431 109),Z6965,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3501⟩,⟨⟨(R u76 Z586 76),(R Z5153 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1793,Z5719,Z1793,Z1793⟩,⟨Z2703,Z7220,Z2703,Z2703⟩,Z3776⟩,⟨⟨Z940,Z5274,Z940,Z940⟩,⟨(R u7 Z1997 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z7544 u52 52) u82 82),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4923 u14 14) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5525 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2273,Z6830,Z2273,Z2273⟩,⟨Z3321,(R Z7813 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5027 u14 14),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u65 Z1694 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z7016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨Z685,(R (R (R Z5192 u63 63) u84 84) u127 127),Z685,Z685⟩,⟨(R (R Z1844 u40 40) u52 52),Z5747,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2746,Z7272,Z2746,Z2746⟩,Z3839⟩,⟨⟨(R Z1073 u93 93),Z5305,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2105 u45 45),(R Z6411 u28 28),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z2939 57),Z7605,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4427⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4959 u14 14),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1365 u28 28),(R Z5546 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2323 109),Z6857,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩,⟨⟨Z440,(R Z5066 u84 84),Z440,Z440⟩,⟨Z1739,(R (R Z5652 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2585,Z7104,Z2585,Z2585⟩,Z3645⟩,⟨⟨(R u7 Z723 7),(R Z5232 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1863 104),Z5772,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u62 Z2789 62),(R Z7375 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩,⟨⟨Z1118,Z5434,Z1118,Z1118⟩,⟨Z2161,Z6730,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4670 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),Z5470,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2217,(R (R Z6783 u28 28) u80 80),Z2217,Z2217⟩,⟨Z3104,(R Z7740 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z295,(R Z4987 u14 14),Z295,Z295⟩,⟨Z1558,Z5587,Z1558,Z1558⟩,⟨(R u126 Z2388 126),Z6920,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3430⟩,⟨⟨(R Z514 u12 12),(R Z5127 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1763,(R (R Z5704 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2660,(R Z7161 u52 52),Z2660,Z2660⟩,Z3727⟩,⟨⟨(R u65 Z853 65),Z5259,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨(R Z2850 u63 63),(R Z7470 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4732 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1212,(R Z5509 u93 93),Z1212,Z1212⟩,⟨Z2247,Z6807,Z2247,Z2247⟩,⟨(R u126 Z3202 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5012 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5608,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2461,Z6984,Z2461,Z2461⟩,Z3522⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5158 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1813 u103 103),Z5733,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2713,Z7241,Z2713,Z2713⟩,Z3783⟩,⟨⟨Z971,Z5279,Z971,Z971⟩,⟨(R u104 Z2070 104),Z5860,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2912 104),(R Z7578 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4927 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5532 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2277 76),Z6835,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3327,(R Z7821 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u1 Z389 1),(R Z5039 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),Z5635,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2538 121),Z7031,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5212,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 Z1849 104),(R (R Z5751 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2767 u125 125),Z7287,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3860⟩,⟨⟨Z1077,Z5310,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z7611,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4967 u14 14) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1391,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1391,Z1391⟩,⟨(R u109 Z2336 109),Z6863,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3380⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5092 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1744,Z5661,Z1744,Z1744⟩,⟨(R (R Z2608 u82 82) u122 122),Z7120,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3656⟩,⟨⟨(R u71 Z748 71),Z5236,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,⟨(R u126 Z2803 126),(R (R Z7413 u28 28) u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5442 u63 63) u127 127),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2173,Z6737,Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z7705,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1172 71),Z5475,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2224,(R Z6789 u80 80),Z2224,Z2224⟩,⟨(R Z3119 u122 122),(R Z7747 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4992 u14 14),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5595,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),(R Z6935 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3446⟩,⟨⟨(R u76 Z529 76),(R Z5138 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1768,Z5710,Z1768,Z1768⟩,⟨Z2664,(R Z7172 u52 52),Z2664,Z2664⟩,Z3754⟩,⟨⟨Z877,Z5264,Z877,Z877⟩,⟨(R u104 Z1965 104),(R (R Z5842 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7497 u82 82),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4908 u14 14) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1228,(R Z5514 u93 93),Z1228,Z1228⟩,⟨Z2254,Z6812,Z2254,Z2254⟩,⟨(R u126 Z3302 126),Z7778,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5017 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1663 1),Z5613,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2482 104),(R Z6994 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3531⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1817 u103 103),(R (R Z5737 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2717 u84 84),(R Z7250 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3806⟩,⟨⟨Z1023,Z5294,Z1023,Z1023⟩,⟨(R u104 Z2076 104),(R (R Z5865 u63 63) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2917,(R Z7588 u28 28),Z2917,Z2917⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4933 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5537 u93 93),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u76 Z2281 76),(R Z6840 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3341,(R Z7832 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5046 u14 14) u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z7051 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩,⟨⟨(R u7 Z707 7),(R Z5222 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1854,Z5756,Z1854,Z1854⟩,⟨Z2772,(R Z7322 u28 28),Z2772,Z2772⟩,Z3864⟩,⟨⟨Z1088,(R Z5420 u93 93),Z1088,Z1088⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6720,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4972 u14 14) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6870,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3386⟩,⟨⟨(R u90 Z476 90),(R (R Z5104 u84 84) u93 93),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1751,Z5666,Z1751,Z1751⟩,⟨Z2613,(R Z7130 u28 28),Z2613,Z2613⟩,Z3665⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5241,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u109 Z1914 109),Z5783,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u126 Z2812 126),(R Z7436 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4086 u14 14)⟩,⟨⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),Z6744,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3046 121),(R Z7710 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4706 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,Z5491,Z1187,Z1187⟩,⟨Z2238,(R Z6794 u82 82),Z2238,Z2238⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7752 u28 28) u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5001 u14 14) u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1614,Z5599,Z1614,Z1614⟩,⟨(R Z2423 u45 45),(R Z6953 u82 82),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3472⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1787,Z5714,Z1787,Z1787⟩,⟨Z2695,(R Z7198 u80 80),Z2695,Z2695⟩,Z3760⟩,⟨⟨Z926,Z5268,Z926,Z926⟩,⟨(R u7 Z1992 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,(R (R Z7520 u52 52) u82 82),Z2878,Z2878⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4914 u14 14) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1233 u84 84),(R Z5519 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2267 u12 12),Z6817,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3306 126),(R Z7801 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5022 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1674 1),Z5618,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2491 104),Z7006,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3548⟩,⟨⟨(R u109 Z632 109),(R Z5187 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1827,(R (R Z5742 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2726,Z7265,Z2726,Z2726⟩,Z3829⟩,⟨⟨Z1053,Z5300,Z1053,Z1053⟩,⟨(R u104 (R Z2080 u103 103) 104),(R (R Z5871 u63 63) u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u104 Z2923 104),(R Z7593 u28 28),(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R (R Z4419 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4953 u14 14),Z141,Z141⟩,⟨Z1358,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1358,Z1358⟩,⟨(R u76 Z2286 76),(R Z6847 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3355⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5056 u14 14) u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1726,(R (R Z5646 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2560,(R Z7092 u82 82),Z2560,Z2560⟩,Z3635⟩,⟨⟨(R u7 Z716 7),(R Z5226 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1859,Z5768,Z1859,Z1859⟩,⟨(R u62 Z2781 62),Z7337,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3874⟩,⟨⟨Z1102,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1102,Z1102⟩,⟨Z2147,Z6725,Z2147,Z2147⟩,⟨(R u121 Z2962 121),Z7663,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4475⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5570 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2360 62),(R Z6881 u52 52),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3413⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1755,Z5674,Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z7145,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3672⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R Z1945 u40 40),(R (R Z5787 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2818 126),(R (R Z7446 u28 28) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4119 u14 14) u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),Z5457,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u122 122),(R Z6754 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z3059 121),Z7727,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25932 ok25932)
