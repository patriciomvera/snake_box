import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s23665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116998269764829248) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 105565196386356) (lf 15369347237) (lf 15369347237)) (node (lf 114912724033677) (lf 666607518621007880) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163))) (node (node (lf 1155211) (lf 139654083960944) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 1026937275756085332) (lf 16040468655) (lf 16040468655)) (node (lf 118761551593620) (lf 972878683709308936) (lf 118761551593620) (lf 118761551593620)) (lf 3424599)) (node (node (lf 12013723795) (lf 125351037157400) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 14227783764) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 828744804740546580) (lf 1876069) (lf 1876069)) (lf 14630838296)) (node (node (lf 1279039888305635348) (lf 9150539909450900865052) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1613893) (lf 17047519332) (lf 1613893) (lf 1613893)) (node (lf 2023635) (lf 720658410730946582) (lf 2023635) (lf 2023635)) (lf 98965375336500))) (node (node (node (lf 1335431) (lf 14228185172) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1026940573888315444) (lf 15503646887) (lf 15503646887)) (node (lf 16040730831) (lf 6125012661583527231496) (lf 16040730831) (lf 16040730831)) (node (lf 3391789) (lf 101166076461092) (lf 3391789) (lf 3391789))) (node (node (lf 7526974222789667537028) (lf 102266124468248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 15302344804) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865689) (lf 5534689831825006821388) (lf 66526426865689) (lf 66526426865689)) (lf 3457383)) (node (node (lf 117110136283283) (lf 1035953265466703896) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581237) (lf 136353669906516) (lf 1581237) (lf 1581237)) (node (lf 61029808136231) (lf 6125039689778361270292) (lf 61029808136231) (lf 61029808136231)) (lf 17046790168)) (node (node (lf 4228128799) (lf 1144037461124186140) (lf 4228128799) (lf 4228128799)) (node (lf 15369674949) (lf 12349177868) (lf 15369674949) (lf 15369674949)) (node (lf 25233924184) (lf 936849887629803542) (lf 25233924184) (lf 25233924184)) (lf 864791193073483830))) (node (node (node (lf 4630618117) (lf 17046757462) (lf 4630618117) (lf 4630618117)) (node (lf 101166882275464) (lf 1144040761269731380) (lf 101166882275464) (lf 101166882275464)) (node (lf 132505178595533) (lf 6125057697579801018376) (lf 132505178595533) (lf 132505178595533)) (node (lf 3309887) (lf 891813892698193962) (lf 3309887) (lf 3309887))) (node (node (lf 1695879) (lf 1035926877187244056) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 1144030866470240320) (lf 12282388643) (lf 12282388643)) (node (lf 53332690001951) (lf 7305586270103599759372) (lf 53332690001951) (lf 53332690001951)) (lf 3506553)) (node (node (lf 100065692762246) (lf 8412490002516081475612) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117039) (lf 15435874390) (lf 140200686117039) (lf 140200686117039)) (node (lf 1621361844068098150) (lf 8191102047635353419796) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1035913685262712860)) (node (node (lf 53330676293657) (lf 12483657772) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503843527) (lf 12349341728) (lf 15503843527) (lf 15503843527)) (node (lf 3162371) (lf 8191327228716233981974) (lf 3162371) (lf 3162371)) (lf 105565599621184))) (node (node (node (lf 581639) (lf 139653278687332) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 14631223350) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 747672311913824264) (lf 14295916691) (lf 14295916691)) (node (lf 3260747) (lf 118759604682840) (lf 3260747) (lf 3260747))) (node (node (lf 11879456909) (lf 1080969471201902616) (lf 11879456909) (lf 11879456909)) (node (lf 170428463505446) (lf 8855473088855513284672) (lf 170428463505446) (lf 170428463505446)) (node (lf 1585320401054597152) (lf 7305658327697637818380) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 85771235328024)) (node (node (lf 10404098780955983101962) (lf 1080966175620202524) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389105) (lf 16644784248) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144045712428351662) (lf 7674728321559367811092) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11543085063)) (node (node (lf 12013838499) (lf 123156845821996) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 6272523563778688778248) (lf 1663051) (lf 1663051)) (node (lf 3195149) (lf 7674611231267590848538) (lf 3195149) (lf 3195149)) (lf 136351925075979)))) (node (node (node (node (lf 548869) (lf 1008918476045942860) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 8855355988668131672116) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713499443340) (lf 6124994647185017716744) (lf 112713499443340) (lf 112713499443340)) (node (lf 3391773) (lf 7305793446681575456800) (lf 3391773) (lf 3391773))) (node (node (lf 1155085) (lf 774704900767711256) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 139652205330516) (lf 12819226791) (lf 12819226791)) (node (lf 1540282755513507910) (lf 7453340364479616499720) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 136347495612440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 14631469140) (lf 16711688377) (lf 16711688377)) (node (lf 1603338648727093284) (lf 7674521155976508391444) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 125353386082328)) (node (node (lf 88521223397525) (lf 10469687324) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868503918561476612) (lf 17047535718) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1728691) (lf 738672809240461334) (lf 1728691) (lf 1728691)) (lf 1008905281906409524))) (node (node (node (lf 1597579) (lf 139652204912724) (lf 1597579) (lf 1597579)) (node (lf 11208532105) (lf 8412724202890844700724) (lf 11208532105) (lf 11208532105)) (node (lf 14966972615) (lf 7453178234893030866952) (lf 14966972615) (lf 14966972615)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 647185) (lf 94563771711512) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 1080990366889279590) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 6124985642184786214924) (lf 16711885013) (lf 16711885013)) (lf 3342697)) (node (node (lf 954848892909928580) (lf 15435874328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482909) (lf 131956025983062) (lf 1482909) (lf 1482909)) (node (lf 135805726941383) (lf 7305631310497920057364) (lf 135805726941383) (lf 135805726941383)) (lf 819740903148535836)) (node (node (lf 4228112407) (lf 8855473069064303984668) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 84672327663636) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712122552) (lf 1071957876451164182) (lf 16712122552) (lf 16712122552)) (lf 100064618528822))) (node (node (node (lf 11074084997) (lf 17047437447) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 9150666023434607001652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948557) (lf 7453223270889304653832) (lf 16174948557) (lf 16174948557)) (node (lf 3506497) (lf 891813893100847152) (lf 3506497) (lf 3506497))) (node (node (lf 1140957193) (lf 139650056749080) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 1026940574693621824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 140202833862875) (lf 7305604284502109274124) (lf 140202833862875) (lf 140202833862875)) (lf 3416479)) (node (node (lf 13745439023113) (lf 8412526031313100505116) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 16643981398) (lf 140200551833775) (lf 140200551833775)) (node (lf 140203907735783) (lf 7674611227969055965204) (lf 140203907735783) (lf 140203907735783)) (lf 1080949681804935196)) (node (node (lf 123708011454621) (lf 1144019870011621420) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564335815) (lf 12349390886) (lf 14564335815) (lf 14564335815)) (node (lf 3252619) (lf 6272613645666841002010) (lf 3252619) (lf 3252619)) (lf 12483354710))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (node (lf 186922882998340) (lf 7305676339897124077576) (lf 186922882998340) (lf 186922882998340)) (node (lf 3457357) (lf 8191246185913173721150) (lf 3457357) (lf 3457357))) (node (node (lf 11879587985) (lf 13690830872) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 17047224384) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622460577) (lf 7969759128750899150860) (lf 123709622460577) (lf 123709622460577)) (lf 98965375057944)) (node (node (lf 120409073885339) (lf 8855301932278463594524) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953460897) (lf 1144039664710877280) (lf 12953460897) (lf 12953460897)) (node (lf 62129454063665) (lf 6125012669280108625942) (lf 62129454063665) (lf 62129454063665)) (lf 1116987274916986924)) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 7674476113383164837896) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3211535) (lf 828753601639006240) (lf 3211535) (lf 3211535)) (lf 17047175307)))) (node (node (node (node (lf 548899) (lf 1117004867103031372) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 116560312827956) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 7010438362724686807048) (lf 7449747535) (lf 7449747535)) (node (lf 3162407) (lf 891800694129475616) (lf 3162407) (lf 3162407))) (node (node (lf 81000833945388945089052676) (lf 1008892084880637976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622125) (lf 136351925076054) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287348821) (lf 7453376393276635529224) (lf 53332287348821) (lf 53332287348821)) (lf 3490145)) (node (node (lf 29139004497941) (lf 131956025983000) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325083) (lf 8855446078252865290324) (lf 12819325083) (lf 12819325083)) (node (lf 15369781412) (lf 5903651739295679725588) (lf 15369781412) (lf 15369781412)) (lf 1105944)) (node (node (lf 10537361557) (lf 1026940572277702684) (lf 10537361557) (lf 10537361557)) (node (lf 14295802051) (lf 17047683192) (lf 14295802051) (lf 14295802051)) (node (lf 16712130743) (lf 7674593214670058078230) (lf 16712130743) (lf 16712130743)) (lf 12080734260))) (node (node (node (lf 7158066364012550996100) (lf 125353386082390) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589989) (lf 8486529193584326639668) (lf 12416589989) (lf 12416589989)) (node (lf 62128917192783) (lf 828750301493461000) (lf 62128917192783) (lf 62128917192783)) (node (lf 3473717) (lf 909818391173873702) (lf 3473717) (lf 3473717))) (node (node (lf 81605370723245044590002182) (lf 11543085080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 2080954) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066907) (lf 7231790286609372577804) (lf 122610245066907) (lf 122610245066907)) (lf 3457393)) (node (node (lf 954862087519248516) (lf 16643981336) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356211759) (lf 1080987063388209238) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108012517094375590) (lf 720657311219318804) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 864776899690758172)) (node (node (lf 35736342749209) (lf 17046929436) (lf 35736342749209) (lf 35736342749209)) (node (lf 1630279) (lf 108861583835156) (lf 1630279) (lf 1630279)) (node (lf 140204310388927) (lf 882787997316579350) (lf 140204310388927) (lf 140204310388927)) (lf 1035927978913873974))) (node (node (node (lf 13221601413) (lf 1117015861950873696) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1116994974384062518) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 6494001586253917896712) (lf 132505178579089) (lf 132505178579089)) (node (lf 3342661) (lf 972881985465417790) (lf 3342661) (lf 3342661))) (node (node (lf 2214731785) (lf 125356808634392) (lf 2214731785) (lf 2214731785)) (node (lf 169328347742228) (lf 8855446067257749012544) (lf 169328347742228) (lf 169328347742228)) (node (lf 139653010940122) (lf 7010483400919983849484) (lf 139653010940122) (lf 139653010940122)) (lf 98965106622475)) (node (node (lf 48929945346057) (lf 9150395794262824747036) (lf 48929945346057) (lf 48929945346057)) (node (lf 1144019321196298414) (lf 1035953273251348580) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140203907735727) (lf 891813891221798932) (lf 140203907735727) (lf 140203907735727)) (lf 819749699509993516)) (node (node (lf 123158188531868) (lf 116559775957036) (lf 123158188531868) (lf 123158188531868)) (node (lf 14027366537) (lf 14497022040) (lf 14027366537) (lf 14027366537)) (node (lf 3482023) (lf 6272640667264605274138) (lf 3482023) (lf 3482023)) (lf 123157785698400))) (node (node (node (lf 1188963496839159814) (lf 16107233392) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3154468903) (lf 9150666024534118629430) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 7305703361494888349704) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3375445) (lf 8191291226307494019142) (lf 3375445) (lf 3375445))) (node (node (lf 1543675923) (lf 1008922871206674456) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 126457528238156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1013431976446263456) (lf 972878683977744396) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 105562176487448)) (node (node (lf 981886983818403978) (lf 1144026466007744540) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4765294659) (lf 131956428636256) (lf 4765294659) (lf 4765294659)) (node (lf 1657386792259289136) (lf 8191048005539336503318) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 102266662117428)) (node (node (lf 10773348927598900822020) (lf 100067638165556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921925) (lf 5903624711100845686792) (lf 44535388921925) (lf 44535388921925)) (node (lf 3326223) (lf 7969741125347505913888) (lf 3326223) (lf 3326223)) (lf 105562176667712)))) (node (node (node (node (lf 1204357) (lf 1008922873824018516) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1008905279020646452) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (node (lf 3309863) (lf 1071944679627227168) (lf 3309863) (lf 3309863))) (node (node (lf 112711552868493) (lf 1080949679992307736) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 136354073100408) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348761) (lf 8781541966586139164680) (lf 53332287348761) (lf 53332287348761)) (lf 3424613)) (node (node (lf 46732801155093) (lf 15033171992) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581243) (lf 126458065109076) (lf 1581243) (lf 1581243)) (node (lf 1892455) (lf 7305604288900155785236) (lf 1892455) (lf 1892455)) (lf 131950724382744)) (node (node (lf 10537312397) (lf 8412724189696705167388) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182403) (lf 104462731952136) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144050661371723958) (lf 7969786155846221561878) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1116991672963498036))) (node (node (node (lf 2483101701) (lf 1106006) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 1144039661758087220) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396716473473078771728) (lf 7674566185375712411656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3408183) (lf 972868785957175334) (lf 3408183) (lf 3408183))) (node (node (lf 1695889) (lf 954862082686615576) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 981901279884902464) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060489179290) (lf 7969660049559096819724) (lf 122060489179290) (lf 122060489179290)) (lf 3408249)) (node (node (lf 47830836387863) (lf 7527046286976412385308) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405495) (lf 15301640278) (lf 106115691405495) (lf 106115691405495)) (node (lf 66528037642343) (lf 7453223277486374420500) (lf 66528037642343) (lf 66528037642343)) (lf 85770967367708)) (node (node (lf 53328528777241) (lf 98967589650476) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106338197510) (lf 91269531746326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140204243271870) (lf 891795196571336726) (lf 140204243271870) (lf 140204243271870)) (lf 1080963975456096310))) (node (node (node (lf 1105927) (lf 1117018060974129252) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 981901279213813814) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 7453232278088559411208) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743))) (node (node (lf 5436088337) (lf 119859652853784) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 125357211287616) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332689952801) (lf 720652913172807692) (lf 53332689952801) (lf 53332689952801)) (lf 9060401163)) (node (node (lf 10330573015638421454868) (lf 9150404801462079504412) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 175926223028256) (lf 15436824678) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144046262788341934) (lf 999900282278887444) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 94567328825388)) (node (node (lf 2885984291) (lf 1116987273641639980) (lf 2885984291) (lf 2885984291)) (node (lf 114362498449544) (lf 5682227753418909384712) (lf 114362498449544) (lf 114362498449544)) (node (lf 3211529) (lf 828755800259641370) (lf 3211529) (lf 3211529)) (lf 1523723))) (node (node (node (lf 106507) (lf 2080903) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1080969476168351808) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 792708308187611144) (lf 118761551708356) (lf 118761551708356)) (node (lf 3490133) (lf 1071967769371410506) (lf 3490133) (lf 3490133))) (node (node (lf 10403094675) (lf 1080980466318344216) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 119860995211348) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 5903633724897170210836) (lf 15369789603) (lf 15369789603)) (lf 116557292929048)) (node (node (lf 18143888236557) (lf 8412670146501176623132) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 126459138850916) (lf 15235342531) (lf 15235342531)) (node (lf 132507124760752) (lf 7010483406417541988374) (lf 132507124760752) (lf 132507124760752)) (lf 918833289358835764)) (node (node (lf 125905692565667) (lf 1080966177230815284) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 7305577260705321746440) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3408153) (lf 7969786161343779700768) (lf 3408153) (lf 3408153)) (lf 1035933476472012864))))) (node (node (node (node (node (lf 90117) (lf 1116998270033264704) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 8855301945472603127860) (lf 12148056197) (lf 12148056197)) (node (lf 114362968260804) (lf 5682272789415183171592) (lf 114362968260804) (lf 114362968260804)) (node (lf 3277083) (lf 972878685319921696) (lf 3277083) (lf 3277083))) (node (node (lf 1269899) (lf 139654083993712) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 14228602964) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 999900281473581064) (lf 52232775721031) (lf 52232775721031)) (lf 3539287)) (node (node (lf 14161207443) (lf 126450683002904) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1080980466318360660) (lf 12953526453) (lf 12953526453)) (node (lf 57731139018789) (lf 7231799298206673846292) (lf 57731139018789) (lf 57731139018789)) (lf 14630871064)) (node (node (lf 1279039888305635340) (lf 1144030864054321180) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412128323) (lf 1144046262049177700) (lf 46734412128323) (lf 46734412128323)) (node (lf 2023603) (lf 8781370837496880168982) (lf 2023603) (lf 2023603)) (lf 119858848129076))) (node (node (node (lf 1597575) (lf 14228217940) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 14631206964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 6272586614173472079880) (lf 13893198023) (lf 13893198023)) (node (lf 3457325) (lf 972878685722574886) (lf 3457325) (lf 3457325))) (node (node (lf 7527046280383705464964) (lf 864785690750451736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 1080989267377651812) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 5682263784414951669772) (lf 66526963769369) (lf 66526963769369)) (lf 3178857)) (node (node (lf 117108525670533) (lf 15301640216) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581229) (lf 17047388244) (lf 1581229) (lf 1581229)) (node (lf 1612349146718330950) (lf 6272613642368306118676) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 774704907143184412)) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 118756651761676) (lf 14295801989) (lf 14295801989)) (node (lf 206716307046488) (lf 972878684648833046) (lf 206716307046488) (lf 206716307046488)) (lf 864791193341919286))) (node (node (node (lf 2483200005) (lf 123159933182048) (lf 2483200005) (lf 2483200005)) (node (lf 101166882259080) (lf 131953475846196) (lf 101166882259080) (lf 101166882259080)) (node (lf 15101206735) (lf 6272631650169745866760) (lf 15101206735) (lf 15101206735)) (node (lf 3350935) (lf 972878685991010346) (lf 3350935) (lf 3350935))) (node (node (lf 1695919) (lf 12080021528) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 119859653034048) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393488019486) (lf 675616916899020812) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3539321)) (node (node (lf 10134634630) (lf 8486276978811053899804) (lf 10134634630) (lf 10134634630)) (node (lf 105015911309487) (lf 1080990361923141718) (lf 105015911309487) (lf 105015911309487)) (node (lf 1957999) (lf 747678908983590932) (lf 1957999) (lf 1957999)) (lf 1035913685531148316)) (node (node (lf 53330676293649) (lf 864785692227010604) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 108862389141536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3187075) (lf 972859989864153110) (lf 3187075) (lf 3187075)) (lf 105565599653952))) (node (node (node (lf 1122439) (lf 15436144742) (lf 1122439) (lf 1122439)) (node (lf 11611185293) (lf 123157516910646) (lf 11611185293) (lf 11611185293)) (node (lf 14698569923) (lf 8781397851398063046664) (lf 14698569923) (lf 14698569923)) (node (lf 3293515) (lf 122058139566174) (lf 3293515) (lf 3293515))) (node (node (lf 14026940557) (lf 1116998268757737496) (lf 14026940557) (lf 14026940557)) (node (lf 170428463505430) (lf 1144040762075037760) (lf 170428463505430) (lf 170428463505430)) (node (lf 123710025179345) (lf 8191102043237306908684) (lf 123710025179345) (lf 123710025179345)) (lf 94567060045848)) (node (node (lf 1270031589472165898) (lf 8412580074508629049372) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 106115691389089) (lf 2080986) (lf 106115691389089) (lf 106115691389089)) (node (lf 1974385) (lf 891794097059708948) (lf 1974385) (lf 1974385)) (lf 11543085067)) (node (node (lf 15235063971) (lf 9150593961442522431532) (lf 15235063971) (lf 15235063971)) (node (lf 1486230763019452426) (lf 6493884492663606050824) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3260685) (lf 8781415875692177211418) (lf 3260685) (lf 3260685)) (lf 136351925231736)))) (node (node (node (node (lf 286731) (lf 1026932874555457612) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 954862082821095476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362968211596) (lf 6272568599774962565128) (lf 114362968211596) (lf 114362968211596)) (node (lf 3440925) (lf 882793494874718240) (lf 3440925) (lf 3440925))) (node (node (lf 24740957921293) (lf 819740897712504856) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452263) (lf 125356808634454) (lf 16040452263) (lf 16040452263)) (node (lf 1540282755513507862) (lf 8191210127429340741640) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3375457)) (node (node (lf 1220629) (lf 17046355992) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780468) (lf 8412724220483030745172) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 195719848296484) (lf 7969669061156398088212) (lf 195719848296484) (lf 195719848296484)) (lf 125353654517784)) (node (node (lf 88521223397517) (lf 1080949679992782876) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940565910645915652) (lf 1144046262183395430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255098540210) (lf 828753600967917590) (lf 135255098540210) (lf 135255098540210)) (lf 1035926877187244039))) (node (node (node (lf 1335443) (lf 14630838358) (lf 1335443) (lf 1335443)) (node (lf 12416589991) (lf 8486511179185817124916) (lf 12416589991) (lf 12416589991)) (node (lf 16040714439) (lf 8191047997842755108872) (lf 16040714439) (lf 16040714439)) (node (lf 3375413) (lf 7453376409769309945894) (lf 3375413) (lf 3375413))) (node (node (lf 385035) (lf 119858310512664) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 139653413290086) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 6272559594774731063308) (lf 16711950553) (lf 16711950553)) (lf 3285391)) (node (node (lf 954862087519248530) (lf 1080990361923141656) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1417373) (lf 1026943867054456918) (lf 1417373) (lf 1417373)) (node (lf 1108016365720846534) (lf 7453205263087864905748) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 819740903416971292)) (node (node (lf 6375596055) (lf 1144040759659118620) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 87970862596116) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905708208312) (lf 8191210135125922136086) (lf 136905708208312) (lf 136905708208312)) (lf 119858982346806))) (node (node (node (lf 13221568645) (lf 1035951068658057312) (lf 13221568645) (lf 13221568645)) (node (lf 837765199746654346) (lf 1144046258827952180) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432081) (lf 8191093033839028895752) (lf 14027432081) (lf 14027432081)) (node (lf 3522881) (lf 972878686393663536) (lf 3522881) (lf 3522881))) (node (node (lf 2214731789) (lf 954863182198259736) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 14631305280) (lf 1482805) (lf 1482805)) (node (lf 140202833862863) (lf 7969687071156861091852) (lf 140202833862863) (lf 140202833862863)) (lf 3383707)) (node (node (lf 48929945346069) (lf 8486313007608072929308) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327662) (lf 2080854) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 132507192058063) (lf 828759098391920660) (lf 132507192058063) (lf 132507192058063)) (lf 1116978478555529244)) (node (node (lf 123708011454609) (lf 112161729380396) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027382921) (lf 118758396592166) (lf 14027382921) (lf 14027382921)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163)) (lf 12483387478))) (node (node (node (lf 1122313) (lf 1117019160754192486) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 131953610063926) (lf 3288719399) (lf 3288719399)) (node (lf 186922882998292) (lf 7453250292487068925960) (lf 186922882998292) (lf 186922882998292)) (node (lf 3178833) (lf 8191327250706466537534) (lf 3178833) (lf 3178833))) (node (node (lf 14027071633) (lf 139651667558424) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 116561923440716) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958062288) (lf 7010555458514021908492) (lf 123709958062288) (lf 123709958062288)) (lf 100064618266648)) (node (node (lf 120409073868947) (lf 9150449837458353291292) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 126458870415456) (lf 106115288670369) (lf 106115288670369)) (node (lf 1657386792662138960) (lf 6272586621870053474326) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 819754097288069172)) (node (node (lf 55528894341157) (lf 17047060524) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 8190984947447971807240) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 3244303) (lf 7305658338692754096160) (lf 3244303) (lf 3244303)) (lf 918839886428602432)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557292945492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 8855392017465150701620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (node (lf 3211559) (lf 7969903254934091546656) (lf 3211559) (lf 3211559))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 125358956822628) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882133) (lf 7969885227341442498568) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 46731190542357) (lf 17047437336) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276699) (lf 9150593983432754987092) (lf 105015911276699) (lf 105015911276699)) (node (lf 125909249589412) (lf 6125012668180596998164) (lf 125909249589412) (lf 125909249589412)) (lf 196619)) (node (node (lf 10537361549) (lf 14631010332) (lf 10537361549) (lf 10537361549)) (node (lf 15369543875) (lf 82472499068936) (lf 15369543875) (lf 15369543875)) (node (lf 17114783975) (lf 7969741119849947774998) (lf 17114783975) (lf 17114783975)) (lf 1080962874132037639))) (node (node (node (lf 1089541) (lf 125353654517846) (lf 1089541) (lf 1089541)) (node (lf 11879620745) (lf 125356405981236) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192781) (lf 7010483398720960593928) (lf 62128917192781) (lf 62128917192781)) (node (lf 3506485) (lf 8781559997477323096102) (lf 3506485) (lf 3506485))) (node (node (lf 1187979) (lf 1080958476085461016) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 139654084378736) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 1237015) (lf 2080792) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 1117015860944044118) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108016365720617126) (lf 6272631656766815633428) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918820095219302428)) (node (node (lf 53328528793625) (lf 1144050655263916060) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687883331) (lf 114359142055956) (lf 56630687883331) (lf 56630687883331)) (node (lf 140204310257855) (lf 7674737329858134196246) (lf 140204310257855) (lf 140204310257855)) (lf 1035927979182309430))) (node (node (node (lf 11074183301) (lf 15301927012) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 981890284097372214) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079633) (lf 828753600028393480) (lf 16175079633) (lf 16175079633)) (node (lf 3162439) (lf 107764488405060) (lf 3162439) (lf 3162439))) (node (node (lf 3288473609) (lf 1523736) (lf 3288473609) (lf 3288473609)) (node (lf 169328347742228) (lf 9150593972437638709312) (lf 169328347742228) (lf 169328347742228)) (node (lf 139653010940110) (lf 7305631306099873546252) (lf 139653010940110) (lf 139653010940110)) (lf 100064618266635)) (node (node (lf 18143619751945) (lf 1144013271868014620) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 15302606948) (lf 1581121) (lf 1581121)) (node (lf 140203773452495) (lf 909828289731313684) (lf 140203773452495) (lf 140203773452495)) (lf 102266125246508)) (node (node (lf 1008911880453062800) (lf 9150539918246993887276) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564237449) (lf 1507432) (lf 14564237449) (lf 14564237449)) (node (lf 3514795) (lf 7305658335394219212826) (lf 3514795) (lf 3514795)) (lf 125356808921188))) (node (node (node (lf 1122437) (lf 16107044875) (lf 1122437) (lf 1122437)) (node (lf 4228243499) (lf 1026926280639807552) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 7453277314084833198088) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391829) (lf 972886378143219782) (lf 3391829) (lf 3391829))) (node (node (lf 1812111379) (lf 1026937269984591896) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709555343520) (lf 101164465848332) (lf 123709555343520) (lf 123709555343520)) (lf 105557411430411)) (node (node (lf 981886983751221386) (lf 954848888681562140) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 132507191877809) (lf 6125039690877872898070) (lf 132507191877809) (lf 132507191877809)) (lf 864790093561856052)) (node (node (lf 11611185315) (lf 9150404814656219037748) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 6124985639985762959368) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162391) (lf 8191102054232423186464) (lf 3162391) (lf 3162391)) (lf 105562445103168)))) (node (node (node (node (lf 1335429) (lf 1008922874092453972) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 12080300084) (lf 12282290339) (lf 12282290339)) (node (lf 14027448523) (lf 675614717875765256) (lf 14027448523) (lf 14027448523)) (node (lf 3326247) (lf 7969759141945038684196) (lf 3326247) (lf 3326247))) (node (node (lf 112710479093893) (lf 1116978477548142616) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 15033909344) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882073) (lf 7674755336560062316552) (lf 66526426882073) (lf 66526426882073)) (lf 3457381)) (node (node (lf 46732801187861) (lf 1080987063388209176) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532085) (lf 8855473099850629562452) (lf 1532085) (lf 1532085)) (node (lf 61029942616135) (lf 7453178241490100633620) (lf 61029942616135) (lf 61029942616135)) (lf 136348502523928)) (node (node (lf 720662262378037388) (lf 8486511165991677591580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 108860778528776) (lf 14295867589) (lf 14295867589)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929)) (lf 139650057429044))) (node (node (node (lf 4630585349) (lf 131950455947350) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 126455917625396) (lf 101166882275492) (lf 101166882275492)) (node (lf 12396716473473078755344) (lf 7969714090555602108424) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3424567) (lf 999890383721447462) (lf 3424567) (lf 3424567))) (node (node (lf 1433739) (lf 98961818288152) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 8486457142587358347328) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 120410617757850) (lf 5903633720499123699724) (lf 120410617757850) (lf 120410617757850)) (lf 3424633)) (node (node (lf 47832447000599) (lf 7822194192156302082076) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117051) (lf 1080989262411497558) (lf 140200686117051) (lf 140200686117051)) (node (lf 66528037642341) (lf 7674584206371291693076) (lf 66528037642341) (lf 66528037642341)) (lf 85771235803164)) (node (node (lf 53330676293661) (lf 100067101294636) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511622) (lf 12349259798) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140204243140798) (lf 8781541974282720559126) (lf 140204243140798) (lf 140204243140798)) (lf 1116992772206690358))) (node (node (node (lf 73735) (lf 139653278367751) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 8265096208204882935862) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8855446076609906966672) (lf 7674593206973476683784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293511) (lf 111063023288394) (lf 3293511) (lf 3293511))) (node (node (lf 5436219409) (lf 1026926274868150296) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 8855464081656258527296) (lf 1499191) (lf 1499191)) (node (lf 1585320401457315920) (lf 7010501415318493364236) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136348502523915)) (node (node (lf 10330573015638421454856) (lf 1008908581582143516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 175926222913568) (lf 1080990369036763238) (lf 175926222913568) (lf 175926222913568)) (node (lf 1080995317645164718) (lf 101165002719252) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026915282100977708)) (node (node (lf 2886000675) (lf 1008926174841929772) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 5903588682303826657288) (lf 118760544960648) (lf 118760544960648)) (node (lf 3227913) (lf 7010528444612839030810) (lf 3227913) (lf 3227913)) (lf 1523851))) (node (node (node (lf 221195) (lf 2080779) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 139650863153216) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 855785093397463048) (lf 118761551708308) (lf 118761551708308)) (node (lf 3539285) (lf 999913473465630800) (lf 3539285) (lf 3539285))) (node (node (lf 12013707411) (lf 1117009263874179096) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 1008922871206690900) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504007363) (lf 6051207677487115059220) (lf 15504007363) (lf 15504007363)) (lf 116557561364504)) (node (node (lf 15944730714125) (lf 8486457122796149047324) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1144040764490956900) (lf 14161633475) (lf 14161633475)) (node (lf 132507124760752) (lf 7305631311597431685142) (lf 132507124760752) (lf 132507124760752)) (lf 954862086109429812)) (node (node (lf 125906229436579) (lf 981890283963154484) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495237412451287052) (lf 7453151213295266594824) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3490073) (lf 792721502327144480) (lf 3490073) (lf 3490073)) (lf 1035933476740448320))))) (node (node (node (node (node (lf 155653) (lf 139650862735424) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 1144019870548492340) (lf 15369412773) (lf 15369412773)) (node (lf 936861435992506508) (lf 5903633718300100444168) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3293467) (lf 999900283084193824) (lf 3293467) (lf 3293467))) (node (node (lf 1400971) (lf 139654620831864) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1080980471284629588) (lf 12819226795) (lf 12819226795)) (node (lf 48934106488855) (lf 101164197412872) (lf 48934106488855) (lf 48934106488855)) (lf 3162463)) (node (node (lf 12013756563) (lf 704536) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184565) (lf 1117009263874195540) (lf 136902151184565) (lf 136902151184565)) (node (lf 195720049893444) (lf 7305586274501646270484) (lf 195720049893444) (lf 195720049893444)) (lf 123154362794008)) (node (node (lf 1279038238836817932) (lf 1008892084881113116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859795) (lf 6125057705276382412822) (lf 1859795) (lf 1859795)) (lf 119858848161844))) (node (node (node (lf 1204363) (lf 1080980467862077524) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 1080983769416859700) (lf 11879637157) (lf 11879637157)) (node (lf 14966972619) (lf 6493947543058389352456) (lf 14966972619) (lf 14966972619)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801))) (node (node (lf 7527046286980976582794) (lf 918828887084204056) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 139653279072356) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 5903624713299868942348) (lf 15101272277) (lf 15101272277)) (lf 3228009)) (node (node (lf 117110136348821) (lf 1080989262411497496) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581213) (lf 9150666041026793046100) (lf 1581213) (lf 1581213)) (node (lf 1612349146718330918) (lf 828750302298767380) (lf 1612349146718330918) (lf 1612349146718330918)) (lf 810733703893778460)) (node (node (lf 4228112411) (lf 1144039660147474460) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 9396092940) (lf 15369543813) (lf 15369543813)) (node (lf 136905775325369) (lf 999900282413105174) (lf 136905775325369) (lf 136905775325369)) (lf 918834388870463542))) (node (node (node (lf 9463472261) (lf 1785867) (lf 9463472261) (lf 9463472261)) (node (lf 10994466657705893576714) (lf 136351522422836) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16174948559) (lf 6493992579054663139336) (lf 16174948559) (lf 16174948559)) (node (lf 3408193) (lf 101166479114282) (lf 3408193) (lf 3408193))) (node (node (lf 927837190414745734) (lf 1080962874132037656) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550824099) (lf 139650862334016) (lf 12550824099) (lf 12550824099)) (node (lf 1576312652513787934) (lf 6272586616372495335436) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3187075)) (node (node (lf 12215050374) (lf 94568469331996) (lf 12215050374) (lf 12215050374)) (node (lf 140200551866551) (lf 139653412601942) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129856897071) (lf 6494019607249497178132) (lf 62129856897071) (lf 62129856897071)) (lf 10469212171)) (node (node (lf 87045020344130017658339344) (lf 8265006130714777223212) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027382981) (lf 10738270240) (lf 14027382981) (lf 14027382981)) (node (lf 3195139) (lf 999881587628425238) (lf 3195139) (lf 3195139)) (lf 116560715898964))) (node (node (node (lf 1237127) (lf 15435874315) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 125356540198966) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 6494019600652427411464) (lf 14698569875) (lf 14698569875)) (node (lf 3342667) (lf 1071978769453793374) (lf 3342667) (lf 3342667))) (node (node (lf 10805715081) (lf 139650862153752) (lf 10805715081) (lf 10805715081)) (node (lf 170427993604118) (lf 131954281152576) (lf 170427993604118) (lf 170427993604118)) (node (lf 123710025179297) (lf 828755799320117260) (lf 123710025179297) (lf 123710025179297)) (lf 94567328481304)) (node (node (lf 1270031589404983306) (lf 8486367050803601473564) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691323553) (lf 125359358771296) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856913457) (lf 999880488116797460) (lf 62129856913457) (lf 62129856913457)) (lf 11543863340)) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 7305541231908302716936) (lf 120410416455883) (lf 120410416455883)) (node (lf 3293453) (lf 8191210137324945391642) (lf 3293453) (lf 3293453)) (lf 17047175303)))) (node (node (node (node (lf 548875) (lf 1080976070084001868) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8412670159695316156468) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 6493929528659879837704) (lf 5436465223) (lf 5436465223)) (node (lf 3244321) (lf 7969885240535582031904) (lf 3244321) (lf 3244321))) (node (node (lf 42334217805837) (lf 954848888546885656) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 1523798) (lf 16040583343) (lf 16040583343)) (node (lf 1540279456911376406) (lf 7305793433487435923464) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3408225)) (node (node (lf 46730922074131) (lf 125358956118040) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819325107) (lf 8486511196778003169364) (lf 12819325107) (lf 12819325107)) (node (lf 125909316706469) (lf 8191029990041315360788) (lf 125909316706469) (lf 125909316706469)) (lf 126452897726488)) (node (node (lf 10805813403) (lf 1116978477548617756) (lf 10805813403) (lf 10805813403)) (node (lf 11953940565911115702276) (lf 136355548954736) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17114800375) (lf 7231871356900223533078) (lf 17114800375) (lf 17114800375)) (lf 1035926879402246196))) (node (node (node (lf 1597587) (lf 123154362794070) (lf 1597587) (lf 1597587)) (node (lf 11879637129) (lf 123157382692916) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 6125039683181291503624) (lf 16040845519) (lf 16040845519)) (node (lf 3391797) (lf 7674737338654227218470) (lf 3391797) (lf 3391797))) (node (node (lf 385031) (lf 1008900880973791256) (lf 385031) (lf 385031)) (node (lf 11879686289) (lf 16107651184) (lf 11879686289) (lf 11879686289)) (node (lf 136354476007636) (lf 6493920523659648335884) (lf 136354476007636) (lf 136354476007636)) (lf 3309935)) (node (node (lf 954862087049461892) (lf 139653412601880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864793395117523100) (lf 1035951066443415638) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 1108016365720846502) (lf 7969714097152671875092) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102265051471900)) (node (node (lf 6375858207) (lf 131951865233436) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 90169885884436) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711876792) (lf 855766399552307222) (lf 16711876792) (lf 16711876792)) (lf 1008906381149601846))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 954865387798429750) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 132506252353741) (lf 8781388844198808289288) (lf 132506252353741) (lf 132506252353741)) (node (lf 3547567) (lf 101166881767472) (lf 3547567) (lf 3547567))) (node (node (lf 3288473613) (lf 1008906378532012056) (lf 3288473613) (lf 3288473613)) (node (lf 20669964324) (lf 8412724209487914467392) (lf 20669964324) (lf 20669964324)) (node (lf 140202699612367) (lf 6272613637970259607564) (lf 140202699612367) (lf 140202699612367)) (lf 9059893259)) (node (node (lf 18143619768329) (lf 98966515908636) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019871287689390) (lf 1117024657037197398) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 132507192058031) (lf 7969786154746709934100) (lf 132507192058031) (lf 132507192058031)) (lf 139648446816284)) (node (node (lf 105563922071696) (lf 954857684774584364) (lf 105563922071696) (lf 105563922071696)) (node (lf 14564253833) (lf 12349423658) (lf 14564253833) (lf 14564253833)) (node (lf 3326211) (lf 7305631313796454940698) (lf 3326211) (lf 3326211)) (lf 14631256075))) (node (node (node (lf 9739988966106397196292) (lf 139653412872294) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 8191120055436793167880) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244369) (lf 909835983359918150) (lf 3244369) (lf 3244369))) (node (node (lf 14027202705) (lf 116554004594712) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 139651667640396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709958062240) (lf 7969786150348663422988) (lf 123709958062240) (lf 123709958062240)) (lf 12483354648)) (node (node (lf 837755303000948874) (lf 1144019868937879580) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 869299194036617376) (lf 8855473106447699329120) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1657386792662138928) (lf 7010456384819777716246) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 819754097556504628)) (node (node (lf 55528894275589) (lf 1144050656337657900) (lf 55528894275589) (lf 55528894275589)) (node (lf 981897982089117834) (lf 5534689829625983565832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3260687) (lf 7453232291282698944544) (lf 3260687) (lf 3260687)) (lf 954868683179196480)))) (node (node (node (node (lf 1106053) (lf 116557561380948) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 9150539922645040398388) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 7453160220494521352200) (lf 6375989323) (lf 6375989323)) (node (lf 3227943) (lf 8191327234213792120864) (lf 3227943) (lf 3227943))) (node (node (lf 112709673787525) (lf 1035913683047514136) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 1786042) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106603545) (lf 8191246156226359771144) (lf 48934106603545) (lf 48934106603545)) (lf 3539297)) (node (node (lf 29138736029701) (lf 1026943867054456856) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015911211163) (lf 125358553464916) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909249589412) (lf 6272586620770541846548) (lf 125909249589412) (lf 125909249589412)) (lf 1138712)) (node (node (lf 88521223348365) (lf 1080983767806246940) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 87970057289736) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114783927) (lf 8191102048734865047574) (lf 17114783927) (lf 17114783927)) (lf 1080962874132037643))) (node (node (node (lf 872488965) (lf 126452897726550) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 8855464075059188760628) (lf 12416491657) (lf 12416491657)) (node (lf 12396644407632502292496) (lf 7305631303900850290696) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3522869) (lf 8191291208715307974694) (lf 3522869) (lf 3522869))) (node (node (lf 1187975) (lf 1116987273641295896) (lf 1187975) (lf 1187975)) (node (lf 16174817457) (lf 139654621249656) (lf 16174817457) (lf 16174817457)) (node (lf 122060489244874) (lf 7453151215494289850380) (lf 122060489244874) (lf 122060489244874)) (lf 3252619)) (node (node (lf 47830433718291) (lf 6641602571436743295004) (lf 47830433718291) (lf 47830433718291)) (node (lf 1432179870104141854) (lf 139653009899606) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 62129454243941) (lf 6493992585651732906004) (lf 62129454243941) (lf 62129454243941)) (lf 954848891969896476)) (node (node (lf 53330676293663) (lf 7527082324569524437036) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687948871) (lf 118757188632596) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203773386943) (lf 7969885235038023893014) (lf 140203773386943) (lf 140203773386943)) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 15301640203) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 105565330604086) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206673) (lf 7231871349203642138632) (lf 15101206673) (lf 15101206673)) (node (lf 3211591) (lf 999907981276201030) (lf 3211591) (lf 3211591))) (node (node (lf 5435957257) (lf 131953878499352) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 1144037463540105280) (lf 99517816152213) (lf 99517816152213)) (node (lf 139652943790286) (lf 7453205258689818394636) (lf 139652943790286) (lf 139652943790286)) (lf 12483354635)) (node (node (lf 48929945329673) (lf 7822239228152575868956) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356162593) (lf 1080989269525135460) (lf 35738356162593) (lf 35738356162593)) (node (lf 140203773452463) (lf 936849887495585812) (lf 140203773452463) (lf 140203773452463)) (lf 864785695783780396)) (node (node (lf 123158188531856) (lf 1008900880974135340) (lf 123158188531856) (lf 123158188531856)) (node (lf 14564335753) (lf 14496366680) (lf 14564335753) (lf 14564335753)) (node (lf 3547567) (lf 8191102050933888303130) (lf 3547567) (lf 3547567)) (lf 126456320581734))) (node (node (node (lf 1187977) (lf 16644104312) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 1035933479894564928) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 7674638242969750470664) (lf 117112149942421) (lf 117112149942421)) (node (lf 3424597) (lf 999907975907491910) (lf 3424597) (lf 3424597))) (node (node (lf 1812127763) (lf 1035944469373550616) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 17047322700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 1071957875780075532) (lf 15504023779) (lf 15504023779)) (lf 105562444922904)) (node (node (lf 1286173) (lf 981901277468983324) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 17047486560) (lf 13624713411) (lf 13624713411)) (node (lf 16175186128) (lf 6493974572352735019030) (lf 16175186128) (lf 16175186128)) (lf 864790088797028363)) (node (node (lf 12148056227) (lf 1026922981702271028) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 828743704423596040) (lf 42336231399437) (lf 42336231399437)) (node (lf 3277079) (lf 747685506053357600) (lf 3277079) (lf 3277079)) (lf 119859653435456)))) (node (node (node (node (lf 1597573) (lf 1026937272333533268) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 1080962874132316212) (lf 12282355879) (lf 12282355879)) (node (lf 14027448519) (lf 5903651732698609958920) (lf 14027448519) (lf 14027448519)) (node (lf 3195179) (lf 7010555471708161441828) (lf 3195179) (lf 3195179))) (node (node (lf 112711552966797) (lf 139648445939736) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161333678124) (lf 1080987068354396256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526963769429) (lf 8191264170624869285896) (lf 66526963769429) (lf 66526963769429)) (lf 3506533)) (node (node (lf 46732801122309) (lf 1117015860944044056) (lf 46732801122309) (lf 46732801122309)) (node (lf 1532077) (lf 1144040763417215060) (lf 1532077) (lf 1532077)) (node (lf 61029942616103) (lf 7969687075554907602964) (lf 61029942616103) (lf 61029942616103)) (lf 136348770959384)) (node (node (lf 2214846491) (lf 123155772080156) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 122054918258696) (lf 15369609413) (lf 15369609413)) (node (lf 206716307046488) (lf 882806692101259286) (lf 206716307046488) (lf 206716307046488)) (lf 102266796302390))) (node (node (node (lf 1409392645) (lf 131950724382806) (lf 1409392645) (lf 1409392645)) (node (lf 96768164659336) (lf 8855473082258443518004) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027448525) (lf 8191075019440519381000) (lf 14027448525) (lf 14027448525)) (node (lf 3522871) (lf 8781650069469870669862) (lf 3522871) (lf 3522871))) (node (node (lf 1695883) (lf 1008905279020367896) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 116561118134336) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 6124994649384040972300) (lf 1826911) (lf 1826911)) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 981879287236100124) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691372719) (lf 1117018059967332438) (lf 106115691372719) (lf 106115691372719)) (node (lf 13282196226605860044900) (lf 7305658332095684329492) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 119857237549084)) (node (node (lf 35736342700049) (lf 9150404810258172526636) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 108861718052886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203706269886) (lf 8191291199919214952470) (lf 140203706269886) (lf 140203706269886)) (lf 1116992772475125814))) (node (node (node (lf 188423) (lf 139653278654564) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 116560447045686) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698586323) (lf 7969741112153366380552) (lf 14698586323) (lf 14698586323)) (node (lf 3342663) (lf 114361558171728) (lf 3342663) (lf 3342663))) (node (node (lf 9731940489) (lf 1035933474257109016) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1144039662563393600) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315872) (lf 7969732107153134878732) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 17046757387)) (node (node (lf 10330573015638421438472) (lf 1026922980091658268) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953575609) (lf 139653413552230) (lf 12953575609) (lf 12953575609)) (node (lf 1144046262788145326) (lf 7969849205141493235732) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1026915282369413164)) (node (node (lf 11208532131) (lf 14631141420) (lf 11208532131) (lf 11208532131)) (node (lf 118761216065672) (lf 6051162634893771505672) (lf 118761216065672) (lf 118761216065672)) (node (lf 3293449) (lf 7305676349792728727578) (lf 3293449) (lf 3293449)) (lf 131953878687856))) (node (node (node (lf 352267) (lf 1117024658043895920) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 13691732044) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 891813890416492552) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3359063) (lf 1071975465952804952) (lf 3359063) (lf 3359063))) (node (node (lf 14161191059) (lf 139652204494872) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 1026937269984608340) (lf 12953526455) (lf 12953526455)) (node (lf 15504007331) (lf 6124994653782087483412) (lf 15504007331) (lf 15504007331)) (lf 9060401176)) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 131956697071716) (lf 15235375299) (lf 15235375299)) (node (lf 16174940336) (lf 7969714098252183502870) (lf 16174940336) (lf 16174940336)) (lf 954862086377865268)) (node (node (lf 12148121765) (lf 8412580087702768582708) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 7969660047360073564168) (lf 114912724082885) (lf 114912724082885)) (node (lf 3522841) (lf 855785095008075808) (lf 3522841) (lf 3522841)) (lf 12886007872))))) (node (node (node (node (node (lf 286725) (lf 112159514869836) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 112162266251316) (lf 15369281669) (lf 15369281669)) (node (lf 114362968260748) (lf 6051207670890045292552) (lf 114362968260748) (lf 114362968260748)) (node (lf 3326235) (lf 101165808025632) (lf 3326235) (lf 3326235))) (node (node (lf 1663115) (lf 139654620864632) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 1117009268303659092) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (lf 3244383)) (node (node (lf 14161240211) (lf 131948912230424) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 139652204511316) (lf 16711622837) (lf 16711622837)) (node (lf 195720049893412) (lf 7453160227091591118868) (lf 195720049893412) (lf 195720049893412)) (lf 123154631229464)) (node (node (lf 1279039888305586188) (lf 1035913683047989276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953940565911115702338) (lf 136354877866086) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1859763) (lf 7305649325995941199894) (lf 1859763) (lf 1859763)) (lf 1008905281637974068))) (node (node (node (lf 1335435) (lf 1117009264881107028) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 139652607934516) (lf 12416508069) (lf 12416508069)) (node (lf 16040714443) (lf 7305604282303086018568) (lf 16040714443) (lf 16040714443)) (node (lf 3244337) (lf 101166210678822) (lf 3244337) (lf 3244337))) (node (node (lf 7527046286980775231620) (lf 954857684640038936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 15436562534) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930389) (lf 6051198665889813790732) (lf 136904298930389) (lf 136904298930389)) (lf 3309929)) (node (node (lf 810733704834072708) (lf 139653278367768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482925) (lf 1785942) (lf 1482925) (lf 1482925)) (node (lf 131407143526599) (lf 7010483405318030360596) (lf 131407143526599) (lf 131407143526599)) (lf 810733704162213916)) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 82473304375316) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712122584) (lf 101165136936982) (lf 16712122584) (lf 16712122584)) (lf 954863185621057590))) (node (node (node (lf 10000343173) (lf 1785995) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 17047126068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206733) (lf 7305649318299359805448) (lf 15101206733) (lf 15101206733)) (node (lf 3440961) (lf 1071957877793341482) (lf 3440961) (lf 3440961))) (node (node (lf 1187857) (lf 1116991671687872536) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1008926176184107072) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195727) (lf 7010456379322219577356) (lf 123710025195727) (lf 123710025195727)) (lf 3219847)) (node (node (lf 18143619768341) (lf 6715425576528734748700) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866543) (lf 16107044950) (lf 140200551866543) (lf 140200551866543)) (node (lf 13503521126143398363182) (lf 828755799856988180) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080949681536499740)) (node (node (lf 123705863938193) (lf 105564659515436) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253893) (lf 130852622024736) (lf 14564253893) (lf 14564253893)) (node (lf 3219847) (lf 1071939182069088278) (lf 3219847) (lf 3219847)) (lf 116560715931732))) (node (node (node (lf 1368199) (lf 15436177510) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9150611981338590085174) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 7010528434717234380808) (lf 1744981) (lf 1744981)) (node (lf 3440973) (lf 130854232637544) (lf 3440973) (lf 3440973))) (node (node (lf 14026940553) (lf 112155958018072) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 136352327729216) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025113761) (lf 7453250294686092181516) (lf 123710025113761) (lf 123710025113761)) (lf 98965106622488)) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526433) (lf 8855464099248444571744) (lf 12953526433) (lf 12953526433)) (node (lf 62129856716849) (lf 5903651740395191353366) (lf 62129856716849) (lf 62129856716849)) (lf 1116987274648551468)) (node (node (lf 15235113123) (lf 8855473077860397006892) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 7453115184498247565320) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162383) (lf 6125057710773940551712) (lf 3162383) (lf 3162383)) (lf 17047175179)))) (node (node (node (node (lf 286739) (lf 1117004866834595916) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 8486457135990288580660) (lf 56628540137507) (lf 56628540137507)) (node (lf 6376005711) (lf 828744803935240200) (lf 6376005711) (lf 6376005711)) (node (lf 3195173) (lf 8191246169420499304480) (lf 3195173) (lf 3195173))) (node (node (lf 80999653353768227677749252) (lf 85767678558232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 131953878499414) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 882780300735184904) (lf 1777753) (lf 1777753)) (lf 3440993)) (node (node (lf 46732801122323) (lf 1785880) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325099) (lf 123159530176596) (lf 12819325099) (lf 12819325099)) (node (lf 15369781444) (lf 675621314945531924) (lf 15369781444) (lf 15369781444)) (lf 126453166161944)) (node (node (lf 86322065875085) (lf 139648446414876) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931139) (lf 17047617648) (lf 13758931139) (lf 13758931139)) (node (lf 16712130791) (lf 7305658333195195957270) (lf 16712130791) (lf 16712130791)) (lf 12080701492))) (node (node (node (lf 1597603) (lf 123154631229526) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 8855446060660679245876) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 6493974564656153624584) (lf 1712209) (lf 1712209)) (node (lf 3424565) (lf 8191246172719034187814) (lf 3424565) (lf 3424565))) (node (node (lf 647215) (lf 1035922479140667416) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 16644522104) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066955) (lf 7010429357724455305228) (lf 122610245066955) (lf 122610245066955)) (lf 3441009)) (node (node (lf 7822230220957683957892) (lf 16107044888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 15033172054) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 8191075026037589147668) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 102265051504668)) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 12349243412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140204310388959) (lf 7305793441184017317910) (lf 140204310388959) (lf 140204310388959)) (lf 1026920779927552054))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 12483739702) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 6272640657369000624136) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195205) (lf 1071957878195994672) (lf 3195205) (lf 3195205))) (node (node (lf 5435957261) (lf 12214255640) (lf 5435957261) (lf 5435957261)) (node (lf 20669964308) (lf 123158187999296) (lf 20669964308) (lf 20669964308)) (node (lf 123160269373646) (lf 828750301761896460) (lf 123160269373646) (lf 123160269373646)) (lf 85770966892555)) (node (node (lf 48930482233367) (lf 8855247889082935050268) (lf 48930482233367) (lf 48930482233367)) (node (lf 1144019871287656622) (lf 139653010899040) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140203907735759) (lf 882806691967041556) (lf 140203907735759) (lf 140203907735759)) (lf 139648446849052)) (node (node (lf 123156108116112) (lf 8265096202707324796972) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564335813) (lf 12349472816) (lf 14564335813) (lf 14564335813)) (node (lf 3449251) (lf 7969714100451206758426) (lf 3449251) (lf 3449251)) (lf 14631256203))) (node (node (node (lf 1188959098322862084) (lf 139653412905062) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449485359) (lf 17047142454) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 8781415865796572561416) (lf 186922681532436) (lf 186922681532436)) (node (lf 3342673) (lf 8781560015069509140550) (lf 3342673) (lf 3342673))) (node (node (lf 1204243) (lf 119860995194904) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 125358016593996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709957996704) (lf 891813890684928012) (lf 123709957996704) (lf 123709957996704)) (lf 12483387416)) (node (node (lf 981870491076804746) (lf 112160655638556) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1144040764222521440) (lf 1597507) (lf 1597507)) (node (lf 1657386792661942320) (lf 7305604289999667413014) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 102266662084660)) (node (node (lf 10773132750418740527108) (lf 7822239241346715402292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 5682263782215928414216) (lf 1679437) (lf 1679437)) (node (lf 3293455) (lf 7674593220167616217120) (lf 3293455) (lf 3293455)) (lf 954868683447631936)))) (node (node (node (node (lf 1138821) (lf 119860995612756) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1144030865664933940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (node (lf 3260711) (lf 972865487422292000) (lf 3260711) (lf 3260711))) (node (node (lf 112710479126669) (lf 10469212184) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446957) (lf 131956026589296) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769431) (lf 891787499989942280) (lf 66526963769431) (lf 66526963769431)) (lf 3391845)) (node (node (lf 46730922074117) (lf 1035951066443415576) (lf 46730922074117) (lf 46730922074117)) (node (lf 855786745484361882) (lf 1144039663905570900) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369535652) (lf 7010456383720266088468) (lf 15369535652) (lf 15369535652)) (lf 131950455947288)) (node (node (lf 10805813389) (lf 139652607737884) (lf 10805813389) (lf 10805813389)) (node (lf 125907840311491) (lf 91268592222216) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781943) (lf 747680008495218710) (lf 16577781943) (lf 16577781943)) (lf 1116991672695062580))) (node (node (node (lf 1409359877) (lf 126453166162006) (lf 1409359877) (lf 1409359877)) (node (lf 12416589961) (lf 9150611980239078457396) (lf 12416589961) (lf 12416589961)) (node (lf 12396716465226540220432) (lf 7453205256490795139080) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031))) (node (node (lf 1433745) (lf 819754091852234776) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 112163071557696) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244826) (lf 7674512144379207122956) (lf 122060489244826) (lf 122060489244826)) (lf 3375481)) (node (node (lf 30238650343447) (lf 7084324429206577840156) (lf 30238650343447) (lf 30238650343447)) (node (lf 1432179319744348190) (lf 1035953265466703958) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 66527500755045) (lf 828752501322055700) (lf 66527500755045) (lf 66527500755045)) (lf 954848892238331932)) (node (node (lf 35736342732825) (lf 7822230229749414133804) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027664488512300269574) (lf 87970996813846) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140204243271902) (lf 8191246163922941165590) (lf 140204243271902) (lf 140204243271902)) (lf 12214951990))) (node (node (node (lf 13221798021) (lf 1080989263955099748) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 954863182332723254) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948497) (lf 7305658325498614562824) (lf 16174948497) (lf 16174948497)) (node (lf 3227975) (lf 108864000032838) (lf 3227975) (lf 3227975))) (node (node (lf 3288604689) (lf 136351925075992) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 8486529200181396406336) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843297) (lf 7969714092754625363980) (lf 1843297) (lf 1843297)) (lf 116557292929035)) (node (node (lf 48930482233353) (lf 100066027552796) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028272) (lf 139653279334500) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144046262788341966) (lf 972878684514615316) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 94567060389932)) (node (node (lf 2617548835) (lf 11543429164) (lf 2617548835) (lf 2617548835)) (node (lf 118761216065732) (lf 5534653800828964536328) (lf 118761216065732) (lf 118761216065732)) (node (lf 3178761) (lf 6494019610548032061466) (lf 3178761) (lf 3178761)) (lf 1523847))) (node (node (node (lf 1138699) (lf 16644137080) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 12886425664) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 7969786148149640167432) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473749) (lf 8781650087062056714310) (lf 3473749) (lf 3473749))) (node (node (lf 10134659219) (lf 14227767320) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1144050658485141580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 5682272796012252938260) (lf 15369789635) (lf 15369789635)) (lf 112159514787864)) (node (node (lf 18143888236565) (lf 8265096193911231774748) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 9150666047623862812768) (lf 13624729795) (lf 13624729795)) (node (lf 16175186096) (lf 828750302432985110) (lf 16175186096) (lf 16175186096)) (lf 864790093830291508)) (node (node (lf 15369281699) (lf 12483723316) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 7010429355525432049672) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293463) (lf 7305676353091263610912) (lf 3293463) (lf 3293463)) (lf 1008911878976176192)))) (node (node (node (node (lf 1204359) (lf 1035944471588290644) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1116991671688151092) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 6051225685288554807304) (lf 14966989007) (lf 14966989007)) (node (lf 3309867) (lf 7969786163542802956324) (lf 3309867) (lf 3309867))) (node (node (lf 6346382602072256233604) (lf 810742494416699416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 1035953271103864932) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 8191327221019652587528) (lf 53332287332377) (lf 53332287332377)) (lf 3539301)) (node (node (lf 117108525670547) (lf 139653009899544) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532061) (lf 131955623329876) (lf 1532061) (lf 1532061)) (node (lf 57731273252903) (lf 6051252713483388846100) (lf 57731273252903) (lf 57731273252903)) (lf 17046757400)) (node (node (lf 2214846487) (lf 9150593952646429409308) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 81373255860236) (lf 13758931077) (lf 13758931077)) (node (lf 25233924200) (lf 891813891356016662) (lf 25233924200) (lf 25233924200)) (lf 102266796335158))) (node (node (node (lf 2483134469) (lf 136348502523990) (lf 2483134469) (lf 2483134469)) (node (lf 101166211170440) (lf 9150620987438333214772) (lf 101166211170440) (lf 101166211170440)) (node (lf 123709085573325) (lf 720650714149552136) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244351) (lf 7969786166841337839658) (lf 3244351) (lf 3244351))) (node (node (lf 1433735) (lf 1026919677798285336) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 8855392024062220468288) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001999) (lf 6493929530858903093260) (lf 53332690001999) (lf 53332690001999)) (lf 3473785)) (node (node (lf 84023517546408279781031942) (lf 8264916049926136627228) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117047) (lf 139653278367830) (lf 140200686117047) (lf 140200686117047)) (node (lf 1621357445551800420) (lf 7969741118750436147220) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1026906486276390940)) (node (node (lf 53328528744465) (lf 119859251085356) (lf 53328528744465) (lf 53328528744465)) (node (lf 15503777987) (lf 91270202834976) (lf 15503777987) (lf 15503777987)) (node (lf 1148553160883421374) (lf 936831192845123606) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 139650191646774))) (node (node (node (lf 319495) (lf 139653278367755) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 12214517814) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 8191102041038283653128) (lf 14295916739) (lf 14295916739)) (node (lf 3195211) (lf 999917876880851032) (lf 3195211) (lf 3195211))) (node (node (lf 10805715085) (lf 12885426200) (lf 10805715085) (lf 10805715085)) (node (lf 1396149973036613654) (lf 126456722931776) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 12986944728738332016672) (lf 738667311682322444) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 85770966892568)) (node (node (lf 1269787) (lf 12483526684) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 16107913328) (lf 12953575601) (lf 12953575601)) (node (lf 9372026984762097385646) (lf 7453367392674450538516) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1035922481624170540)) (node (node (lf 11476967587) (lf 1080983768879988780) (lf 11476967587) (lf 11476967587)) (node (lf 118761216049288) (lf 6124949611188743929864) (lf 118761216049288) (lf 118761216049288)) (node (lf 3326217) (lf 7453250302382673575962) (lf 3326217) (lf 3326217)) (lf 136351925198968))) (node (node (node (lf 614411) (lf 1117024658312331376) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 119860996030548) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 936849886690279432) (lf 117112082825364) (lf 117112082825364)) (node (lf 3408215) (lf 1071978764487688286) (lf 3408215) (lf 3408215))) (node (node (lf 10403111059) (lf 14630436888) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 1035944469373567060) (lf 136902151184567) (lf 136902151184567)) (node (lf 1035953273856082082) (lf 6272568606372032331796) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 9328836632)) (node (node (lf 10477894764999764770828) (lf 8855392004271011168284) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2023651) (lf 8191075027137100775446) (lf 2023651) (lf 2023651)) (lf 98965106901044)) (node (node (lf 11611185285) (lf 8486367063997741006900) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 8191020976244990836744) (lf 114912724082829) (lf 114912724082829)) (node (lf 3162395) (lf 882806692772347936) (lf 3162395) (lf 3162395)) (lf 12885426187))))))
set_option maxRecDepth 524288 in
private def p23665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da2facedf042904f616e813d0bea084a794c54f0b6d3c9e27381d49e4b03d40b04f2380ca0312790c4e703a53c7e13f8f109e3b0dc41db4eeb88321a9a76dc4290785179612a85e49d370b34316864506ad10de32684368d8b1b141a546c983c2082a363cedf0cad176e2ed806e8d8b0a342db441d883a0f0a35ec4530af91ad6224857c84c7013c06f82630d67065c04f46ad8b6a0a341a745e5811e179412246a9834e193217ac5d70bfe0582176c2ed0b060bd22e3c1a70b8d1a9e02f8e9a8163017c05845c984d617222e1c0610b851a9620a8eea8be7067c2f9406f80b601ba109c05f0425024e03c809282c301ec0b0416580f605921dcc0610771023e03c808e876f01841db43bd80c20ef21ddc0610775058e03d8162842f017c10b421980be086209fc05d027d024603c809087c701fc1f146818d7a1a0231dc6bd0c751a6635e86988c431b2431046098d921822349c6b50d4919363628eda8b831b142e0464b8c9a192a31ac64d0c6917f632685fc8d231a4c34846798d2619e2350c6b30d4119a635986688d371acc34d46438c861aa2337c6430cdd194632186508d131a24356464f8d121a9a2e2c6c70b89183e363864e8b9b1b1c30740138b9a004a2e2c5c5002517062e0801280db034402d806c8caf017c32b4f1b8b1e3b3a0f3c08503cd3abe0428eae9d63021475842d580a60b52053c081014d028e04080a287d3021c1f4422380ce088a127c085049d091e042824684930214124424b810a092a747c0851d1d0936042824c81430204050409f8102027a052c08101493a260418e8882df020c0b7416d810605b278cc58f0b4d3a060338e80838b0a3477b406d838a01b25fdcbfb02f62f9a311c6b30c45050603281408c8319040bc81771969190666a817b1a5505160328144827b069402f82dd02790cde32083369e2f13940e743c380d20f0a320c6890c813c562c085ba8ccb190c3324f138892100a2ffc6c50bfd3a460428e90842b017c10a4f1181da3c3e20f80c49daf0aa40624e9f8ca6175a32fc6010ca902c674f80b08caf09c476b45eb8caa1b1c32f43eb810e0faa2f3c05b0162179c36285d700de001c74d42b185620312004c0b10bce17ac36286b50bae195c00483b687db021c1f64f0d80ce09f40624009801201ba335c41f09a9172606984190a3e172221bc66b086d3c2e070857c8be317c40584ee78162179c36285d700dd172602d85c89db7179c0584e9b9db6085230cc0531d3517de2ed862680e3016c03845f3829a0344135805b0bee1a2430c8213001e001c2f945f780b617742fb8ee69d3f3a7c10c4617802602c430b85c48c3f1a2430f4f0981ee050a783c2810ac1050e03281428cbb190c32e45e98bd202c2782c2810ae91836780835a838b18340e2413d81ea04f2781c27f0699091603e82448bcb187c34485e49dab020407082611da93c0635d86469dff23dc4618a110226253247bc8f7022204644be48f791ee046c44b45d38ba619e277ecea909b91aee35e86ba8bdf17bc05846738d9219ca77dce8b14bd3be629b8e8c8d57037c3554ef78842031277ac28f0481172e06e85ca8c2b1ad430a460d8c1a176e35a85da9de703ac27481d49ddb0b34764cec90b3d178636385e08c4b189414f4ed5809e027a30ec6c70c393a7e74f86148c23017c77645cb8102011404f45c38c2218642e185cb0bae196c76a4ef18bd602c22e4c0b10bce17ac2e185c90bae195c76aced500dd3bbe35a86569ddb076c10a4eeb86e6121c1de4ee9818a00940a14ee780da001409e4ee5810e3b8e20d80c48bdb17b40584e9f8d6a17aa2f6c5ed1d3e04f2314c5cb0c513b5600483b88d5702040ca8ed48b8f01742e346038d56180a76fcedf0c213b8636286108c031b1c30046538d8a194a30bc6c70bd105c604181708b8f03d405885e90b8e18040b045f58bea1aac30b45f3827a01b42f98edf8d8a175a76cc0851db13a760438e9c9dbb172c30c4edb8c3202c42e585ee9db30a141254ed783b6084a312c0b10c4a1b142f34ed5809a027a358c477025917462e886b082e7020c0b94dbb8a9216e231ec39b08f117562ea863c9b7336ec6c7851d1b713b4e2c68ed1861216a2767c4a90b4d174e2e986c09d9b06e426e4ecb812e102a764c6b90c5b1b2431645cf8d76173c32383569d8f0d3406184d28d9707041ac46378d9618da762c6730d921a32761c1bb06b118be31783590b9e191a760c13b05c519d635e86749d7f16342dc45fb8ba617ea75ec6710cfb1b2c33e4ebb9d6a162a75cc60b1d6f1af43174eb5805600b427f41e783ce0a1c1244eb3893204ec2454eb1850a091a14cc299037a0d6a757c28304913ab61d384029d57136c754c6bb0d7a1a3a16ac2d501f6049a753c08708460ddc1f64ea581ee049a000c007000209ac10a829f1d47184436286249d4310a426746598cb23a7e35585f483c702f4060803083c307840f1858a9d3b10941f64e9b85ae049a74cc0690b4e163c1e14e978aea15f4140842d01891a1636286849d2b12ac2d64209840a145a0fdc20903f600c2749c4a30b413a46143824a9d1f07941234e8d8b3e1a5e28386b908ab1b2434b4443888611540624e8b89361682744c10702dd3a1e7438b1109262cc2743c497093a2c0a742c45f08c200c2741c2970ae13a060f282830445) (q (ReplayFast.packedGroup 6 0x2fda340c7ad03821e82087c091016a163480a8ed103aa0c04183848f00c630f434084a9021d1a060318069186a30fc0338c2d0a3e019460286eb0e1a0b7429985b51865024680a858d1da20c1c247806700c6024434587050de21a04373468b891e4054183858d1da20c042548091021f043c345468f8c5a0b3a345c06700c61dec40c87ed0d03137c34686950c5a192c166835b03d21226147823c821f007c00a812d016a075408781b582322eaa087c77f0f0e1dac26f868b1d65024600f8015202a0c1c254812d016a163476881d50602123c060806900ca0344810810f0f1a40ac388814d02a6212c6828d0d079e116c2678d0307de00ec663806f1a0e176425983ff0bc232847db8090821f034402c8d090e0a1b3437886eb0dce1bf403881b50bae136c346868f0c5a19cc31d8681059e0b342348489006e043c1b883b500be406c3264d0980d2019c032814d02a633f4682851f1a1d212e0a681531a111e36425870d0ff21e3440f81c10232137c1678eb70d1d40c641681c10fe140be09d902d9ae6360428f8d7aa05701a403385490a6540a608c8bf29fef3fd47fb50278d22137a812c7c50ede0464376502380ce01941a282bf05ed408637c881903821fb275ec48b1d7a11a280fc06900ca018c6cf8c7d029a380280ec06700ca0af4179501b86620b8280cc06900ce405e27a8530a02b16342d4468b8cfa1a2a809c06700ca0cfc1765011a01e3af4759500f82323e2a806c26b0d4d19b62e182148c0b093c18e8248886b10d42ed866c8bc716542dc400584aa178c0b08005001e17922f1c6050c06187c2f18245000e023a2f2c2690bc9402e1be858aa01301541d7847707b914561d680530a29401e7a685a2a00b044c1ac846b200719d432350018396113c2774fff884e0df41f44ffd9e9613ba7fdc14305ed3fe67fc89799ff6224c08c89789ff7044408d88f29ff322fc4a4811314193fde36f86f902361b9a7facff50e4a046439a4ff5822604443bd4ee980ca3ba27f9cf730d713fc62c685a69fdf15247f6c5930b6d10761ed841d07bd3fae2c883010b553fa633d8fe78c6a0b427f2c595067e16ea7f1c4f50a1d3f861c983a500613f7e02880a69fbb1a643574f779eee1a7a5e7c62d05a12f361d083da8beb17d40374ba18ea602040428ba1179e09545e64fdb9c8a33cc12a8e4c9fb316a42c687e89faf19c47eac67d09153f4e0898fb49b77164c6dd4fd18b1e16a27e7c13b1b493f360f582d09f970e142824fc989423f1e08c8fc28eb304ec3ac4fc582363f0e1678fc18c6a3efe36185a09f7b129423c4fbb8a763a327dcc20104c91a2608882ce8a8f0c0c3778771064a1cbc08882cf0c6619e42a387c70efa1f3a2a3cfb50f95105e20b85470d1217ba70ec1eb1d1933ae12b825319d5336e66d82551c393ce60438081089a101a68ac0870106132425c4ccd810a3454666817902f6348a666cd1501020214655817719991df604380831e711cde39b877d0dd2046c37d477d822604443be47378dc21c9c08c87369f6f33dc650817919f13ed624a846a9f6711ac7d8c2cf0c6a19ea79cc45d0975349e09982e29a2b02040428083198a37240be8d1499a300d4663c4131e7132be0408083198e32bc693817b19a1331e6638dca9f5f0b8c2d085d50d853eb601281409f57174c23546978d2e1672663cd1702fa331a657c17702f232ba66bc17b19ad3ea603e82690bdd3e9e7be8fa5865602822f5c41306e60ef42f583e28b8303b422d405f80be075c2e04fa3819a035c5ed41ef83ae07ba7d0c0e9018939f60ef82469ce709fc1b2834a9c7339f471c85211ce532c60fe823c87e30fcc1f88cb09f3f15b47cec5d10d7d3e6e029812c9f33180c2f180909e4b068c7924f978b8a17627cac1d904ae09127c9c4fb1f23165c2c542a18ace0a8218ac0ff02810a1618a828506953e3e07080a29f1b3adc3234f8b892211aa7c4c4550a0d3e1e18485ac9f0b16442d4413181f205b2095c131003204aa7c1c5850a1d3e0622e863c9eff117423c4f7d81c6028a7bdc5a71ef315fc2884f778c6a0b327bac45d08f53dce22a85049ee3117423f4f6f874212027b6c45309e53dae1d385149ec33d842354f69870211e27b3c169096d3d962708ea90b413d8e1d084789ec319e436085a09ebf07042704f5d824611fa7adc4f909ee00c27acc4970b413d5e22e84b48563160425a42a5854a0ac27aac5bd1ea715442a780c51e9611642774f518aa203127a7c5a11e9b3c041ac4f4b838e03127a4c48f0b41096e14b825a9e8f0cbc1ac4f45850e077c1244f419e82182a7a1c07b00f2060e0dd81829e831aec2d04f3f883e11640624edd884e156a32dc05f0cb63bbc76e8ef10016085279ec08101be03126f2c051014136ae1f583ed06ea102a6b8cd71034636aa6b8cd711ada06ac6f24d71835206940d68d709e4303ac7904dab834e06946d54f3b8bc2195279cc3731d3f0ee474f806e8cb303ac787413f80ba121c3528659027d3cde069806e99ab3cdc61b80c919a93cde06880cb17cd3cd614085730842156a744c0ff02d912c62588e8883c3162c0f0803109ee082a036c1a100d93cce07c818902d93cc6067804107ee024a083c16d02e2041c25a4f2f8bae01ba796c41f09a514a629385290b153bae0d38eea9e5709fc15d4edf8b2a) (ReplayFast.packedGroup 6 0x4647da502987020f62811c58f1da1408619f85e2a0370c5c18e81e68d67037c3594fd78b0e14c27e7c0d30cd93ea62c482f29dbf038c0524ec9884e0a1c2ad466d8d0219b254fc53b0a722a7a6e7c53b0a722de266bc493091905de0bb8cd71b9d1c7638e86fb09261bfa762c45d096d3af627e803086a30d4418c834e9d5f07947574559869a3b7c1a541dd83ba088a2abc5570186156269bcd4b17ea08cc69b4e9f80a2027a589c07b01ea068c30b482d892a126424d8b12903320b440c8497102520b624e8493105939fe29b8e7b9fe6167a73bc0651b0102860c580a0999719cc34684e098f3035c63c417d848a187c7d4417782fa05dc6654e7186b6138434886489cd70a5c1ad4e698462144272fc58508fd39561d38f8308fd39267ce856a9c830b742f94db1829a36c271ec14d1a5138ee2e984689c6f06ec2704e2583b61a9a70ac2711f29184613886109be321f414b88009b070d2c6434cc99d920b3a64fc595204530ce34786b8983b007c00a8321064a049a5edc4f50a2114ce3a581bb100114be299857f0a5d212e05a81d48f5b390412a8e488f0f1e1c6e6817b19a51e1e0be817719911c160a48d288cbb3fcc2d1409d813a102a2e1c36303a911c62c9902a88b71d9c3cb81eb10b10ef635c862d05990bee17d8bdb02f6307217dc17d02ee2f62009c0130cba0ef210ac0b503aa3282048cc9f095202420dac3011f09024610a871108e204ec0da8149029a1e1c05a81d5193e123c048842f00d2018c00f801507b20e042e1845b05f61e9a2e1c01f002a0bec3d64471836a1c4410a8149029a327c2478091085e01a4031882d09520f64409838108b713747628470842b06d43c380b50e22075464f848f012210bc0348063042a054c25483d920420e048188fd708d9085606a80c100d2019c0328d7f1b0235ec6b984d3081a147c2e1868108b60852340c011000e3a7a22dc27904ee360c2da8d78836b06d40328063172506d63c380b50e22075464f848f012210bc034806700c606d416d813b0fe220b481884a907b239dc61f8c2d186a0e0422d851f05ba37c43828c32836b1e1c05a871103aa327c031801f002a1a0461e845b0b520c1c180876b09521e9c09681b48d031e1c05a871103aa327c00f80150d0212a417dc2fb025a0c0465047878612212c2d4858f08b61c343c380671ce23892650c06500c63282425cc9f012210bc03480631b7a12a41ec83810612327c24785a90b1e116c3c3884b1ce237c63d8881f106a04ec75e4dbd8b220bfc2d44c9f812210bc034806307b90bee2c882fb203931767bb85068bef17dc14f40918122116c72a47058d5a14ca327c06700ca018c62e8d93029a37c222dc0c11c75024671e83090122019c22d8e3700ca370472f8c9f1c7a02fc05a81d51c2a053418086eb05ba39ec735445b8122397c0328e691b7a39fc64f8065016a07546bf80d102ae1c1424886f900ca01a46db80671b2a166c06080b500c601c41ed8dc50bba0e6c28f864f08b6158c2a04e7f861238f2734ce3d0612397c2428091193e054471e830100d2019c71780bf0dd60b747348e7b9fe20d3a64fc06900ca018c64f8c19090a325273bc0b500c607040ea8c3c9ceb15742994e5f9082163472ac0910b4d38f60488e3d00ca01a40338e5f1caa369471284850b56163c41a8e718a3e398a71ec0c10b5638ee2c684d29a1f32040a78c0e99431fe46508bf500ca018c681c147181d328603287f900c630c25fbc01f002a34223fcc7f9029a054c68047f99a4a05246bb47ed829a38123c6c0b503aa0c1619281ce821f01940318c19194230f2048c10f0122030405a84a909a61e3418287ed06120752182c0c109a6007c00a8bf7025a0c1417d87f897ef01940318bf7183232860a38bfe97ef019465081531a191fe606084d3109602fc032801f002a0d3c34087f91942054c5fb8d0c8ff301940318c1905ba322a3f6c06500c630f46508d7e8f1b1fe408784a901220304269884b00d2019c0318f851fa2340c3c687ed0ae60902681c0c109a6019468747f9821e024406084d300ca1fe46818f851fa2343e3d88fcf1069340e04880c109a6043c2548063016a019400f80151a06306418481d51afe054c6868d0982520ca40964d0381220304269810f0952018c00f80151942340c17f83050f7e04b409d8bff102604643bf4d038182134c05a8063003e00540ea8c3d028e2fdc5ff4ca1816a007c00a8149029a0c240ea8d2f17ef0c1c096484b816a019c0328063003e005462f8d95029205347128d411be604b418281d48ff3030405f806900ce14642af87ed1c7638bc28d8e3c8fdb1fb473a851d1ced1fb628f85211cfd1e3603480671cf639c428f8e348f0f01a472a410f8e3e02462c68ed1021e024438286f10d2b06ec345c6df063e1bb2048c10f01224054180858d1da20c1c247806900ce018c00f80150d021a540e087870ff212a409690210fda1a2c08c878d17fe16d429947f980ce01940318c09027620b234ac58d202a3b440878091060e019c031801f002a1dcc34a87f9095204b481090290fdb01a4031801f002a04b481081190d9b2fe428f8c008d2b4054183858d1da21dcc180810f0d020244034806700c6007c00a8533095204b4810811917fe2fcc2da868b80ca018c00f8015025a408408c8bed05ba))) (q (ReplayFast.packedGroup 6 0x3c1c5ba9099091e125c7ba810b13122ade81f8181030a2adc04689c6a13302248198f0716ea26c422e84b702be2ba42d086b90c122bd480189ea9e0f022422e84b720663c1a840d0b715b14116840831f218a0fb4017802d003a0dec822509388ba0e9c28b8b01213141a62cb84fd0b15419e02680e1013d415e0e08698a0ab13e42874dab8816172c1ec46999dfa1682168ceb70d320b446d5850aa063114c81b5003811a060a7e6c4f903ee14427d8c4f903f21442785c59704420bda783c39b2126112423f804d081536ae1c0810b08fd2c0622e80571597014c23f430d892e2c02044c089061a2c2233dc5cf0b3d188e15f8316861b0224311867b01122b2c2c68ceb20d20fb41bd837d061a162a565c0891e0e0c746d5831901122b2c044867b06323c1c18e8a2308923ec41f68375063e00742058f0b013d3ec621390670b7a0a3c18f832f200643244ce4f078cf63fbc0448f07216a2d4c5b08f731f1714dc5ac4f739c3a2772783cf0707d53d1e08c846a9b57113427790c307da36ac00e86b29e0f0abc83348c9870a3dca410c2212061188e83990c507d90f8608988c884bb3c1485541e18b1a33ac83485b707d23ffc1bd84b70626162a044c3e10cf602247c5855107ca021c4108f0681130f84860831d010e07841f0831f063a09744a68945134607ac16686310d36188c28583810111148e0d78f4684bb19ec1f0831d0a460c7c12e4ef983d63be212ec11b059e18cc8368679070211ac224848f04b93e2e2de85b70b020c4425b4523863e3fbc1f2808714661e3c51d852319d60d1c783c0c508a23c1a291ca451cfe14dc1c0859f0d7e1124350840b0b9615d41ec85430762148a783c2b70af928ae24e8a2a8cf719ec59146938d263bc2782cf050af9332e783857c8cf70c7c33d89b083c30c7c0f0467b87c219ec22684ef063205d466590529cd339a42d44ccb81d215f24f2c2bf0b2e0bca33dc31915d2291c18c8b750376046c0ba8b4b19963e2c21789e50cf507861ce84490816143c2e5858720aa01a40f0425d8816172c1ef41e1873a102c28785170b0a15fc02781e08113112435a840b051e022412e4f7783d63b5e1de85a0975b0adc06249e58c960d6c147857c92df3ec48154675856e3b5a334c4490ae90fee226857487c30c7c86383fb07c225f21fcc58d0b6d0f8618e90c707f60f8433a89d115d62c540f5808d059a18c4311866904ba42ec1fc4675a18e28441fdc31d063e0fec33a896f128a268c1c281eb1eee142a33ac31f12990fee7e6831d07f6046c33a90b90cea05d44e581eb218a0fa4017802d003a082c0978bac8ceb05d44f28aef011a43141f4802d003a029c0978b9e8ccf12ac2d343fb9fde0f8450389b9146628ec1c2808d07f6199c34c86750a0a14dc52290571fe13f367e68b22a1b3013c0534fcd863e3f344d850d783d60b327e6cfcd218f41cc8634fcd863a3f32805c37b2015435624989d6a1a72f6c29782250af543462298574a1770a3c85d4fcd948e046c5c08af5070a41b47e689eaa1730e1485c50318b2e40c2867c10b1ec143362c084b69fcf3f9c34f50cb883613aa864c11b06ae1a3c32250c787d2431620d90c3884e15d2833c41b20cd4306232816b096d38ee71d85a0a17f106c1f450bd8a6e167a85dc42f0af923de2cf86b90c5a23dc16750b9859e41b68368632a16f39fc56f50b5948a28cc5038a3b070a39fa859c345216316542dd50af88a613aa856c37708460fa2855c4270ac142a62498984a14f0a342bc45678ace21ca852c3fd083611e422f845d07d9428e0dd81b71229428608f8030979f2f3c2ce4fc19f820b4284fc3ed0836102a822c0870062049c8224eb99d72258a84ec1bb112d0ea61d48f5ca1370bf41764f69891e3da284cc47f212f03e409350959e6613b2849c39b211a03e423f508d87364232848c609211f11fc0858180a11b049c23f508b89261274595508982160b3a843c44b018942060119080a10b18342d05083844214ba840c0c107d941fe1be83ec8b7f0d142ca85bea0e70df4839507d893a41ee2498b2ea0f314e42ce5077873a3f8a0b7c0ff02dd41d619790588c5f18bc167507386ea143a838c53b0ad9400e801849d0b421b0c3258ec3132541be1ce9050a0d713d4835506d8cf211ba665cae913622c8c6658b4aa0d7163c2954bcf979e1ae2834c58d1e513e361678f8d06b53c06780859ea0cf109c2bc4ea99d52168a665c491023606ec6658f8aa0cb11342be5063823626c2830c44b073f0e7c205505f9f623e2a801cae7135e2d240dd811b06b2400c7c5505d89263f1282dc49d1f8941660dd8f4ea0ab112482a5057891e11a282ac39d07b1414e0e684eea0a3080428b504f8d72167275cc1b911b50a0e0c08eb905a506060dd818083cb0794141824ea09b046c0dd8d2ca0970f242974ceb8b1a16ea476c49711d9317629a8c5c886b035421a400584da00122f2c0cd0bc9336e6758cda8543036c150413f835604fa09ec2770279406e2c3901a834f069c0b2504984fe3e82122c27304891a9603086a49f47034c7d145078a6a141a7d3c0e31f4d3a3e1418e8ea08f0fac1f4845d208b0dd423f5043846e15ea820c169097140fe75c82cea07b10cc26d503ba05640e62e98e8aa06f129427550358d76167a819c1691d8940c615f82eea057) (q (ReplayFast.packedGroup 6 0x1ed422149bb893616724abc9570b1a0fe427185a692af45ac535842f14da297c467849b0b3a1afc2e885710b7a0cbc8b48a55119e0a5c4dd8f4f036e0cac4ab4f218b2615542dc4efb8a1e3f347f046afa06a1aba530ca6122d613ba530c7b70f6a3c848b585b70b760a3477d8a61119d3bee0758ef694c33bec536916b09d6129c52e848f217a295479085b70b760a3419781af0f6e1ed45308f4b200a255a530d16b217a3c842dd85b7051a0d2c05c8427039a41045304efb9e4245ac2dd90bd065e233c52a81af06b2191c35d8efaa17b3c848b591650b753d560e591609e4345c4535916d0b1a29b47908a5d22ba168435c86731eaa45ac2de4f558f6e1ed42a785511e96255c2358113119d3c868b48a550b02164c534858d14da06bc85e86c30c960d6c147916f13e212943da87b70b0245b48b88a6b1eaa42bc8b88a6b22d23c842d7857a9eab3d5409284e508f545be2c68a6d0b02164c534917114d642f435c862d22da1edc3da82cf021645bc23d895709ca3d5285ec5a1217a123c7b18a64a2e31634536916914aa164c53481af0a72167c361864b1cd626ec18e8a4ea2df0444467516d8b1a29b48b48a550b2629a40d7832f0b62434453585391e9a167a8b5c4c914c145a618c8a4ea2cf04447e14f518a9e3d428b2c33b149d458e1f284b49f430a047d05161868203128afc4c909dd332e6658574a2bb29742498a5ea1870b0c1608597203213d41df8fe1218644ca640cd57190205246d1515b8102021c20451598106021c25d515785e2089c17b515584520bca8a9c2a90a9a15ea1d5c3ab2191454606e80a2873313dc1cc850e99a303246684a7ba10a29ea8a7c22b05ed45362c3857f05e1452e25d8b62a293165c2984e4384460c2c11f4e3f80aa04b2710c2c302e5387e7108cf304ae3912681c7f91862340c5fa4e1b874e102a678c39908be11fa676ce431c9609546784ce9a26a15ea66eccdd1c7e33b412b8e1e99bb3374129825919d1337666e82551c3509ee13d824a849b134c25c41df83be09328a3d1451a5a2ff40a68d0aa28b451460b81531af945160a381491875450e0a182f2a2830a342b041e387ce100a0b3c46502ce078c89fc6a10975078e25a84b707d2059c0f1513d8b2e44cc2c5513b85e644e6081858aa26f02dc1a65133858244ca86ac067017e435289ac0b701721582899c2c3006144c67428031023e11ea897c58905dd44b607d80fd0b1544ae05c81d4a2530b0c17750d580ca0d3417648ffa1aa124c25088fea24f3d9c820912588c60fa2891c49b11f14356477849b15f1273686a89cd0936229a7ddc1eb1f7518f67c0863ca1eb16241d4816921e928f629b853b147918f61cd84470c7a120422f84f309d6065474e8404a243160423c50f58b121df487a84ba847307a411c511f89d613cc2658f4aa23b114c1ee4f3f8276368a5d6cfef1b762eb41a38f3e975b3fbc2a48dbb099615ec1a38baca2370cbc7a75119870239fa88bc4c91ecd44562c78666a22702e426a5111868e15442dc444f89563fc221fc44f087e0312887c58d16c12cae24d8b2aa21b125c2518900977704ec5dd4ebd865e3eba27dc4fb1d793c4e1cd8f12a217126c48f4395872a11fa7eacfd50d6d3da60f582cd0c6218d434d86c30a163da42d05109838204ec6bb510783ea080c01843bf8b2e088427d83bf0a6144162a48fef0aee3c7c2ba4fab9f56168a0bec26902f9440e15b84570af544060f589d0a1ff0cbc76050fd8ce63ed287dc4a91fe143e608c82ce98bb07ac62e50f78702142a87ac3e7058943ce31685f8a1e3109426750ef884e402c1f65087887a421a876c307202943ae2be823307b143a62198f5e87d710941f550e7838213725d3c119174d439614b856c874b0e94289496f823225ba350c42507d1149635f86a10a49136e21784bd09b5438e2a784450ae943860ef8248a1bf12f42dd50dd83820d6a86dc4bd21713aae75585a09f2313d47c850c9840e145a863c3e508052866212842707f122f686388bd09362862863c4a3092e22ea162c2c5058e00c26f8cdf10ecd241624b84a31209427e84f8408a18b0a5c1ab424984f60922861c2070a250dfe1bf8030a18310b42dc50b9867616ea85bc45d206605a485ac4bb084a134a855c3a721330dd41f45093844e16a2848c4a91f0d42062cb822109ea14b27fdc339057e3fea83ac10b1f8541161d38fe2a07f2e041c28af4a06316142964f0782360b3a5bfc2971f192bce27a8512931311744c44ab7892e2d2a4c4c47f08f2042c2478fc285a3013404f41e1874e143a044c08903c24112141c1bb09b90786044903106320224168831d1312078481990c7148e117425b815f16ea0a0c4d8498985a2022422e84b7062233ac52382d10112117425b831119d640cc84989b10632117425b831119d60c740af8b7505072ba44f58b8103d640fc14142d186323c1c044845d096e057c81982d1148a28044a68a2d218e28cc5238fef147642f473f86b907024242168c08920663c1c4c490c7063a117425b815f156e2dfc57989af15ce2dcc4f481eb20060b443054ab79fde426455b89a3128a3be44d34ab79fde117425b815f156e042c7ba904708fe123c21383810b7a41d4840509996ca278477c8b6a93130c744c4503f822224ca4c4cb910112117481984b702be) (ReplayFast.packedGroup 6 0x3a2c35b867d037e42e43b74335865e437a123c20b047908e60c184ad036604ec8b28183030204ec247803d109a3a2c7d786b7065e19f42dd81bf897a3aca0d9c13b091e0b6c42680b500ce019403181d5061632846bb8c0f1b1611dc0e081b3037e3674400803b1f5e09dc19a85db0c7d060e0c0884d016a019c0328063030612f4048824703aa17fc24784ad0d9e1a2c3b586d306161e843dd8ca1203e0704745810b08ee35dc6188de9187a3f046ff813504711a2e3678183097a02444268181048e02d40ea85ff193e1f0424781c10d161e5c77e8e8a8d17019c03187df0382123c74580938d724214316828f01260b322ffc68b093217fc64f87df09323a2c360869121ce1f022ffc30b0f420704701424783021ed417e90128307060401e86d503021b3c42681830382091a0c1c1810306091e3d08c9f0f81060e0c180b503aa1aec42681810d9e1b4424c84c100d2018c00f80150dd6121c09a8c35203e05246948127025a11dc704803b05fe0c2c64f824701a642143ef424782ea01a40318c35017e008403785d70bb217fc77085e102c2195c6e68df7031e091c6698251011d1bae05a81d500ca2eda35dc06900ce01946b984871bd5192624c806900c6191432386490ce61aec3488e8b0f2e12a43bd846914be1382368c03d0da21b5685c8fe50f391b464268499016a0194031801f002a07548a38127025a1b440e087c120661fd2368c06900ca35f42438e0c8d9f1a2c0c041838302060c345c6eb193e1bb20c1c0910302060c2d5c7bb0b4b327c3ef41838306213424c803d0b4216942d590b90f3916ae048884d016a0c2c3d081d51031169635c862d016a3f940ea9089021d08e61b8805e83071dac64f876e83031e6c0c08239108200f42d285ab091e21342d086c30c96019c03287bf0e3e0bf440286cb065e060c17b45ab830208e4420871f109a166c06084d3027616ac25645a5909a166c06084d30b4a12b438f813b0b57212422e916a8b4b123c2d28067003e1efc7fd87e48b4b3f0c08582150e3d0bfe00f8015095204b211cc8410f36169438f818100ca08e409d888509522e9c41442398b4a1c7c01e82391109043e032810f05fe34bc0a68d0c85ff05240a98d7e84731efc11c8301042908e617f82388b4b060400f8015025a12a4442423980ce01941798183857e1f920c0c03d109a01940318181030608e42d2871f093232022d2c5ab107d08e6032806304721bf42518c8084730194031849719021c7a0c1c1810f36210442680b500ca018c38f8499228e075418488850b421ae4339900f10523dd442441818182134c00f80150302049c3f290331091060600f8015025900f6426803d0302163438f849910810606426803d0302125c36a8840830300f441f884d0087126438d403d807a010c41f858d1081010e3eb803d0086213405a8065030222142ca87bb0e360754185910883031f5c01e80430b2221342c687bf016a01940ea871f038204ec6bb85a51af9010e400858d100900f63eb803d0de21dcc2cd88050b2a0c2c83a8214807b010c38080430302213401e85a10d86192c2cd87d700ce018c0e0835b051e0c2c10a810b04723f020c0c5951091010e3458581097a010c42681c103761b7c7b386ec80871a2c01e87d70085024e0f4823c808721342d086c30c960d641ad826d035a160425e86b90c12024c360869100c60164270840f01b619342eb8ed71f86010c037884b1729024e7a186ce807b1a2c25e884d0b0201643688c830ed6168435c86c10d861824348864b0efe130425f878322e60cc43b78f670e4a06ec270908501b617a42f090cd02be060c0c0803d096a008c1f784371cd6024a011c0c100460fa28b9ce0f1ece1dba707cec30e49320e2ca879a987b1b0c32586c10d22070c26f80db06b5122624483568fdb36943f68c828d17166c3eb868b187a0c2c70782150df9383e3458e0582163f0c3bf4c3d8b2a2102345c7d7016a075442680c100d2019c03280630d16165c2ca886d100a134c3cd86dd0e3e07046bf8df31c1e30f484281350a3e0ecc0a480d300be2f3a40cc1c11c091a2e42687d70b421b0434880b503aa206437882830d1520662cd85a10d6e19f4185801f002a32840938eb3063e1e723ebc3190fad1b562c9884d092e206441a46cf8d9e3d9c36a481980d2018c247881907b60e041d091719cfe20c28b7c6fd0e7245b62519166a2d7125c2d086c10bf645b4088916aa2db05640dc916b8fca3d9c3a64851907e21444138065003e005438d812d095a04ec08c8d0aa2d3147c6e1478d8f1a328230bc3b3076a185a8b2c3250e36213405a8065003e00543a58127039e06e40888cf8a2bb146c2908d96a17b0e8428750358df2127434c4c3f8292051c61f4f2f840a362202fc03900be3cba802c06500c6306a7cbc0390d6e01bc33e85d70d0a122c20c84c49c933e5c0374a6b80d2019c03285972292161c17b4a6180d2019c2974a5f870210bc1ec4a5587423f8a428c819104e124442842a184de0a8220bc07f082d17b602e85ec8b8f01ec2e3421f843e29824abc58d0b6e0a34675444f84022f6a10fc45314d6297c4ab844f14da14ec29c8a6514d213d42c9852d043e295252fca6b14be10bc4678543089e29b424d900514d214e47249078a00b155452a4f9d8ad63e744dd4a558f6e)))) (q (q (ReplayFast.packedGroup 6 0x20c611813f01022f841b984130a3201840128fef18da05f41138c43007e050460580f5090e004c589413f8a320b6c17482eb0a5e302c2da80f5027e31b209bc3f506e6104c28c8137048f14bc2a4817d817602cc00b8027060e0c041a5831d0576091a09bc06101760204012808501060ba4113834b045605041328137184a2f8c6228c0d007e095c07a8b130dca1d4409d8012826f020409b825504a62f7209bc025028202cc37287550ea205f418f81b1026e073460243f59fe202ec0598087010202145f38c6b07ea105417482271892408c115803f03b2095c1a5826518e61b943aa85e5036e0c7c0e68c36882b02140438c6b010630a428c807718b214bc13881db0b6a3bac64e43f5810e02045f380cf19aa326c1b18ef283872f84621825918c904f609e81c310ed0ebe05e84d48387163c2d4808518d20204811830706020ebc1158227038631c41328c4704a61b921d7c519010a31a405d8017004e315c0ed86110c2618741d78c470416094418e82451b050ebe0428c69010238545f241c3804a0c040a08c13010a31a4040822b044e31c41328c4704a61d643a8413d817602cc01280270f6621dc68983f50f4a0c2418383010282088c6098c570a3a326409e81c3186a0ebc0ea41c3804a005c0a3814f17f21ac4649413d810a31a40ed8271004a05046098083184e02045f28087192202cc09e86f5075e321c0ea87070d5a30d464a81c302f210542e347a59a2600943d78d13004a14d418081410e321ee4609813b10790fd60408be5010e324464683f508121e923d7c3010e1605044198d1d0f5d1e96012830102821bdc3d288071a3b04ec60943af8052005c2298f3907ba0ebc1ec4d13a02a16a405e80bb004e16442b08223106f326428e8c568f6721ac01281b50f661c3c0a08c13027620da687c0bd01763fc478c85609a1b21dc835886699ef0e7420585171daa1ad2669c02f005a0b2251ac3a71cbe3daa465c02d08c622de0b684ba83f313e40fc8f6a911722dc465811b111528c651e8a310a7228d2662c1d70599085e0eb82169973128445d4cb3855e1ad2654c0110805320e2078434880310046f24c77961a128c47a4917893a128448b4951930204644a84c3d8aa215da61cc9cb0ae930762508900982f115c2be4bef8a9a15da257c59705ed0dee1bd84af07d92e9e179913b02852b560268031023e029a4f1c2010a21274e07281ce939f0e9c23c49cb885a3e824d0c30b04750ebe25283ae80bb016c02e497781a6035c06d8c3880bb01740308c12923f068c0ce8c04808b01148a848b580aa11e244ec0f901fa12da428c581225d212e135851f0019206612b83f513952016064806e9003155c2ad842d0b75093e143824e8feb0bf4110823a8fe345842dd47d789d603ac27647c18f8238c473685211cf11f063e08e2b0a3638ca3e0c51f0a3a39ba3c6c78d19651e0e3c18ca88f6b1f1c08d87708f4332e468e81791a591e3669481791a311e0e68981791a411d7639f875d04ae33323b9cd0f02ae05346d146d18da2055c0a68d988da31dcc60643fd87fa1b423b9c14f18ed1dbe01581268de344b409346eb9aca121c6b1429b84aa09a414d46d5834235b2369c37308260ee2368c41b21311b3e67b814d17dd1aee03e807b19891a564cd88950382259207fc0ff0285196e023812c86ef03940ea401188460ddc1e1400d8cb60ee400680110d4d1a2e3458ad511ca06e44b6468b8d1626840db891e8d1707040dd889c8c930df425d84b70a260dd4350463f899212da31cc4c7219612d22fbc0d30bee01ba2ffc1e91dad176e2a4852a8b87123c76b405780ae082a26dd15306950df62c284b709760df435043b7a176138217fc2ff115a1274453436193a6278c24f88b485ff128c25089ce84733f7428241bf9d0a11e20d9d0a912ed060e290851d1cad02b61358fce8157020c0758ee2802702bc05680ab0025024602d8ee680db039c0318f0e8087104c1b983b6807b00f402186fd01221e3201ec06d008600f4426883f0efe0c948b74091909a010c37e803d107e128c702406d808600f40c0830b193e1f2201ec0430efe1bf40c0803d109a024425e85bb03060bfc2548813023240540368bab097a07043f890b90f91060e7f88180808706040d98ff1008501b605a85c28087213402181830366060401e806900c601b409d871b0b421b0434881bf0dda0f7426d90b8837f21340c1813b008606cc16d80b503aa0c2c37886951c05047671182dd1ca1010e24b804280db06040c182db00ca06cc6d1830b00ce364c0318c1700d236d401e884d1b8601b42dd8dc1065e0d842608d991f5e1b6c2e4406d80d2018c0d983dd085e060c16d80651b460c2c1a98c17037e2134060801f002a12f42678239025a21446858faf0bb61be481a811d023601b22edd1471d1606bc81386c0847330747ba41bf8366060c16d8181007a213403286e7093204ec6d18ff10f2e06fc18541b38306060401e81b3012212f42dd832f0472176c3b7803d109a42e43b9831f0382192470745db847204ec01e8091097a16ec19782e30c7218b425482cf1fea0c7c8124239807a024425e85bb05b60bfc254823921721bb211cc84d017e02d4034806503aa1bc41a5831f0dbe3fdc0dd8d29090e33e20d9c711095a060c0c0803d109a06cc11c8797037f) (q (ReplayFast.packedGroup 6 0x16a43f140cf817602140418317069e40548ac8b60801f001405d8275019e1f6c00781db06760d420edc7db063a0c6c19780bb069e076c137901483b702ec0138223010202143de87990ed221ac4d081e9046a0b34315863705c2147c3d68cee807f1e1c3c6400f800a09d406787db045e0c6c05d802704460cbc007823d03d200fc3de87990ed221ac16683f10c560a5431b8d2707c500fe002800f04ea033c3ed8227067608bc05d80270446021c03b8025010a020c7f88141007e0f8c3af8415052231c46398c65184a3144606841304e2076c0d186a6852301740028501010e01dc04280830522095414b83bb184631ac605853d0346104c3494415810e020403b808501062f845f38be517b22f8c5ef8bd703b6104c0d1900c87c702041f883e307eb2f9428f8bde87e331c428f8c5087c7017405e80bb010e01dc04280830776146c28f8c4f18b230846048c6304aa09a420981a30ab6158c31243bb810a31a412a8764845f02ec01380cf044609d419780050102021418d822706761e8c3bb87fb001e08f43aa81e9059a18ac31b82e10a3e31a45f2825518e1089e13a80bb06a1033e13a8005019e094c007822f044e0dce1b98b90844f1f6c19d88030eaa405411381c284a702ec80b859306a108be27a82290a21033e00284f504ea02ec1a9834f0b2614c4129822f019d094e002827501760d4c1a784f50b2614ac2a48531001e1ab41a5831b065e021c04183bb202a089c25c89dd0387020404281c307c62f741298be287c7095412b8c4487770204042879910fe1da414b8c6517c6095c74d427590ee001413a83731f5a02ec013822317262e5c5cc82dd0f6d0ee64378163817602f42b08027044620dc28f816286e713d42c7853121262f6a13ac8770fb6021404183170b06161c2d482350a2109be11a8f7b048f0f4c28b400f810202147dc4005800a04dc0078876827b160c7eb400f801e02f405d813d060e43b4123413d801e02f405d813d202a091e2d485ad0b1e0f542b08574827b003c0128237061204f4137865b09523b3c2c0824708f109be040808303361af41bb413d810a08dc040823504ca0c24117800f002e02cc2b18025039a049c09e873709523b3c2c0847d048f343c1e89042827b005c0128127028204f4395873f0e4e1c8c370873b03d6091609d8cfa827b02040418ccd0f061e3428f86110a82190c30d400f810e020401280850106003c2c68ff1202a3b4411b8235060e199c25483d507a609941bb865b080a066c39b81d9027a069c40687eb10121ccc37b87790ad206e47c641d98102020c0cd80871a72357c281875d1969069e04083f1027905ee04080851956329c1298cac827b021c0408405010a069a007c00f0b1e04f2007c5a90b4e3b4405e80bb010200940428083046e08d4183822f04ca003c2ae866709520f541e983770cb6066c39b886f010e020420280850f8205ec1f881a79a76352465b88191ac104de0da8136827b04f4433417b901614d4406413d910614d44304137910e04dc045c085010605ea002c08501060014045813d02f70d14311413d800a04de0da87e28117022c002c005026e04f20b1c0bb017a158405d80270446318c28d8866826f04dc28f8866826f009405d8027044604dc0a08c08826f02ec0138223010e31641b984130106308407a81a302ca181c33283e2801f02f405d8e74800b003c00280bb06a2022e0da8886801f001409e8061010e020403b8085010604dc0ec8fad04ea09bc6b8817b18062f5c6058c19182a10641b983e304e6198c33086650c3e180c2f881a702c6022c007824482f707647e88fad04ea14640408025010a020c1238beb185631b413983b90caa18743008f951e4a312c0ba817b0c322ffa1dcc0870da63272123c1a90a32021c0428419090e091c63582730776021c0428c6b01022f9c20c806100ee1954777861d1de23e540668c49046231ca123c519048d09d628c8087191209bc6088247191509be88a80bd09a5091e24385ea83b3163c180817c826f0014443401386321f6a002c13d002604dc002887682fb0884298858705dd001680a8005027f0c642a3400599d640547f882cb1b76146405d80b30102009400b8027060205040ec831f063a073409382bb041600fc0be800519b632bc39140059fe200fc0be8087010609cc0028c29180606a409f40059fe200fc0be8273010e02040d2813f17ce31cc5fd8004827f3fc401f806100ee104c1b9813e83b30c0425e86ef0f3e445478d87d10f9640443e3417d80c2021c03b80850106308c6358c6718ca104c1b981a504da04fe7788eef077104de43b9015060e0c2405980250eee445418081d50f1205043c086e90eda070409d8c048027004c067d01510ed004e09e887700260cec2a3401387ea146403080bb016600940428083019e004c180834b048e089c1158141026e16d418f81cd02fa308c6328c6f123e09bc09f417d83b2307c6268c45123e09d409fc565082d04de0078083027e076460f8c4b026e301a09fc0850106308c6058c6d026f1a9432f81a6819f3fc4123822b007f020401f8be31f46036c7798be8807f033406780cb18ea3bcc617401387ea0dcc2098061010200940428083026e308c5f0813f002616d42978c6f044e310c115803f02823194605826f1625004e04283f5026e) (ReplayFast.packedGroup 6 0x105624e88ec86a328ec29c8a4284e309c41a842918ee60a421fac47b079e11fa1f8c0e3013d0f8e14680c487c3018c1e9913080e30ffc7be801d217d016e02d864d1de2024400485d70c2a001c038813b04250a7e128829e84f303b413c400b8016179a1ddc2dd042509e61408ef684a709e412943b981aa02421bdc42b07850406080913886e703540374361884a0dea1a8c07d1c49094e28e82530017000c00585f4861f0c3c1958eb085ff03147a88f29083e15e217dc2b70afa039c12142958942128c58541dd83ba090a148ce03186205446bb415782a205540ab8cf884eb0bfc1b04273845e23f2137c26f04e624ec08c893484e7044408989b684df229c444811b113d03c607885ec84af132c794425384f2179a126c89512f604644a5422fa0c60f844a94105820a05b20ecc321064a04aa0e1c221048105de0bb8493093a20ba0bbc815092e206a067c5850b02176a05ec43309c102ee249846a801f044c2354005817a02040418005033602ec4234005817a0014067877d001e1c9c39b81770eee0c643b8417781761ba40db8baa819f003c0028784819305dc3d0400583861df438180cf0222001406481c31f861df405e80050e06128c421848f1ed9033e00281d9019e1b8424d873a83b3070c3be80bd0102020c0ec819b0e79076e2528f6c83b3042c0ec41c38386001441184a10e29070e00280bd03b5032605e80050192070c0edc2cb002e009409680810106066c39b8fc283870014064877d03861df439e91670e0505ee1d08f831f790326002859b02f6032438e417b800a05ec29d82cb004a005c3be81c3024e076c385849b1065076e2478f6e834f0e9c8ad417b800a1c640d380bd03b20204041810b033605ea0eccfc30009070e18f87ce817b02f442341a7893620f20bdc71902221d2209fc4a51edd04de252847a825f004c05981cd019f0c7c3ed40bd816602f40e68321016602f40e6813f016602f40e78083010e12e4012877d0e6e3c5c68a8017025200143908d570193126c2508814817b02f468a8226817b02cc19281d481771df401280171a1100160028876804f02f404380830499001600280bd00520f0c811802701923c6c01381db0166075400b8025025a0204041819b0e6e0204041819b17522e7c5d581790e5d009e013831d0ec9009e18d800503b602cc0438081004a005c013808304a202ec2938f19079212a41e381d5025a10140cd87370a1e082c0ec81a710161fac37b87330ef207ac06740bb84a20c6c0ed8005017602cc18f81d3045e0aec12880bd0052009400b80271d323c6c1e683c7025e050c39b8fe30416070c0bd8137046f095c12a8d34845f3c641e4857483b7001405e802910ee44541e14163855e15da0a0c54921a10016002831b0fc603261838fd8801f0c6c3ed4005800a003c43b403f9bfa05346cd400f802600fc0da823702c60c7c0128141017602cc00b8083024e0734007834f0b1a3fc406486e10cce12a4383873703763442064c06b03b608ba007c017004a049c0a0808301921cdc007872103b705240a98d6682c700940da8141007e004c05d80b3002e0d2c0b18127039a03240ed87368193021c0408077010604dc6518d1b1a2e346468880c9006a09cc0d084130121058e05d8013036a0d2c0128081002e020c0b1819b03b604b211bc025036a050401f801300d608dc18f87c2846f1bd43bb80b3004a005c0418127039a1cc4088822f8d9e344201fc013017602040128017010600fc0b1819b063e04b40da834b03b71fa4007cff1001e33aa0b1c013016607540da816303b6089e18f8ab083b73fc42728cea82c702ec18f834a807f004c05981cd017a02ec059803f0e6e3ba4254806b02c605548a2403f802e0094093803f1fe2058c3a78081004a020c3d0815102ae3edc69283010281058e7f88720807f005c0128127010e020404181db007e19040b186e9095212ac37f86fb20be1c1a0b1c081004a020c0b181430f021fe47db830102761db20b1c163010200940418227095212ac0a187f30fde1fdc3fc8fb7090e404418087a2844f02ec0408027036e329469280c9006a0c0466385190a3e088c69041db802e009409387270e5e06d43708025010a020c0a0872b026e0b3c315863703b60cbc18b858922b21cf20edc08703b6089c068814d05be341c6828271082619b2113c087010234a46528cd11a55076e17082e30a3e38f20b1c0251b7a0c240a087f8826f02146668d2319fe053437040cf836e044468f400f817a1df425384ce800b04dc002800f019e13d44f187db0632058c5ed822504a5058e05d80b3057636ec1b940cf801e001405d8081010a009c11180cf03b608bc0b1822704621f541fa823704de095c3a9426f988e147c620423798d2147c6274163800a003c06780bd017615840b18d0c845f00140078085010608bc43b83170b06161c734422f800a02cc05d81db001e004c18f831b019e009c1118081004a005c041834f044e08c409381cd045e1fec3a1870f05f606dc5f8422f8102021404183f5046e147c6348c47045e2fe211bc081010a020c6278c4117e608be12b82fb0e45089e002800f019e02ec0138223202a21ac629851f18f9076e002800f019e02f405d832313c60abc2bf855b063a0d2c2dc83b8819f08cc11b80130a2216142c3857f019e))) (q (ReplayFast.packedGroup 6 0x1cf608980ba8e77020c0624733894a120223ece8508fd105623e841482e305c46ba80cd197505c606b80cb197d04260b881088e63162c231c46508c600c2395c727168d1b561ba839d07d1124607483650575071670c8e110a4237d20d4c5bb09da071427541a59d0e2ddc5a684911649067e0d281a3033e06a46e541a58daa06740d28d788dab1b546b347278926448a35dc42707d11aa635d8f3b1e610c4e03d86a8820b0c4c082400184d6034c00085f68e4713247f647218a56226408d88c4846f08dc5cf438f8b72272c2dd41e3871e078a38ec44d0e3315f420380e10e2b101c74f84028e1f3d5c1f4870b803a411a383c595099216ea381c3491e41137631684dc849f0abc2bb832b0402093c828468d8b761a4425e828289bb1a3432281c10d960cd426e46ff84020abc28b8577049f3ec42be8401049d053e0a78bec84e70d3413f90a6845f08bc13989830222285a37dc6fb12a2044c0888a148df723ec44d811b118d1bde0828ebb02d917ce6eb8dc91ba235ac2f98c228deb26c45ba905b16451bbe5148949037627f2374c1c1036e256a370c00f12be046c541435186a22b3c4ce81b712311b3e7ff84b4838b03ac0e243bb84ee0eea362c3e711950a6e066829a82cf00ac0b3463d894a18f232ec65d1b751aee2068f1c8d5f00d440246a580f21aea200c0e30801163e2c7852c82cf00640b3465d88e24412323c2c120d1025604a906083bb077412040a181be0282259c4b321e11876093812b00aa3dfa2b6c5811f51148e222854b0782434a1dbc123023e13ea1c2c447073a100a1a8c351037207044b34351a13a237a16fc385093a1972164c4a31d523b32007c8c301f6290c164800f148a0b7c51686c51402128c50d8e8b0d821a441db908485931b1450082df0c8e28b20afc2930a8a15b207dc00f148a057c16f8a2d01f6284424e8fab13ee0c7c367894c82bf003c52282df145a03ec508849d0ac61b14500861d0a4626e45038297086627dc18f894d037639c207dca470ac6003c522878f0f22057c1a8853b0b2628cc27a83a115e607dc1038e850b1611fc07d90c3024e0c7c164415f9436003c52282df145a125c2ce86b90c121b04348815f0dc1191e0e088c282bf0b7c516800f148a125c3628a0103760a0c27084bd0866288c7628a0708ba057c1cd908e801f191c00743a9874e0e64287858509f211fc1d490a08c77044c5d5400f929a230c50d8a47001e12f4362863b1401003e35282df145a1abc3628a0105061a343398ecf001e2842372c4bd1d551b86323894c8a47148c1a842b98572305a357c6af14351b3e08988c28d8b0c644fb4647863e27da31dcceb065e0b7c51681c106b227dc32390b30c763b044f846b189523e02291c52314851abe16f8a2d0932230a352c58d148d1a4e7ea859c8ccb0874110855a85bf199416f466d9f3e167a30eca4306a214ec35245b18442426a2b4c1131f55148e29d907714650b7e523852305be12ac52242df94360b7c21784ef118616c40d78523091e19b4521878f0f220d442b485e70c0e3d5434945b18a46129450881af085e123c4dd86b90d6e1b04339867d0bf616c4500861d13e204ec66b815b076201ac81484688c3b16542dd832f200d16c60d78fe5039227c44a6813b0226056216fc2df13e23f942ca8a010b7616dc197828d1436230c3c787911d161b0c3258359035e110c27742df9436148c24788c30b421adc33e813b091a148c3578543118604ec3368a43091e168435b86370d7e17441d8861d0ad60cbc2d8853b06a20b7c519820d202d1abe3368a430a46123c2de8fed147641e435b8637118643fc50d45238cda13ac21785231402230c50d861d067627da30eca4319d616f42f38a450a860d447ce452389d610bc336861d09d61f5c3c78791038a148c1fc8a448a471e443c787d709d607147f6866d0a460d4478045238a4613b2356c49b1e7d18765218ceb0b7a179c522854306a21872352c44f14651a0e246815b0bfa1a0a336ca470cca1a9450d88c3094a28443368a4508a61e3c3c88f0521c63ff44a686a7822640e405d46a588a61994275466d895619b2349d085140119b67f88a468ccb291c2648a228cc7391c67a82551c9d00fe01f8c7a8cc32b0408d896c8cbf16548a1424f84ca0c74127465b88a612b232acb070942242a326cc390af9190e17c812a8bb704ec2ed45079fce141a320cde91b160534629461f8512088a30ec6af0ad5186e0f58f8886ff048c23b837e8c3316d421691408c23161c16182c11fc2143a27fc01d09fe3ad400d81268c0f164c26585530b6d180e1ce85168beb35746a68d0b17fa34b47208d3e8be30a241a545ed816e07322f5c2d71f35093612685eb0226046c46045eb91ea044450745e78b2616ea2f2c6c50b750ee613b83b88bb704440ac90f3059d171e34581d11c05058602080cb02f23e640b045ad9eb6144a2d4c4330ad515961548c3c8a8f3bec7e68f5b1fc243221d2c4f507491506205840706ea0fb229ec1e90d2d0076016801d024d14ae29581130232253a295c97f0222284a23ec82d08fa12842518afa8a4f245c63b451d810e1094062447d905a2ccc416849f160910ae6d08d55029231fa20ac415123a23ec2488908882f0afc71041559902105c6808155181d105e0a8814b17e9105620a907b11e1) (q (ReplayFast.packedGroup 6 0x1ae422a800108e2164c80c813d017e327c3e987dd030301a4031853b0a0a297c2b540bf865e123c3fe85a10d86192c35f85d1017e019c031834b0302122401f859b06161ff40fe81c510ae43143ad41c583d21ff434b831f0a761d1c0db8f4e830300fc2cd830b0ffa019c0318180827b019c0348593203211c42978543007e123c3fe85a10d7e17442cd806314d60c2c09e81818e2e1c248388297051e32c4371413d891e04f4252884d21be415c3fe413d891e168435b867d0b3612b42dd84bd0992122c09d87aa80030474000813d065e29ac0c0848f0ffa168436085fb018202d4034806700ca1c7c36e87bf02760ccc0e28829094a21340ea84d30382056c6b98d7b1afe172484241c58f7e1f9438f813b0b421adc33e86b90ce61cf4245874d097a3d9c424413d823a123c2d086b70c6e1ae4339859b0e3e04f476087be827b1c7c03380690a5e123c01f80c1017e018c17c82910f36157432d874f1051000603380690a5e04f43fe8519023a00fc06080bf00c6007c00a855d0ac6071438f8181042a0be47c882910f3604b442e88291c3a046433d8c010002350a10ac0bf00ca0d3c3df813b1b59071601f859b065e29ac185831b0fc905460e084de823b01a403183dd042a01a40338151023a07142c990190a5e150c43888390e2210bc74586bf0ba215ac29d8852842b054408e81c51fe221d20e2c0bf00d2019c29780c10ab905460a88862823b05443fe806900c607142388ff10e1a21a41ee811d085e21340e084a31ec907160a8803f00d2018c10a886d0e3e0f6c1ee811d14c215cc1fe80b503aa21340a887fd038207142518499107d071603480630c9e30ec7068e131bf2104c0564151807e07140a88215823a0c1c01e4151838a3fc41dc885d038a3fc438f81c51fe202fc28c80c10abe08547f8806700ca1d4c0a882391b2e14846e34239890a21020a8c06900ce01940318c9702a236e210ac535110107161dc82530ffa02fc05a806500c61c6c42c8215038a0704426811d057637c4368421580c601a401f83dd085e0f6c1c0851900ce085411e81fd061616944424215851e0abc43e8215047215c20e2c06300d20f7405f80b500ce0b5c11e82bb0ae604740ea81c5178e146c5e142d790b21d9c0318069007e0f7421783db07021c6c3fe80b5004207a402b82d70a161a7434f86910c9639ac43e811d109a0754270814b80ca018c0ab8c0502962fc21dcc25300d2018c1ed83a1077220fc413871b007e007c24a842b02761eec17c87971c7e04645da442b80d2019c0328d9322d236d21dccff110f1094e1dc8253085614e42cf86bf0ba201a403183dd085e1c44241856b0a861d4c24d883089070ee4129842b0e2214e4034806307b60e8428c80c1017e156c3b6875284a70ee4034806304a61ae42d083db0ea2047442684a30e120e8437c42538ce6094c1dc838109061c2408e83a1109a1be424e846889071ff405a8069023a21340ea84a30382193c706851f1c2d10ae03480630e2e215c1ed8381074220942508e3a87734464129c06900c60f6a10ac53b0a6a21a20c0c5850b0201a40338530823b01a4031911c807f1c4401f87fd00d20194031801f002a094c08e8467025a0554681821509ca06043cb883f023234046a884871ab106060328063002a007c233812d02aa123c0c08fc700c6019400a801f08ce04b468181af00ce120a0c0c06500c6005400f8467025a055424785a10d7218b487c8bbb0efd047612987fd00d2019c0328063003e005408e81810ef604b436b81551a0606bc779842b10263a2c35c86c30c5a192c1ac832f05da1e9c167813b066604546cf8c0f1b1610341dc4181823a094c3fe806500c60a440aa8773021606042b686ad0efd15b63fe806700c61d620c0c06500c60554085877300ce01940c084838ed61dfc1768e8b065e3d320c0c2cf00ce019431a862d0d86191474583590f520cbc176411d823a094c01f882703020a46252803c830300fc41f85ab016a0194031829100d204ec6cf8da30906369479383dc823b00fc442825300ca018c414811d052212940c0411d817e02d4033806503aa12942b682db069e15bc08e8da28adf126c420456d8f7e02d403281d5094a06bc03382ed0ada4354197847913ca0e041d0856f093645c441a456f9e9e1ff2129c03f0ffa16cc3af87770eba20a403280630522123c2d086bf0ba21de480f8419097a1b5c032806700c6190414884ad102613bc243842f08a6303c6bb88251b4e03440d885c904a615ba3bcc06500c60a443f684ad0992205a3aec06500c61d7c14887770eba32823bbc03f06361f7a3b8c15921fa17e23b6c4a10936204a3afc0b5065207322d9c0b500ca018c2d981d5039a129409281548b6700fc3fe80c100ce019403182911942407c2528125109a07046bb875f107e04ec24387bb0fda0bb480e85b309a51d7e032884d038235dc0318291091e407c033864105ba1d7c2d086c10d221ea439484871d990b7616e8f4e8ecb16842e980ba8ebf446c176475d891e433a3accef51f191d56255803c807f3e143fe80bf016a019c0328063202a0d3c74a884d0f7e1c7c0ea81c10c8200fc16e8d768ea701a40338e388ea301a4031848f093a0f74229884c8e9f04641ec838108d91d260de908501a605723a1c39d0a1d1cfe2c084a91ec5) (ReplayFast.packedGroup 6 0x213467e84a50bd620d46c28f970b41000e3fe805f0002047424780030016001c0e0884d094a20d440f85a10d6e19f466b84190915001e00580a9015e001c001805f0b36016c08e848f007e02b436085fb02b200dc03785d71dc2086416d8329061502b602f8f490239002e003800300be02d40348065001602fc42681d51af602b4749860d0ff902fe0018007001600043fe805f023a123c2528835103e168435b867d19ae02b4842400b8ffa017c08e848f037a06c409a800a8177173c2d040078006017c000811d091e01a40328063182602ec41a85a10d6e19f42458419000d02ee02f811d091e056c2fe8fbe800f019403180691826000c02d87fd004206f40d8800d04e209dc605830f1821000e034806500c6000c609851f1835000e08e87fd0176070442684a5036206f40d7803f00be123c2d086bf0ba21ae422a806900ca007c0a98003000e00e401d80bf1a0a17ac6c340bf80ca147c1da80bf0a1236243ab82011061001e08e884d094a017c24787fd0b421afc2e8805b02ea019403785d90bbe17842e6866f027a045c0038181038a10641da8841105613246e241c5807e01a4032801f002a34142f5812d1b0e0b2c0f74181823a213402f848f0ffa168435f85d1016a01a4032801504a2028c1f78447017e36cc20890e50875045e08b808e827b017c01f806900ca007c00a85370a3e341409682cb0bd6361c0eb81f0822f01a40328bbd017f14841da90e5108220ac41d845322bd001e03480651982147c6614003909a0474252805f091e1ff42d086c30c961ae43398455017e147c09e8003000e00e401d8509022e017c2cd811d091e00fc03280591de2185410982db06163cbc236881c827b047402f848f0b421adc33e806f0bae1a1409e80910db21314245413d823a017c24787fd026b1684361864b022f09dc1358356817f01a40328bf71a0902ee02f811d091e1ff42d086c30c961b042fd86bf0ba2016c0ba80b500d2019402c801502b2056c01b80bb1af6075477984e509ae36cc6db80d5081e0dcc21a85d70bb2177c1f785e10cde10e429c8e6b011e057c6608313014235ba05dc05f023a123c3fe85a10d8217ec0ac815b006e1b0c325805b02ea02d4032851f1cee075477984d71b7e035420683730bb2177c2f0866f0872065c735808f1985017e000811d007e1ff405a806900ce019405d80bf0e36017c2528291109a075441f82f9038240bc3dd405f807e047400080bb017e1c6c3fe80b500d2019c031805f104e046408b810d0f2e0be43dd8135027a07540c08149186a30b428f8c3e830301a40338065205904f608e803f000202ec05f871b00be209c08c879705f21eec0338065107e04ec5dc803f023a000405d80bf0e36209c02f81190f2e0be43dd883f0276135c3fe8117021a04d436d848f00d2019402c820f027a35ec341848d1de6139433f8db31b6e19cc06a840f086a39241c18468827b00fc08e8001017602fc38d882700be04643cb82f90f76083c09d87fd022e043409a86db00ca01641d9851f0b8a176480283731b023bcc6df41358db601a4033806500c601640a98147037a06c46098c09041e084430b883e817f047405f803e817702fc434405f823a00fc05f805f007e01a40338063003e005438d883f0176053409d87bb05f204b43668bf28177209c08e87fd00be1c6c0e0884d107e123c0338065017610bc229887d1f6a19dc33885d10cfa12348ae806700ca15ac28f8bb88177209c08e87fd00be1c6c0e0884d107e06bc24780bb0ce219f424584bd09dd02ee41f8fb50e35017e08e848f027a2134255871b104e20fc02f87bb02761dc202fc11d027a213402f84e5007e12ac41f88270e36123c0348067003e005417c812d0f2e02ec2fc8159026a34f42438d40826b01a45d8851f0dd502ee339902a80bf047409e884d095620fc38d803f00d2019c00f801500be1eec17c812d1a4234a428f8d3080bf01a40338065205d016e08e803f00be016c05f874a80b7017c36f873900021d0402d80b5039a00fc034806700ca04d47fb80bb05f240bc394413580be1ce436f8e8b0d7219cc02d8fb50e6902ee36f806500c6054c0a38b9280bf016c08e848f027a2134255805f0e361bf437c85a10d7219cc05d8ff706361bb202fc05b023a02d40e6813d109a12ac3fe800100d2019c03281b70302207c4138813205a1ff474586c10bf6000440f86d7003e005409480b5039a0474247803f00d2019c031813b026a1e9c17c877b1fee3f043a48bf11a4234a41d9805e83031ff40db805b016a073400f8015025218ea09ec11d007e135c01e83070959016e05a81cd00020474247803f0ffa01a4033806500c612a42528291109a0be402d87b10e1a20d4434813b038235cc6028d7b210a1a6425f80ac80b70474252884d052212a405a81cd007e01a4033806505f2016c3dd871b107e14cc817405b823a0a4401f82f906361e7405a81cd00b60474148831b0e59016e08e848f0ffa129442685a10d821a4435c86091e8606ec1418f4f210a1384199833101b6103c034806700ca018c5df8bc3176e016c5ca4001807e000408e8875017f0c1c3aa40018002047405f8471108102fe4208593203220c4247806700d214bc2a1883b0a76168c35c86bf08aa17440c0400180ce01a42978543023a123c2d086bf0ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x8e600083a8842b000433a421380020dfa108c0010b59083e000861083fb000428e41fb80023ff20f8c00109f507be0008ee483af000413c41d580020f8a0e2c00105fd06fe000913c837b00047ad41b180021fc20d1c00115a9060600081be82b300048b0415780023d52055c0010155054e0008f50829f00042a3414b800244c20a4c0011759051e000843e827b00048994139800243d209ac001210d04960009106823b000416241178002412208ac0010549043e0008f3c821b00047a5410180023d4a07ac0010cb103560008f10818b000474b40c1800207ea05fc001018902d600084428063000401840af80023a12056c001223d02a60b684650ded0286264863f224a12e2047c2b1007d01a608384b880a301443594067800216542f18f1f0b6d0196464904e80c7013423f405f82363eaa02dc11b20d9016600084c91a2a06a401fc4c90b6d00f609d8bb68047132427640218232127c00fc4dd059d00560c481cc8017121c354400781da3c32001c101028500060018001007e1d547c3400380020c940018067002a007c01f8127000e018c02c823e800f016c01f802100020aac15a87170dc61b9c01e8023091e001c0058fbb0e11000e02d8015003e00fc093803d0042000415580030dc6008c24780071eea1c02011c6e7002a007c0938f7700463f0a001c05b000200841b58015003e00fc0938003007900e624d91668007019403180390e721dfc8b38111000500e624d803900be1c9481d84a50e69017e74586b90ce6126c8b3873d05221dea02dc015003e00fc09380b500420004155809f00ca1c6c3b3874b107e1e5c0888b9f011a203c02c805b05fa180c3dd845b0489016e38d80210002019c032806302aa328424781af06ca0bb42ed87ba80b30084000823106d23282021c371071100fe190800080730004032806302aa0dac8a3402180ce018c1208875000200e4010848f052200fc3bd86f922ce0c9439a403f80720a442478001064a168435c86731fee11aa010c00100420c947fb8015003e04b4000806700ca018c1b3835d000e17d2010c06900c60f6c033823d00420e8402b8323000100e6000806700c60c0c12040238e1204fc7fb400b80d2018c5e640078eda1bf424986f88007055c0a7814a80030004376831f00b5000602d8001063e1f22000c003023a001c252813b00021e9c3e28c9f1051000602f811d091e168435c8673000600040a38fb4800300fc08e848f00be001c2d086c10bf61ae431684a50006002c09d80430f4e0be43bd8001022a057401c82d2800300043fe803f023a123c02f80070b421b0c32584a50086000c005813b0f4e0be43bd83590d7218b466283bb1dc2175c1ad8f370045010e001800b00be047424780070b421ae43398fb50292008e0348063172a2e6c27284871739002e08e848f00be001c2d086b90c5a1294409802321f21dfa003c0430ffa21340e080b503aa000c02f859b00b6047406084ad007a001c1fa802300b2117400540438ffa21340e080b503aa000c02f859b00b60474247803d000e008c7ac86c10d220164243804309bd016603480630e0a30d2021c05f109a1ff40e0803d023a016c2cd800700463d64361864b000604e405a81d50002018c206835b12ee212c61f8d3080470004001805f023a123c01f87fd05f20b743d4400b899e121c08740018006017c2cd805b023a1ff405a806700c6000442681d5038230b40a48d21000f12b4092803c8003000c02f8001023a01a403380071de6138c229800b029a37ac0478df2801701a4033806318ae318462f8487106a14e441d400780c6019c0018007029a0474252814717ee2fca003c11d0006001c02d84a509ae017c01f87fd00ce007c02c808f014205240058def1a4203542f58de7007210d41b983ef0bae177c329866f0872008c6f68043027201fc36980910a720a4c2a2866c801705d403384e51a8206240ca8dd519c6068c00540a180ce018c61684e518bd023e08e8003000e129426b805f091e06ac24388130b421ae4339808f02321dfc18d87c8811f130c3438eef1e3a11b202cc17500d2019c0318c571bd605242728d3d1c5e06240ca81ab1ba63384005c0f505ea1aba003c06900ce018c003800b081a103c62b8e2f029a13946f5400b80d2019c0318c5b1c5a053420c8def09ca38d2003c06900ce3bcc2718007029a37ac20c8df2800f01a4033806318be106462b4003823a1ff4034806700ca000c6c7800b038221340038419081a36542718d90800f019c03280630006302401f87fd001606f400f811d03822134252815319fa17ac6c2803900de177c33785d70ca6017c24780070b421ae433980591b2210e429c8d9680b31294034806700ca363c1e784531b2e363429c8f1d1f6a2092005c05f023a123c3fe80070b421b0c32586c10bf61afc2e8806700ca018c0018c0900d2363c02d8175016a016400a8d7302b2075477984e5006e135c6c88d9506e6035420685d70bb2177c21a85e10cde0fbc21c85391cd6023c0af8cbd062602846b4400780ce01940318003181201a46c78001023a123c05a805910ca001c0568d730d721b040ea8ef30ce617ec2528d9102b2207c06a840d006e04343408e4906e211a2003c00100ce01940318003181201a46c787fd00be0474247803f003e07040de81b102a6) (q (ReplayFast.packedGroup 6 0x3f04842835902ba07b60f681eb04da17da0fac1f507ba0e0c29d832512c107d61c1853b03ea262c29d831f151d07d605883830a7600140fa896911323a2c361864b0752253c17c8411065e0d5c14781c307120f8a1d4c53b1132126c2cb82cb034a25fc221899483eb0e0c29d832903ea0c7c4fc41f581620e0c29d8005077e07d424787270936106448841f583ea0014215853b063e2a5a101c8e1157e069608c85a10d7219cc0d241f58a7605f41d841a587523f020bec5a10d7219cc23640b1870614ec29b80b116da2d0c24b892b02fa05d40dc9167147a0be419083b882fb0e0c29b853b016226a41c185370a760c7c55440c99fca10b481040b1870614ec21c81a501622cc406483dd1539032629d891b15a23a2c0db86c10d8642142fd864b06b20cbc136841105f228bc0888fc102ba07b40f585f681630e0c29d81a50162121429d8907037210e40ba81d122ce287417c8bc0816306941c1853b02ea02c417e83dd02fa2aca058c1a5019208841c1853b087205d42cb82db000a07440588489057a0be418d82f3024a104c07f80030cbe080c0fa812100020e6c1be8a9489130efc3c98795118a280c0dc8e8b0d32421436086c3097a130425f8a250d22192c5258f5709c20d640e983e901b609b41f78436816314ec29b80b108fb459c47040b18376168484286990d721b0436184c1097e1824348864b1e86138476180db04da02c45df40c9834a0e0c29d80c916622c44353891a81930e0c29d81a502ea032458189070372044c23e848587ba2a3a23ec59b095a10e40e88d2d0c86380a064c3830a7606940ba80c905fa0f740be8321149614ec542853b05622352064c59b095a08841c1853b087206940ba8597000a074423e8483057a0be418d82f3024a03fc20983890cbe070c07b8ed50191120e50986a7118911f60ba82cb025611f447c81b90a5634b223ec2b1209a23820bec3dd02f911c624b846d88d2140c76b443b8b1204f41d18f5c8753140c23641a58706069429d89ac834b0c940d283830a760c7c53c8329070614ec21c83a913ed10e621c8b310936246a21cc4a3092e241a1d4c3830a762dc41c1853b125e0ea45a34413844200141c4823e875300142d086c30c961b2c197841303d23f0408583bb152d06962cd83830a76069419483a907630c7c54243a9863e27dc7e3892e87070e0c1d48adb06322a8a1d4c3a907062e0c59d800508710e0e1c183b106322a7a1d8c53907062cdc1d4843b16f50e0e1d480050762181c3818383067e02fc21ac1cb05fa0acc1b6438387620ea41c1843516a5119615f834505ee03fc0a183170056181221ac2210e06181c2cb8005007e132421a80590b7606bc08b81d5091e12941978075038608f417c81e91ff21684361864b1f820d644fe43b187620f74552445b8936124c47943b187622cfa21fce89069a12dc146903087630e0c1d4845b08ca0ec44b189fd0072236a1d8c38308b60ea4232843f162e0ec424d892687630ea425283bf0442165c00285a10d6e1b0c33e864b08e20cbc1d8847b1f7a0e8c09e8ea505ed0ec62cb85850b12452417b83b102661232238c359134a06dc49344658442165c15e82f906360bbc89b81cd069a3c0c061828d0386135484183cb09dd118e23382cb1ff23d8222dc59707060ea41f1843f162e110e2528f811eea187407c837d225910fe23384931ff21d921f1c2f90636104489b81cd1e060d340e1828d21060f2c1e684f287070ea40028383064a0f8c59d8adb08732d542ca84c90b760cbc1a4843912490f8e1f18539166e0ea41c1843b96a214e456b8595000a13242dd832f0692248421cc4351d1606bc7a6438387c60e0c5c1442b894a10ac1c88f7e87c70ea400283e30c0e1c0c0868b53086b02d48af442b894a10621f1c3bf07520f8c0028b17094a2d5c20cc45d0776191c091814a87c7249c1948fc914710ea61d48b6487771174323847f07460e6c1c8816700610ea61dd83a9063e2a8a1ddc3a906520eec19283a8877b2c0436443bb87762a7c1dd83e314e644340e98221077600141de832f069202fc4fb80751dae07a411e828f01750ef688683bb13ee0ef454588d108273d6436085fb077e088400281c1210a0a3c11e806b00e6056c09e8133095d0ef60f48a8b077a3d62208c22105da165c206d12902850f8e55283bb863e0ea655083a906360eea1eec33905fa20821ddca29122a2cac4cc916712290ee60e88bc0876f125c59d43a993462a8418d800f071f45b4491438983a60efc110859700e601d409e82ef05e60d2479141d38782154c8414125877e08842cb8005057a0c9c17782f3226e3a240e9834d1e060a340e1823b2106172c1e6812501ee03220bec3bf0442165c002833f1fca4084790817d05de2144894842d1d4204f405f88b7012a42b21c1c53916f50dfe250856886e7046c66443718e161a821b3c16f05ed0d760dc84990bb50cce40085b8835306a42db433188ba3dd431f84c921290c4e7ba84c9113a1872187c59303e2162a183c00305d90bfe15182ad017d0bd62ac85bc85bb395c6798e631cba369c0058e5285af02e40e642d388ba445a162c58d03520fe2158d00f0ba63d62152c0e101490006000847c8527000439d429180021cc213cc00108c506a600081a884e300041c7425380020eda122c0010c99) (ReplayFast.packedGroup 6 0xb5c10a845303b615ec2f68560853b0a745c0429f88b6307457e40459fbe01141ef429d844e0a7212ec25d15fe126c47a429d8a6e000c58e853713562d14353892c84bb1284249890282fb0fec226825d0e3902a6054817d04e70c7c550417d8152000c29b80f3863e2a9a054c0a901e62d920b2c0111b5503ce05489a3015244340b280f30b2a168436086c30d22192c19a40f384a22b64054c0030a6e2dac0b2853700060a7414f89a704e600e429b80030ac60d0c07982bd06360e0c54a859502fa02a41be4383800a19a41abc6b50a9e08521a1d167125109ce29b8251000623744b284a322ce09ca14ec53702ca165401c82510006158c2cd852703a20d5c256834301e60be41c1869505390e0e0dd8e0281e72194460878b01e6252a1bbc0050afa159422b81c486af2aec4b2905b04e709cc4ff43438a6e0cf41a18f590d721b0436186730d22192c238833512f50d0e57f905b130d0cf624b849d15fd0cd614183351d8509ce18d8a7482cb09cc0b28b68830f107c2ba416584e6094401c856315ba217c42d892701e6269418f8aa481e7128c2d086c30c961b0434886b90c12070476684e1210a0d6420780db035a09b431284370bd202348018601030e03cc0b242d3922a1274479427384a2000c29b892d16de2b8c0e0827314820be419483b884e7000c29b827305a62dbc49684a322ce26ac85b8b5c85a72dbc49684a30b362c747e38a4105f20ac62568bd0853f128c24b890282970e440a5429d83a2252c17c8e0284e714dc0018aaa84a30c64128803904d70ad435e425184a20cfc5584253874601cc1ec425180720bf415a836d0afa0c9407581ce84333b1421281ec842f3c24176420389fe1bc20fac06b024d07b622e81d3916e03e425d41c3867a04da0bec45d0b1504de2228457017d04962698349017d035e1a180be80d722d423d4049809222e424d8a0a8093124c65c4003800600e406b804900d6291a001c1250072035c024800302b60884058806b0b2e04dc0be8ac111ca2b1456e89c912da19840f58fe90e7904de092803901ae012400182210162114c8a98005021a076c56088e5158a04dc56e415b855e1af2092c039044202c406b80490006114c8a9806b0b2e0014092848f02b605f40bac6550926126c47e415b821a3db2092c039044202c406b8049000601ac2cb81250ac605f40ba815a82fb114c81b844309a905d62d086c10bf605d40be88fd130606dc08890850c5e05740f68fc082fb418c7e14175924e2c5c35389a482b7242c7e48b06824b00e406b82268163152c1e0852e80930bf415a83230fea070c02482fd0442165c05840d7844200142a48fef1b760d242978429220602fa035c2210b2e0af417c831b02fa0bba001c06b0126000c2cb822101ae291c15e82f9063610441798ec7024a10fc4cb4133942e12b417c85c681af0efc2cb80050652285c21d8a2708ba0eec129858a80d72ba4035809381262cd4251890a8127125c885406b80d60cbc5ba85a10d86192c365893280d70efc1108005012601ac039813d095e04cc113868b0b421b042fd815b1265024e113868b0442024c2d040bb88ba0ef2001c2210b2e00e400182fd056a0c8c3fa81c3009202c60588321041502c601582c12285000e01c8005000615246dd8349220602c2001c17500060be405d8a468007000c06b417d9e060d340e1854d22a60f2c84140d7a0fa166c23384ad0b8d02ee83e817c800700e4002800303a60e2410a81c280070ca401c8175000628142cd8467095a41f411085190ac60b6c71180bb04a20abc725826b04323a8c14e40bba0fa3b5c0f589c511460ac44e140038652166c2338039095a41f41df82210b2e14642b182db000a10441978e230176392c0e1823b04d601cc10c813d0c2a0bcc313800306ee161470186c901ae0a7a05dc28f20fa02ea0d2d12902860bb20bac4670442165c01c859b000a422c0ba84ad034a0af417c832705de0bcc18d814300560064758865d04e6049478184491f4e33b44a041a583a2119c0958ff91a5a118c37741758072422c19481751f9228a44fe81c10d3212f47f78a3882eb146401c85630a7e1a8c770908b08ce08842cd82db095a22fc76b8217179502c60e980be80730e0c29d853700722d0c0588175064228f20bac5370a7624ac24d8325135204447e081eb0646279a058c3830a6e14ec01c8b43016224ac24d8175147a0be40d289a90d4e2c6c2528bd0834b00e41c18175065228f20bac3830a7600e429b8ae1168624ac74586c30c961b042fd849b02ea0d5c4d44175870614ec01c853701622d0c495849b034a2c6c5548b5b05a62e2a09bc49b034900e61c1853b007204dc50e831b151d04de101803903ea05d41108597070614ec05883a9026e110c5124137857a0be4179814301ee040c09b43a9807207d41c1853b09060c6c3538a84840700e41c1853b118a0c6c46a4039870614ec10183dd151e07d401c820307ba0e0c29d88d4840707d416581750b2e02c41c1853b0406241c1d484a11606110c59443a98a76459c4834203870614ec05881f5059605d42cb82030e4e126c221891084070e0c29d80b103ea0b2c0ba85970406110c23e81f5070614ec2d086c10d8617ec325891106af04440db8356840714ec101905d0b4223e436086c3022206dc2fd864b06af))) (q (ReplayFast.packedGroup 6 0xad4002845303b6454c2bd81cb03e902c600780b112fa02c40018005041e15246dd832f057a052412382cd22022c52123c62d0c8a2af47618b0e841f2c8c058c00f00060014058820f0a9236ec19782bd02920b641238ed685b312744ce4247825207ac4a2420f936202c610780030b3600141238f070c5618dc16c85930a9236ec7f79103065e0b8415e820d029202c4296852f042a02fc2c284fd215a26841a3820b099e006445b42d99e0e046c107903f20d9091e0018005048e15246dd82bd02923f1424e8a62829336ec229814909b50af600282b506820ab609b857a848f000c537420f800a1974123844907363c4c107840b094a172c1ec83c11d4e3dc422e804d211a134c44e4247800a197459180050cba26c40078f07023618cc31a86790d86091c1c0846e848f112412385cb1e920f7a123c4490815083e224839b1e263e0410740459dbe0112115c5a10d7219cc2348b1883ef15fc11541f58a9602fa0d4c1ed1ee9042608481f51ee9041626481050b7505ce0028382821305ac08441299f7e192c56c8b651d86268a084c45d1d8a12ec26383708207268c8b3892281ff2d941c789a281ab000c53240ad82e613242f240a983d20e0457940a382562e7a036c00f00ab3f0c08d89ac8007000c02a800500da07dc10380af1ec6123c001805500da0e8410483dc80db000c02a80678742082428981030b0a123c208847e80ab019c17c8003040a0af416c83290412015409480f9063614442c2860307f5019e1eb80a90b2a000c0028067082601b410381f701460d241a28a95099200fc13c8edd0969028e054806708260f5c2ca85bb0b720ccc2648287043a02b431180a900ce104c1eb806d03d2028a056c0ff082e0bda051c1a9079501b605480670b2a000c00280ad05fa028c1a282e705d6091c4f1814f0b0a035402c806d0c86042206ad051000a0d2405a80d4848f02a4033841301460d1405682fd000a0d2405a8247055a0ec403a83d3017e01b426582d709e10ab6248915f1529091e00180a900ce028c30183450b2a144c54a822b8b0a1324367803e8147000c30180a900ce104c1eb85950b720ccc1438281016e087411e8073045606a40518fa504c908ae2ca85bb09920afc18f83670c45028e05480670b2a16ec001860308260f5c19980b7043a16e4140823d00e6028c143822b19ba02a403384c913b908ae00180a900ce104c1eb8595066608742dc8281048e08f2056c0a900ce104c1eb822b068a02b403682fb0353097429c8727151d03561e983b1055a02fc26584ef06560732056c48f07ae02a403384130456000c0548603068a1062036c3490b2a001405681a900da03541d8422b8b2a16ec2dc833309961994115406780ce07a42cd841507950e2607a836c80cf0e24033859b01520d1420a841980060014288814f09ee106417d43898c06000a158c41505610bee1df800e80cf019c00185110b0e16141eb80a90b2a0ccc2dd8389018603fc26786030c9108ae140823a80cf02a400280670a9e08ac0a982150afa039c1d8422b8152000c033854f0a22161c1bb800505f608ac7748215182d08ae2ca82f70456107660b81528833059c54a42fb80ce001417d815288271654002825786ee095c1c1c383017d10460858fc3001d0dee1bd8edb0b6d0fee3248a9487c73f0c4fb4397872e143a1ebc00309ea0f5c102851087af02a400190810aaa1654110901707ae11941f183c700b22a521f1c00501520f5c00190810aa6155405a80bf00ea2bcc1ef81e9091e0f2a1ebc59b07ae10541eec1e907950f5e5ed800287973b5c0074067800a15d40338576877f0b2c1deceff1f850eee29385391d0d0ec612182e904790eae05f83a9856e305a1c4c59505ee08741994383842a11642be4377869215442f1434d8742129415cc00502060ae423c43058c0639540bd81e9021610e47e042f3894a3ef408182b988be118411a42918a722e22054c0a90a720a445c440a981522e3a11cc279096908d610381f70061083e75383d68207144c2c284788153000c05486bd056e114c86880051e0a040c099c26b051e332c216905309de0c7c27581af091e29ea081c2b70a4602fa06bc36909dd02a600180051f9a053c00c8103074202bc054811f08fd02a60818003000a053c00c8fcd015e0e8406b8209015211fa06bc003020642f42bf83a10a2e00140a78a55005a083c06b823905e608d411881328473089411481338af60dec1ec40d78206000c002820f074242f42bf851722ae111422b80d71561040e113859b082a000c002814f0572083c08182f9040a0b6418d8f7901ee0bcc178821d0699040e2cd8291000600140a78239057200b41078ab1026603fc0818251229504ce2cd84ad0b421ae4339802d060a0e04234813311fa459c4c143058a2e107411a850f0a2e10742bf9154857300140e1c2fd056a0ae42be81c3060a0db2148c003000a053c00c8fcd041e165c27a829116c50d0e0de850e853b0dec2ba4239873a41dc2248403047200441eb4239873a112483b860307564144205829d000a08e4256429d813e3b5467440a981ee049c02980a884a31a8404440a9800a145c28883ad037900e62288441017d000e00280390152000c2ca8257042a0dda001cb81000614dc128831f1555094614e80a904a2000c01c800503b6) (q (ReplayFast.packedGroup 6 0x3b5c08581e908fe161428941f58992181c7f6855503f5045602d8115063e2ab20f9c2611f1d06ce1d08208822b045402a41a9894a3dfc7c0845d0c7206a41c883e8822b016c18d8aac80ab003c0d9811500aa02f41a68dce8367045429d8055017a12941a681299702040c5a94115817a016c02a84a5171e0c4c5af405580aa0c9c29c8b190a72029e7e4892880ab0ef402a80a7111a126c4b940a789261284447405582560ef42478115089e41dc09480a7017a01540d9811b09422e7c783906d17660fdc47441b39646040c5844129840e0e9208ac32704560c9c29d829e8207164c02c40bd801e045405e85390252040c1d0898916b104a60818115074213d428981e90b860ae2081c103017a14ec17d4103820602f208ac00f017a14e408a8b19134e416c5b54115822a04a476b8fc30b423efc0f486f50d721b043258af30dc2164c3398691070211a4587897d06320cd455e4163841e12741484115817a14ec02d811503e902f6007805b08723efc31a89ad0d1224ba054c48f057101560548055069a07cc0d980548153003c0548055017a123c0b185391b9e0e847bf8b5882c702f4247805500b6058c02d80bd015207fa05ec0a900aa02f429c8dcf07420b645ac42a382163dc205ec0a900aa016c05e830500b601542178b5f06ce2dc205ec05b170a14dc5be40a9801e016c054907700aa02f42478f81054614ec5a942a3891e3e045af40bd815241dc05e81038a76040a05ec0a9089610f40f9842f000a0a8c0ac8f21026902a60078055015202f429d8a5505f5058e1d08f7f16bd02f6054805b087102a602a8163015214ec05e825d86322a820b1c3a10bfe2bca054c05b085e0a8c036c3191559015600780a9088e058c02a833d00da14e44cd849d12f501560b1825d00aa14e44d3405580b601544bf41638152111c0b1833d00da14e4293433d888e016c83b811482c702a4223825d00da14e40b1425d8152111c83b833c8153003c1938539077e0974054897b0926261a054c1f301520efc12e848f0b2601644c9425d877e0c9c29c825d077e123c0f980a90b260164584905d164d0c362aa80b482c73f1458c40a9801e02a40b1830d161d0a4624b8a5682c702a419381631dbe0a444be85391dae07a458c8aeb13a22bcc04683cf174502a683e83271f8a0a4429c85a10d7219cc4d38ed7015211a2148c22b064d01b602d8e8700d907ce0a481f300b641dc1488b8e83e705241c18b63074211740f98fbd1e590e0e52389b1164641745a543678dca07ca0b1c32302c508ae29d81f592f23f0a0bdceab0b26436a0b1c16303ea08ac0bd81b383660e0c1b341b3800a02d42aa8f21051206cc2978585078a3ef21c1c447099207ca115c22b20de07d411583830a760e3c2478f8116a50e3e007839b1f86042c7b88b5285b341d47b8422b83ea08ac1c741ff83fe14dc16c438f870614ec17d80bd8a7616843608b6515b2268c5778691037602f21c1c05b085e10e415142d9876e2d9a151c05b0b421b045728b71135a1a4471b41f583ea111c837838283eb058c001859b000a0b64227905113c6080420081f5054602d479a857f00b6170420f85b685b30b646e7832685b3164c1c183270a760b64247805916a50c9e193805b0e550e0e02d8115067b0c9c29d82d301f50c9e02d806d80da2c7a115c3a120a107fe5a1849716d9058e0b180030b3605247d8820120a210041e881f50546390a0fac2651d0226820f9cf5708361c3a0b1c44f0291056e1ea82408293016c5c7853b17010456743853b0291016e02d8327022904de1d08516822b016c157857d00b60c8c02d832b088a115c224805b055e04dc0ad80030b36001437f816303ea07fc0f980af00620fd475a912d022a16620fac9a11d020a2c132822300363e9a0b1c16300b506ce297904b0a5a0f14890413780b60abc09b857c8063049c0188391000104de02d800502c6153409b415b80b60cac02d80050dfe0e0c32e832702b608ac0a4853703ea0cf459681b320ba2c32115c05b0dfe0e0c002865d02b608aa1c1cab1063a016a166c2cd001d0456002811502a615da1b8c30b03b90d9e7c58b5280b7016c87180050aca0eaa17cc44919ed0b662d086b90ce6248c58a89a30e7a2ce2115c00f1dae08ac169cb1516ca416c4d1422b8a6e140c11542478b421ae433984691611016e113805a841f23342508a5a826742b41fe83da80b7016c10784530afa434489a8132841f000c123820f0742033c10481d10d16166c1858bc0857b128c493420f80b6083a14ac449073605947894247848e2c8c24e8b74848f016c2d086b90ce6083c591846908d626c41c0811b0412291a107cb890a6e2e020faca2b141d052614a82d28253166c20a405b800a197411380050cba016c058c31b1561016e00780b1000a2f6c0f4865d14aa016c76b8b230926263a02dc0b117b607a47f18381000a197452a82cd00b62c8a067c319156102c60078129016207d44d18003000a091c0a480cf1ed225120fac20f03e9091e1238944825302c4001800505b215246dd82bd065e052406782f91ed204a417dd10d16c90be64e389e120b20b8624b89d685b302c45c089eb048f07ac86b8f7716c618c4247869b21ee3dfa0fac0b1170207d44f58b75156e3dda067cfef019e11741e084ce841f152415e8dba83eb) (ReplayFast.packedGroup 6 0x1a5c0f58939075a3322084c2df0d2e07ac0849167116610cc0bd88a082131a5c0f5893b19921684084810b04ed029e15a85491b7615ec19d8edf014d0a9e1ed817505660a9c34b8fc903d62292159c2df054f1a5c0f582a722ce229c4578cc91cfe042c1c08f7111550a9e49d8943199239fc08583811ee224f20bac3db00ca1a5c0f5893f22ce22b2049c06503f2024c5b489a5057a07e402d8a3922ce249a049c0650126003403282a302ea016c2d18fc31fe6042c1c08f71076d0a8e02d8a4682eb00340ba429f80062f4a108c33f0b2a06a417e821d04220c1a0ffce1d137d06a617e8221081a16c2032c00d00c9042649e9167115501b60f5808d19bd0196032848f00b601b408481a901f6167c35c862d121e1a244c9410980da016c47b80fa80db0194247805b04d601b45af8109155901b6135806500b607fc6648a1309422312032c1f904ba09ac032805b0b3a01b47f980fb0702332415183bc80cb016c0fc80651ff23f0c7d58a0c80cb09ac02d85a30d7218b403283bf01f501960ff82cf14260194504401385660a9c00980be8093273414f8e1d009105d60fc805b02ea167435c862d07ba0e941f643f5917622a44808ef9120506a608481a887db08bc1678a1687c31cfc7674061823e01820cec45309dd05860ce816080970e4402543dd87ba2c5a084c45d02110a6614c90be87bf43342db405f92ba2a04545849300bd0e56482839487bb269402f8a388783334c80541af835e401c53b421982d608620dec585037a11fa199c31915290bbe23d806b212d084617e857f0b0e0cfc177833283f307e41e08205863e2a520fcc3c1040a07e40a4831f0fb60842102c00d00b60f0418f859f0d7218b410289f687b7016c00743d79992042c7ba89da879f007408243c1826e016c00688f7001d0ef64c98fc30777044448743b7932e289c5a7916d12250eb6452811113690e962ce86b90ce601944b88aed1fa623aa1d1c52907b10e5e09a840a868300e42be42dd89c6051c1a485ba83e73f6c16e404f809e07ca10fc3411e41084e10984a309362612071c21f01c50b8617088ad093627521cacb2f093624621c7c4a91fd509e613c83e7097612d40c78f2d080d0e0e79585bc8163255c2ad405b8636016c0584261884e16da02dd0ed00b62aba111c2230c3e09821bfc4e50bc908461d0821086eb3a4476c85b886cf0e8c7b8434fa13e01341f8809f080602e483f434d846e34ca059c0870166112438a42ef8b2a0d2410e82ee866b070419a433d87e2100a19cc707099209f41a48edd00d10cd60db893e837306e419a81c1133d0cd647181b912d50cc622483298736102a190c32111350c9e0548aae81cf039c0ee42bb81860d3a11fc281057507d612181f5047d06e60dc81b715a50c8648e81bb11c50c4e29d8438849309247578240860b42d425b425f9c1636c4647425586722ac2005c2550015073e05b81ce806f097c8704035806e00d45cf4303890e3962179c909166606e44c642e38502156a16cce591c52147c73342b987420bca0fcc3ad02463dc2071ca35034e0e9c678909f009e00040fc809f0172038c1f68eac8557165414884c9007e01a421383e901420a66016816c85230d14383427d8b2a00fa10cc45d04320dd425d41f1857e1b1409e41bf9f2607c40df427b87363dc213bc23b1fe5098614585b8848f251408d89d084770e047b8422b81e6162a10fc3a71ee1086622e913f1d8906ce1cd81b28427224424b888e841f06e44e242099d3a02220dec123023e06f2102c8d321f22a0a0ffc7210a5623e20fdc5ed021d07d613e822283db181418b41b3888e3ef42018361206d048609090a31d722b320d1cd1503e903ce2c180f282cf1134205416381d63c9a0a4c02d02cd04fe27b83968263117c1ca406188e6084a004c0610011012e02583e0825302040d1412192c6224c0e089988153016c2cd830b01510456619859c820b07b41f48131043103ce2c481050c7d035613d823a80b70ca402d40bd882a02f2060c4ad17a902f62568e6080b70c6c02d800d12be2a0c1bf88d280b70ca402d8303015300345e9405b8636016c2528ab106622a52053c9c1174a257c0468a7c80b700340e88bc514ee1ba4469405584020aac121400d8006003402a821f14dd015602d8003001a01540b188cf14ba3f1c007405b8006003408a853914d2030402d4055801a000c0538055063e293a053c1b300b7003408a853b01a9003608a853b00b6373c0538b65154214e449184a31d262ce47df86b70276192c2ea867d0916123417182e5098212fc13b8319001a0a6456c40a78292164c5a981290992123c59c85bb124604ec75e405b80b60e840d9800f015207ea02dc05b014e03cc05e800f02420c7c54684971535048676b85a103d21ae4579867307020c7c2348a8281e7016c060c20517b5016e08a8539014e016c07980bc80b7016c08a8539014e08140d9860306420eec2d086c116d624a45788adf0d2243a2053c0c1014e01541a68003027e23fc0908174827f003c1a6805500063b5c2d081e90d722bcc339838108d2091c5918121a0ee181c2c9832509923fb42dd91270aaa0d2a053c34d0182045429c800f014e2c62060c3290182081408a853917b624a458c89a70d4e2d02060c005074204fc7de85170242117c06041fb9f86)))) (q (q (ReplayFast.packedGroup 6 0x15d42728051015200dc18f8101156900de04284e90afa013c1038037049e0ad402d812f01d215d4782832d05ae0a4c0ea901b023a0e4c287408580a2013c85784e7048a15f40428081010e001479c83690462089411980b3015220440d28e5c81670b6c6428cf31c8a09045e4405188a615d42558d0f048a13aa027c0511ef613a4272857d01ae03a40e680511ef613a4272857d01ae02cc18f804f156102ce0da805080df01bc0a9405188a6014435e836b00b614441858bdb0aea02cc27582450c3200940a1814a8167014435e836b01d207340c6831f0a22161427284b715290146229857504d61af40748bdb0a22145c2c284f90166186427582af039a0f4c0f38051063e06340fa8f03096e07f42a78275000a07e410640b38d7a09ac07480b3044e0732059c5110afe09c4037cf3903f221da01ccb9f1ab634dc6a9806f1aa1009e18e817d063e009c2b28719016600e2013c17d063a0c7c38e80270d6a0adc15480390e2903260648a6682fb0f94043817d043608545f7417d863602241f28087063a0c7c0d38ccb02fa3cb20d3c5650435044e0f083a7034e06f2051c6fb01450336089811113dd032e06580cd1bf5095e0dd90070b460cbc34686c0831f013407c818f024d034e2be82330a1e43ac1bc80d284ab1614286847e849b3f2458b41d994620762124c10d0487132401f828d0b75090636386ae84772f240c182d8846f04ac09380fd08f108b632885df0d5d08ae0018e1c84530034776421b842a0d0210bce65060636a2108cff903ee1bea106ce1f0ed107ae20f80be83bf11dc71f41d9845628da0e1c2370699006e00d876e8353016c01d41a59cb60fcc6794195868a16e20b2c22f175d052e2bf8587229e4532094d0730d75047608e831681ab07a40018e8c81a70a741ec40c983d6016c4f940bd801a167a057c0b706950236272816d096d015680590be809f16341bf8ff080770bf401880550476023401d82b90646013c0018325025602ba05dc60303f1013e17e82a480770bf4046803b05fa36f405e8003172100ee17e808d063214041a982db08ce0e8413b90510386155c05d80c90006019c7138e531cce391432b86130c2a3b8430786270bae00ec1198e4d054211e41ea8e5c80770904642803b0d5e0e3467983ef009d02ee0ef80d4811b165419f81a480df147c668405580620bf411080550452180c0fc813700de08441928323011901be0e180c880ab00c405d81d905fa015410d850106a6119c15c83a10492070c064800300ce32147228e53044a00ec72680d300de17642ee860f0c520e341c5829b07de0dbc0948cf2819336f417e8291172102ee01882fd00aa032405d80031ab60c9417e8dbd000602f410e826f02ca07e411283191cfa43647ed40bb85fa0a946de82fd082a12b405d8d56819300c41d08f71066502ee19286fa809728d40fc4031809600c2057c22f1ab5012e18c8211156100c617e8dbd056202ec03982fd0096165419f8325030200c405782c301ee0bc2025c0bb05fa02bc025822d1e120d7c176404b80960bf405d80af04aa085a025c2fd017602bc12a821b00e636f417e836d1e120324025814b064606240ca83d5079a0c641098e8f09a22e4400181f281930bf44e9836c815f01cc057821b04760982057c0af00020f4c23d40bb9b7a0bf412b859520420cfc1928543034a06a410680bb082a12b40ec8d57049a1bec00185250b3902ee2ca833f0352032481080bb056a0b8a05dc2fd0b2a3f9419180c9099e02ec1214257863236f417e829f156908ee2c0823a816302c41fc41fd8b2a095a02cc59500b207f48af4165a0ee0592152c2b9042209dc192808d9b7a1bec095816513da26cc57b808d173e172c15290d9048505962238385073a0592153c377067e3f9415a83890af90a462ca9021067e03240a78665225109de2cb90c3044213d45d340578416015c5654275889a150208dc9af02362c8212cc68b09c108de5cf823704b23512098c01d0261098623d83d308fd091e26383e500d1048e0918366847716142c48ba68457292429a8a3e843f0cf4204421388ba0c12108d021067e032421a8153042202fa029c053041507f62ca82dc830300ac160821b2285052e0a581808137026c1cf41f781fe02a20bdc44b1d9505d622e84cd22c504d60fe8260822b13342a98fec821302fc09a90c681ff0c94024c0490151029e0f48eec8093003402d804880db111c1cd9037094a3ef439984f306c21aac2024049864601240078e1d1992042c73d823b13b9019670e89ea809314040078e1d0092091c08a405f865e42c2022c05b00da07e402280ff001d01160fc806d008a000c053810919920444493890d0b2a000c03681f90522019402f41099472288414889f4814f26944c8829112b9017e02f89f480db016c0368045000639ec1c0800f1992042c7b883bb1325024e0018f7280db003c022800311ed019622e81f70455011605481f900ca011417d805b063227d4468916712b9011619180650126029c0ba821f0626029c0328109091e01140bd84a3092e0b84109806d11cd087e10f82b50a9236ec19d87db055905d6191800d014e07e40ba84a3092e016c1fa417582ea029c032817b891e166c70e83d704e905d605380650213016c45e40a786460034049805b07b60a9c0ba80a70212) (q (ReplayFast.packedGroup 6 0xe5a016c1e90216012a011c20120de07e200ec00921f1002e4b78b0e801318cc33c8f46800f001c08184a50046132400385e7065e040c24780371a2a00240548003216606bc02c4009805a008c1f7801d0016002402d80070e46155426486071a2a135c05f814722be043c07286fb1ab22fd46aa8035190500b6004805b099200dc18590b3155d008e0038607099202842f38593003a0aac01b83110bc900760038d1503460c34391400b8992227402d800702061c8c00e81df004600b407981270256011c22e800b074500b6011801d000e164c0d1800b0b12111c02a4023803a132444e805b000e164c01b8f57097204ac0b480ac8017016c00387230aaa13242c980371a2a17940a391170015007600387230aaa132468a90b3016a016c264800722be068c7998ec50255002600384ab0205001e68a84c90012457c00380230b1a255c00e857308b2071200ec4c9004600248af801d0161008e004915f1a2a008c2ca82430169008e003800922be3454011828b0169008e003800922be34540eb805b006e0c2c004915f02b6008a003c00922be007401b8d1509920fe413e803f0b7a016c2c084b500220c2c05280070512039c0f7401d8992106c210808e8017007485f40099a2a1324004800b038e062431f84b90b02090c09a82488017002402d84c9113a1874004805b094a04aa004c00904fa13242ca8d1500160924213818d0971002e0048037039a03a426490b30672419415540099a2a132400484ab0589002601b80090152132402d8b87001601a401f802d0b0212d4044801106960a241858183179101a6005805b006e002468a854f051a054c08b80e506e100b602d80370152132401f8581096a18fc0448011062a0a140578e730696030c18581cd013e0cac10b866313b1002e02d80091a2a13242dd85bd00d216042a78551096a18fc086808902da00b483283e8801301b400484c90b76160401b863f19d607340b48326801301b426485bb0b0218fc18a85bd096a3b240088ceb00b6002c0518037018e071c07580e501be0c2c81b8211173e35546a38d4b17ea34046ac8d5100f2103c13481ab090e0022036c0a3099201b405b80b901ca02c4043406d806e3454264809d03aa0a34213806d0695027604e8289007e160426483f900b600dc25a801106160296054823b170d0276264803f0b0218fc01b8d15013a02fa051c03701d201a4739831f039901b682081cc80d303a426485bb0b7a160414084b5084e01b2005c0370992005c00580e900d20c7473985bd05020cac16b806c80d308fc1c1400b802e00dc264800b097212d42c085e5048600fc0b482d70ab5002e264806907f200dc2de803f0b0218fc0548b870022016c185809d0016039414982890475002e01b84c900d216f401f85810c7e027404f83f900b60c2c0548315001613a40558155068e235a04fc18b03f5002e2648069006e00fc2c0863f013a002c8558f70813b030c16b816905e9002e01b84c900d20fe402d830b0b7a00fc2c0863f050a02a418a8011001605a417a80c30daa0f62005c2d70df6028c36a8d551a8e352c6808d591aa2002c6a74069802e109c034855a810f016c01b837080db3454264829303aa3c5431f4069816e090c2c0863f0992255c01b806902d20732034c327006f345426483191fca0c8c04380370392055c0e58069017e33ac2dd85bd05020a1c02d85810c7e3ccc0b6802b003200b404f83e9013a01b4052839d0815029610582110386270204ec087099200dc0e4831900d234540ab85bb0b0218fc0b6802d088e0fa201bc32522be021c18c84c9013a400401b80a0813b0c948af808709920c6468a81b10b0218fc2238036811b2a4446b813b14a1021e2648319010e457c20d832500d1021e08a80b901860c8c2648fe5063207241238069014a106c2138423143204d4275824b07be16f42c0808d062a0d8c1b2802b0c3e07741e981f30476020e0068b8680df03244de405f80be12a4498405f80de24bc006805f026e07a485e848f00b6003c5e7810b04a9017e04380d3091e1294041808701ae027446d85a30d821a4444981210506401c25e805f124d035e0548087091e167435c862d01a604dc0f4805b0599034e18c88d0813b0c7c4684087810e3c4c04e805b0262234c062c0270411027604384490736123c2d186b9013a0c7c1ed861b1141021e247808701670c7c46940878a7a0112041c4a5123101be252806f1231020602d83ca80df0f6c247806f1f86042c474827b121d01be006859d0d821a4435f85d10b5240f42a184bd126601bc1a980a90b7e234a037c8df0632234a028c1e9045100e622e84b71ee22c0484b40378532041a00bc017006e1af42298f6d22be00e45ed84f51fc60f1c0288581044a14c2028c037002e114c35e84ef098e456410a404f8a2e143c27b82348073005c01b84ef098e332a014c0a916c100963da872e802f005c01b819c802f014435e828f21a20a0421683a9006e076c02d804f07d605042d7815302e6199c0418017004a00a4040812d00de3b6c0cd822503d208c439b80391c4d01461d78050810b016c1854051a22619ac062404f889a0e7483b80d30c0500de0278263006e0e740b34037810a13a42ba8129009e081c7e6812f010a139411c8037025e07f45b14037810a13a42be82b5025e) (ReplayFast.packedGroup 6 0x1294085831f013e02c60078b8d13d22dfc57340af87363dc4005406981562b64055804b0d86192c35f85d100da0b6c0078b7916fa2ce45b2829702be3a0c73590c521ba036426c843103423f0c0348692814b3c240a1846108fd0206194840907aa4292011c07f019e02a2006c05b001e003401180810151020e00b824d124d01f625d800a805b147c04140239dda00b4664401780b6003401180b1014a005c055807f00961ae4316805b015e0c744a24023814a25f40028007157a2c3c006807d00da095a00bc0a5000e016c00b82d3001d005e03f804b0d86192c0528007000a005c05a8b0f157a2c7c4be81bb1cd6008c4e840b5800a005c05280b5135a016c05280b501f63f2444b40b5801a016c058c373001d024e049800e815f27dc37082ce814b01fc195831f014a029e4e080ab1541029618f80a500063bb40f480ba814b016c4fb4007800e002a03ec59500fe01f4003910e80fb165403e807f800a02a203ec07d0b1a1654536407d8b1a2dcc2c683db00fe01f40508981063e2a1a050c35d126101fe2c6807d07b625bc498407d8b1a2d2203cc4b5001500c65a689d918ba2cf2012d0c10b75001600583250632016c00280310efa0092018c31900b60c94002810b00f2001c2cd803101fe084413d804503d201fa002c3250632001c02d80a1000a1df40bb807c81430c9405084bd063201e4003805b006203fc17d85a10d721b0431686911536234c1678ecd129101fe17d807e81433f9403c808181fe097203eca830dc23eaa03cc00d00f2166c03e8007018101e6033831908ba016c03c8f75139e0c941e7407980f20e847b84079801a042c24781e900b601e202acc2702f22f92014c31f00b600a201fc0db081e020200bc023002d00a65468a8313ee25bc4694017815201b400b80a1007e016c02a80a7005210742bb40298052005c1cc80a514aa0e8409b837b21d615cc07685b90b6e09fc0f5877d099d029e3be887703f201b42ff8784814b153c0c38f2880ab00a4767403f814a016c089803f065900a605280550b1a165401440558afe0e64288850f03c2029402d877d046a086402a40a587420c9419983191ee211740e9907305f20412032ca4700ca2e02050c0030b36030204bd07707b6000c05381f88127000c776406980d203c2048c0690121022e03485e8810301a42f74059813e014602c80ab024100de82283a720a2044c14a40218576134a005cb630042002c1028051006e022c17c806d008a07a4040408b811603fc5a9408b86320bf40524051806e0c6454b4037952a0c74028805b012600dc054834501160d5c2f1403796aa025c01b409380a22d7c18f82f880a30c7404981f901520d1402885e2812702a45a9805b0126288a01bca2513be38745aa402180420c7454a402196c60084005c00b16c100865b18021152a0f6c4ee8fbb006e150c0508ac9052e02a4001866c814302ec05480518b2a0afc1a291571e8a0c7c0b78316806f00dc054402196c60f6c005802116c2014405d402180420c64549402186322a6429d81fe801743ec2c6805b1da206d47f88667091e002c4fd8ac31572294c46c8ac71e8e404433884bd0c6e43fc675400b80b6003c2c686671fe2123c0058a9b11a6008453f400b8cce06d418f800b003a243a005c8ef14b225d40058af8812f000c0fb407f9dae27d203ec007082901ee0e780f480f32f3c00740778142032c66c4039874e145c2878113027e00e41a7406990f601a44278007108901a6034800d00f601dc02d800f1c3a1d8c19587451e8601b47a0407790f61f6442a80770d72188403d807900fa01fc12d831d0ec501fe439806900f60d4c0548595001a005c036831f0e8a095c427407b8ffe0c643ec4077817a01a603f80b10de6016c3ba806900ee01fc05886f300b61dd403c8069022201ec0c2407f8e260f6c034807b00f206dc088817f00ef182c75b868880d31d14034831f0fc101a605880b500d101c608c8b0e80d30c7c3f3832b00ee163403f8a19016e01a467583f912ae0dd403880af03a901c603b80bf05b601ec03e86a51bb2043c06e80e105d60ba42f94069816e01fc50c832b0b1a01ec03e80b900d23afc6ed807100b60f0403d807d0d4a01dc3508197012e372405f82811bae0d543ff407186023762034c07b00fa02dc195807f01721a940388de10b6a378c50c858d00ee133c062837d012e02fc034827f0ace375a062c36100f601f42c580c505ce3762062c07d00f6378c2f88dd10b1e219400885211bb902e62c68374816f1634195837500fe064c259807900fa33ac4ab834b0602339203fc32b0b1a01ec03f807d016e0dd46ef40b78656064c2c6807f00f201f41ba8ce6816b0c7c3e680070fcd02c605883190fcd02c676983190fc102b60018e7a8157016c00780ab045603fa055c0a9000638741ed40a586460ad45d082a6814702140e88e07013e012409040a181a231e204fc1b90641027625882ee80170d74005408f911603344aa8119128d022613281e50479021e5918007161101b60368395000e24cc24d8b4a80db2c9c24d890e80d3054c05f85b904fe15e202cc0591112228c0dd88ac80b30cd4107893680ab0524196404b8006167a01fc0270262038c1d3803f069e145410f4047846e120201fc0c504a100de2ca8194805f00bc13c4035a2b6))) (q (ReplayFast.packedGroup 6 0x3ecc01940078002001c005801d161d002e006801e800b0f6c000800300b6004c08c8005011e0c7c52640058002000c08c8033000e016c01781c10222004c0a28005006200f44b94005863e00045414003800202cc00380310009000600a831f0006002c00880010056006423c83d1026613b402d809d00f9002e00b8019002a00d4035847b0036008402d800b024d008601a801908f200fc00090990049006e00c8035007e00e401b802108f601ac00b805b212e006a00bc31f0029000e00c8035000611e200ac02d1561004601584f2800700441c8802300060f0c1e28edb206e010a001c39108ea000c07280150002005a001c0010722000c80480eb008a005400d4023804601040184023807600d4014400580460012010c02300410056011801480070f8400140458046058a021c0232255010688a8002807f3fc4001403b9e32000a01cc5a7000500de2c88002806b12a4001403380462af2018c02303a100ae25380028017030c015800b058e07b2016d0fb0005008e0018309005a016c1928023202a000a017c071001d00b68488002804f126424a8b0e802f01f43508016804b134c03c400b82d6002a011c12b02c9004e0da8002801b1634001400580b604ac77f83511755000e0018b91000600145738319155d0016002831d001900160018023000a26bc0038b7303760d4c02d800f16c202c4085811b0222004a011c003001a008c1a2859510ee444401283aa8047000c02d800f14da00144d7800716e602845a4401380be3dd2006c003155d0016001831f155d000e0098005000600340224017896e002a002c0010025000e002800304e5003602d81e901260032002c05b000a004c054806703d2024a002c319000a2ac2009c017017607a41148012802f004c00180828027005c15140038006004c00cc45d0015004e0fb800300260064022806d00b6008c23f810b063e0f8a011c3810159006606a81f6800707dc00b801900262bd402586b908aa000c7e54019802e2c8a009c013065600640fb804b0d721a3c1ed40198002005c1ed82cb045d004e00983190031006e762800a8027004c00cc501014d004e00981f700961b0c32586c10d22000c16d850101560c7c02889451162271c3b089e106b20d6c25182c91ebe09b40d68337007d004e18f80070092000c280805b00c900467ba800a80030004358800a8003002c00880130032006c000807f1f02129418c8085013e0ee200dc45d07363dc43be8123023e04e418740198002004c03f8aae802700040089077172207dc5c04011802200040118b9080230e6c00890510226004c2e5801880270e6c008811320a23dc43be804f01f203bc02d80391f0202d43a1857f20aa1404000807f170e05d4252805f028a119c1f78e1b010200d4225807b00ba099c00d831900260564111819f004e0bcc01783b5076600b412f8077070e183c045402f805e36bc66081611add00be0a6813b00aa2562016c02d076a00bc0a68c55184205845ef402f82e2302465e8d8d00820242013c08d1b0235cc0168d7a80373e042528001010a027c04c4011800201fc7c084a50022006c1918329010a3bcc04c832b013d006e000807f00220cc45c38f8100be016c1cd8f710216123c00d802f0276009c0ec82cf0c5618dc33e82e5005a1232017c06f14e2299c28389f2804f00047c084a500fe2abc18f83190145006e0188a1e8023117402d839b1ee2063c25d8011003600041ec8075033201fc168831d155d006e22e839b1ee20ffc25d805b031d00661cd8f71009a11747c0877d068602d407c83d907fe12ea000c1b30016016c01780af0032063c000806104250066000805b005e04c41cd915b004e06a402586c10d220ca484f842f00320c74044401980da0c7412c8a9a80030004057805b005e04c41cd915b0032018c02685cb07e2011c1ec80a51e1602d200cc39b22b6009c001806d035200bc0e880af0216012c36085fb071e016c23383ef06521024852805f079200640a7812700b200cc0ae8e0b19b2010c7084019865210f41cd805b005e04c484f8001015e0b0c07b889d09a6165417b821d00690006057805b005e04c41cd915b00020064194909f089610f4092889c8033016c017839b0002006402380af01fa006c01385cb20ce0fc41ec83b1016a025c02b4001805e016c057801b00020e6c8ad81a9029e049c0298073012a3cac1d840018736456c2248f13006e3dc40008ea704a500de02d802f003632cc01b833100b60a542e5906700a6088411e402f805e0e6c224915b01363c4c198819900033dc423f80011d4e16042c4818107b243bc821402f822618f41cd915b035200bc18f8a9a805f18f4013806d00961b0434880030736456c02d800b1f023dc422e8123007600bc02f811f087606fc195819903220ca47628069085e12f40a889c680c71624031813c816b0e6c1e48ca881330e6c6ff846707de0ca466783d5079201046188e01008708b4021408980c20ca4225839b010205d47b8859522b63c2408482ff043a0d2404482d505ed01861cd90511ee216548ad805b009a02640f882031e12088425783490211009e1c78027155d00ee2ca839b02f6456c7c08f7102460294084821d06920bdc2c382c1027a078c1f383c900c1009e18e838f16c20e3c02d839b22b600ec7c08f71004e) (q (ReplayFast.packedGroup 1 0xc7c544400587b60014003849500062d2a003c005000600045838087004d0016001800500022c8a002c009059d000e01f848f000600141ed80070002) (ReplayFast.packedGroup 0 0x624cc02d8001000a003c08c8003045e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23665 : (runProg 6 (evenMask 217) (s23665,get4 s23665 0) p23665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h79 h84 h94 h100 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s23665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),(R (R Z5348 u53 53) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1963,(R Z6746 u116 116),Z1963,Z1963⟩,⟨Z3443,(R Z7446 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4726 u63 63),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5545 u29 29),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6844 u28 28),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3719⟩,⟨⟨(R u65 Z427 65),(R (R Z4870 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1429 84),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2560,(R Z7043 u28 28),Z2560,Z2560⟩,(R (R Z4018 u45 45) u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5019,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,(R (R (R Z5859 u53 53) u63 63) u117 117),Z1712,Z1712⟩,⟨(R u121 Z2956 121),(R Z7200 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4280 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4574 u53 53) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R Z5391 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2013 71),Z6766,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3528,(R (R Z7529 u28 28) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z295,(R (R Z4770 u29 29) u76 76),Z295,Z295⟩,⟨(R Z1207 u20 20),(R (R (R Z5573 u29 29) u53 53) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2258,Z6884,Z2258,Z2258⟩,Z3789⟩,⟨⟨Z476,(R Z4889 u76 76),Z476,Z476⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5784 u53 53) u117 117),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2632,Z7069,Z2632,Z2632⟩,(R (R Z4048 u63 63) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z5041 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1752 100),(R u61 (R Z6063 u28 28) 61),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z7252 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4618 u63 63) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5411 u63 63),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2059,Z6793,Z2059,Z2059⟩,⟨Z3611,(R Z7645 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z329 71),(R Z4794 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5616 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2408,Z6910,Z2408,Z2408⟩,Z3863⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4931,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1588,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1588,Z1588⟩,⟨(R (R Z2691 u20 20) u36 36),Z7104,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4102⟩,⟨⟨Z777,(R (R (R Z5231 u29 29) u53 53) u117 117),Z777,Z777⟩,⟨(R u100 Z1797 100),(R u61 (R Z6311 u28 28) 61),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z3317,Z7287,Z3317,Z3317⟩,(R Z4370 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4692 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z6816 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3666,(R (R Z7764 u28 28) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z363 71),(R Z4835 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5644,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6964,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z621 u45 45),(R Z4976 u29 29),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1637,(R (R (R Z5833 u45 45) u53 53) u117 117),Z1637,Z1637⟩,⟨(R Z2877 u117 117),Z7147,(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4237 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z5294 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨Z3373,Z7338,Z3373,Z3373⟩,(R Z4415 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,Z5370,Z910,Z910⟩,⟨(R (R Z1975 u110 110) u118 118),Z6751,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3452,Z7461,Z3452,Z3452⟩⟩,⟨⟨Z247,(R Z4734 u76 76),Z247,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5550 u29 29) u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6850,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3756⟩,⟨⟨Z436,(R (R Z4874 u76 76) u107 107),Z436,Z436⟩,⟨(R u84 Z1438 84),(R (R (R Z5764 u45 45) u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2584 u49 49) u58 58),Z7048,(R (R Z2584 u49 49) u58 58),(R (R Z2584 u49 49) u58 58)⟩,(R Z4026 u76 76)⟩,⟨⟨Z679,(R (R (R Z5025 u53 53) u107 107) u117 117),Z679,Z679⟩,⟨(R Z1734 u36 36),(R (R (R Z5865 u53 53) u63 63) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2963 121),(R Z7213 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4586 u63 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z5397,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2021 71),Z6773,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4775 u76 76) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),(R Z5578 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2282 100),Z6888,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3800⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4894 u53 53) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5793 u45 45) u107 107),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2656,Z7075,Z2656,Z2656⟩,Z4062⟩,⟨⟨(R u7 Z722 7),Z5048,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R u61 Z6107 61),Z1756,Z1756⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7256 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4646 u45 45) u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),Z5415,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u100 Z2068 100),Z6800,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3618,(R Z7690 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4798 u63 63) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,(R Z5626 u45 45),Z1282,Z1282⟩,⟨Z2430,Z6925,Z2430,Z2430⟩,Z3875⟩,⟨⟨Z548,Z4946,Z548,Z548⟩,⟨Z1597,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1597,Z1597⟩,⟨Z2856,Z7113,Z2856,Z2856⟩,Z4112⟩,⟨⟨Z800,(R Z5246 u63 63),Z800,Z800⟩,⟨(R u100 Z1849 100),(R u61 (R Z6411 u28 28) 61),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z3322,Z7295,Z3322,Z3322⟩,(R (R Z4386 u29 29) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4702,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5499 u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6822,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3675,Z7779,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4855 u53 53) u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R (R (R Z5649 u53 53) u63 63) u117 117),Z1372,Z1372⟩,⟨Z2498,Z6978,Z2498,Z2498⟩,(R Z3988 u76 76)⟩,⟨⟨Z635,Z4988,Z635,Z635⟩,⟨(R u94 Z1646 94),(R Z5842 u63 63),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2897,Z7175,Z2897,Z2897⟩,Z4248⟩,⟨⟨Z864,(R (R Z5308 u53 53) u117 117),Z864,Z864⟩,⟨(R Z1920 u117 117),Z6726,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3384,(R Z7413 u28 28),Z3384,Z3384⟩,(R (R Z4420 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,(R (R Z5378 u53 53) u117 117),Z935,Z935⟩,⟨(R u7 Z1987 7),Z6755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3498,(R Z7472 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z269,(R Z4744 u76 76),Z269,Z269⟩,⟨Z1184,(R (R Z5557 u29 29) u107 107),Z1184,Z1184⟩,⟨Z2243,Z6863,Z2243,Z2243⟩,Z3762⟩,⟨⟨Z452,(R (R Z4880 u45 45) u76 76),Z452,Z452⟩,⟨(R u94 Z1476 94),Z5771,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7053,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R (R (R Z4034 u53 53) u76 76) u117 117)⟩,⟨⟨(R u94 Z684 94),(R Z5030 u45 45),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u100 Z1740 100),(R (R (R Z5871 u53 53) u63 63) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z3048 121),Z7222,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4300 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4598 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1007 84),Z5403,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2038,(R Z6783 u28 28),Z2038,Z2038⟩,⟨Z3568,(R Z7621 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4780 u53 53) u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),Z1224,Z1224⟩,⟨Z2334,Z6893,Z2334,Z2334⟩,Z3829⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4899 u53 53) u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1558,(R Z5799 u107 107),Z1558,Z1558⟩,⟨(R Z2663 u116 116),(R Z7080 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4072⟩,⟨⟨Z764,(R (R (R Z5053 u53 53) u63 63) u117 117),Z764,Z764⟩,⟨Z1765,(R u61 Z6143 61),Z1765,Z1765⟩,⟨Z3255,(R Z7270 u116 116),Z3255,Z3255⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5429 u29 29),Z1076,Z1076⟩,⟨Z2072,Z6807,Z2072,Z2072⟩,⟨Z3641,(R Z7737 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4820 u29 29) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5635,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2450 u79 79) u107 107),Z6937,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3911⟩,⟨⟨Z555,Z4950,Z555,Z555⟩,⟨(R Z1605 u79 79),(R Z5823 u45 45),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2860,(R Z7130 u28 28),Z2860,Z2860⟩,Z4196⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z5273 u53 53) u117 117),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u100 Z1857 100),(R u61 (R Z6555 u28 28) 61),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z3335,Z7320,Z3335,Z3335⟩,(R Z4396 u29 29)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4710 u53 53) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1141 7),Z5506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6832,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3707,Z7824,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z389 1),(R Z4861 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5743 u53 53) u117 117),Z1390,Z1390⟩,⟨(R Z2505 u128 128),(R Z6997 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,(R Z3998 u76 76)⟩,⟨⟨(R Z649 u79 79),(R Z5011 u63 63),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5847 u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7185,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4260 u29 29)⟩,⟨⟨(R Z888 u20 20),(R (R Z5323 u53 53) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1925,Z6733,Z1925,Z1925⟩,⟨Z3390,Z7419,Z3390,Z3390⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4562,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5383 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3505,(R Z7488 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z289,(R Z4748 u76 76),Z289,Z289⟩,⟨Z1202,(R (R Z5564 u29 29) u45 45),Z1202,Z1202⟩,⟨Z2249,Z6868,Z2249,Z2249⟩,Z3778⟩,⟨⟨Z456,(R (R (R Z4885 u53 53) u76 76) u117 117),Z456,Z456⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5779 u53 53) u117 117),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2613,Z7061,Z2613,Z2613⟩,(R Z4040 u76 76)⟩,⟨⟨(R u94 Z695 94),Z5036,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1746,(R u61 Z5995 61),Z1746,Z1746⟩,⟨(R Z3069 u107 107),Z7244,(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4606 u53 53) u107 107) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R Z5407 u63 63),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2055 u36 36),Z6788,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3574,(R Z7628 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z322 71),(R Z4789 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,(R Z5609 u45 45),Z1228,Z1228⟩,⟨(R (R Z2345 u110 110) u125 125),Z6897,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3859⟩,⟨⟨Z500,Z4926,Z500,Z500⟩,⟨Z1580,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1580,Z1580⟩,⟨Z2671,Z7089,Z2671,Z2671⟩,(R Z4086 u107 107)⟩,⟨⟨Z771,(R (R Z5204 u53 53) u117 117),Z771,Z771⟩,⟨(R Z1788 u36 36),(R u61 Z6183 61),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7276 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,Z4360⟩⟩,⟨⟨⟨Z88,Z4686,Z88,Z88⟩,⟨Z1088,(R Z5465 u45 45),Z1088,Z1088⟩,⟨Z2076,Z6812,Z2076,Z2076⟩,⟨Z3647,(R Z7753 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4830 u45 45) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1338 u122 122),(R (R Z5639 u53 53) u117 117),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2463,(R Z6944 u116 116),Z2463,Z2463⟩,(R Z3939 u107 107)⟩,⟨⟨(R Z569 u28 28),Z4964,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5828 u45 45) u53 53) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2873 u117 117),(R Z7134 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5283 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6715,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z3352,(R Z7333 u28 28),Z3352,Z3352⟩,(R (R (R Z4407 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4718 u53 53) u63 63) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5518 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6837 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3713,(R Z7842 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z418 65),(R Z4865 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1422 84),(R (R Z5753 u45 45) u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2542 121),Z7038,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4010 u76 76)⟩,⟨⟨Z654,Z5015,Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z5853 u53 53) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7193,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4272⟩,⟨⟨Z897,(R Z5337 u29 29),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),Z6741,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3433,Z7440,Z3433,Z3433⟩,Z4450⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z5349,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6748,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3446,(R Z7449 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4728 u63 63),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5547 u29 29) u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z6845 u28 28),Z2194,Z2194⟩,Z3724⟩,⟨⟨(R u65 Z428 65),(R (R Z4871 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1431 84),(R Z5758 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2576,Z7045,Z2576,Z2576⟩,(R (R Z4020 u45 45) u76 76)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5020 u63 63),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1717,(R Z5861 u63 63),Z1717,Z1717⟩,⟨(R u121 Z2957 121),Z7201,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4282 u45 45)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4576 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5393 u45 45) u53 53) u117 117),Z969,Z969⟩,⟨(R u71 Z2016 71),Z6767,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3531,(R Z7593 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z296,(R Z4771 u76 76),Z296,Z296⟩,⟨(R u84 Z1209 84),(R Z5574 u29 29),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2261,Z6885,Z2261,Z2261⟩,Z3793⟩,⟨⟨Z484,(R (R (R Z4890 u53 53) u76 76) u117 117),Z484,Z484⟩,⟨(R u126 (R u94 Z1541 94) 126),(R (R (R Z5785 u53 53) u63 63) u117 117),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2634 u49 49) u59 59),Z7070,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,Z4056⟩,⟨⟨(R u7 Z716 7),(R (R Z5043 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),(R u61 Z6087 61),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4320⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4624 u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5412 u53 53) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u100 Z2061 100),Z6794,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3613,(R Z7648 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5617 u45 45) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2423 u45 45),(R Z6915 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3864⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4932,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1590,(R Z5808 u107 107),Z1590,Z1590⟩,⟨Z2825,(R Z7105 u116 116),Z2825,Z2825⟩,Z4104⟩,⟨⟨Z778,(R Z5238 u107 107),Z778,Z778⟩,⟨(R Z1817 u107 107),(R u61 Z6323 61),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3318,(R Z7288 u116 116),Z3318,Z3318⟩,(R Z4372 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4694 u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1119 94),(R (R Z5490 u53 53) u117 117),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2126 121),Z6817,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3668,(R (R Z7766 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z364 71),(R Z4836 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5646 u63 63),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2485,Z6968,Z2485,Z2485⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4985,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1638,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),Z1638,Z1638⟩,⟨Z2878,(R Z7156 u116 116),Z2878,Z2878⟩,(R (R Z4239 u53 53) u117 117)⟩,⟨⟨(R u65 Z847 65),Z5296,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6720,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3376,Z7342,Z3376,Z3376⟩,(R Z4416 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4532,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R Z5373 u107 107),Z915,Z915⟩,⟨(R (R Z1976 u110 110) u118 118),Z6752,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3454,(R Z7466 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z261,(R Z4736 u76 76),Z261,Z261⟩,⟨(R u71 Z1174 71),(R (R Z5553 u29 29) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6853,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3758⟩,⟨⟨Z440,(R (R (R Z4875 u63 63) u76 76) u107 107),Z440,Z440⟩,⟨(R Z1443 u76 76),Z5768,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z7049,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R Z4028 u76 76)⟩,⟨⟨Z680,(R Z5026 u107 107),Z680,Z680⟩,⟨(R Z1736 u36 36),(R Z5867 u63 63),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7217 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4293⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4590 u45 45) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1001 84),Z5398,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2022 71),Z6776,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3563,Z7612,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4776 u45 45) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1219 84),(R (R Z5580 u29 29) u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u100 Z2285 100),Z6889,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3823⟩,⟨⟨(R Z489 u76 76),(R Z4895 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5796 u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R Z2660 u116 116),Z7076,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4064⟩,⟨⟨(R u7 Z723 7),(R Z5050 u63 63),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R u61 Z6111 61),Z1757,Z1757⟩,⟨(R (R Z3120 u122 122) u128 128),Z7262,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4338 u45 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1073 u117 117),(R Z5416 u63 63),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u100 Z2069 100),Z6803,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3619,(R Z7693 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z336 7),(R Z4803 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1288,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1288,Z1288⟩,⟨Z2435,Z6928,Z2435,Z2435⟩,Z3881⟩,⟨⟨Z550,Z4947,Z550,Z550⟩,⟨(R Z1600 u79 79),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2857,(R Z7118 u28 28),Z2857,Z2857⟩,Z4114⟩,⟨⟨Z804,(R (R Z5264 u53 53) u117 117),Z804,Z804⟩,⟨(R u100 Z1851 100),(R u61 Z6435 61),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z3326,Z7298,Z3326,Z3326⟩,(R (R Z4388 u29 29) u107 107)⟩⟩,⟨⟨⟨Z141,Z4704,Z141,Z141⟩,⟨(R u7 Z1135 7),(R (R Z5503 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6823,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3689,Z7791,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4858 u63 63) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1373,(R (R Z5713 u53 53) u117 117),Z1373,Z1373⟩,⟨(R (R Z2501 u110 110) u128 128),Z6983,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,(R Z3990 u76 76)⟩,⟨⟨Z644,Z4989,Z644,Z644⟩,⟨Z1649,(R (R Z5843 u53 53) u117 117),Z1649,Z1649⟩,⟨(R (R Z2899 u54 54) u64 64),Z7176,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4254⟩,⟨⟨Z882,(R (R (R Z5309 u53 53) u63 63) u117 117),Z882,Z882⟩,⟨(R Z1921 u117 117),Z6728,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3385,Z7416,Z3385,Z3385⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4554 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5379,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3500,Z7475,Z3500,Z3500⟩⟩,⟨⟨Z270,(R Z4745 u76 76),Z270,Z270⟩,⟨Z1191,(R (R Z5560 u29 29) u45 45),Z1191,Z1191⟩,⟨Z2245,Z6865,Z2245,Z2245⟩,Z3763⟩,⟨⟨Z453,(R (R (R Z4882 u45 45) u63 63) u76 76),Z453,Z453⟩,⟨Z1485,Z5772,Z1485,Z1485⟩,⟨(R (R Z2610 u116 116) u122 122),Z7055,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R (R Z4035 u53 53) u76 76) u117 117)⟩,⟨⟨(R u94 Z686 94),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u100 Z1741 100),(R u61 Z5963 61),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z3055 121),Z7223,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4301⟩⟩,⟨⟨⟨Z35,(R Z4600 u107 107),Z35,Z35⟩,⟨(R u84 Z1008 84),(R (R Z5404 u53 53) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2044,Z6784,Z2044,Z2044⟩,⟨Z3569,Z7622,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z318 71),(R Z4781 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1225 84),(R (R Z5585 u29 29) u63 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,Z6894,Z2336,Z2336⟩,Z3830⟩,⟨⟨Z493,(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),Z493,Z493⟩,⟨Z1559,(R Z5800 u107 107),Z1559,Z1559⟩,⟨(R Z2664 u116 116),Z7083,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4080⟩,⟨⟨Z765,(R Z5056 u63 63),Z765,Z765⟩,⟨Z1779,(R u61 Z6151 61),Z1779,Z1779⟩,⟨Z3256,Z7273,Z3256,Z3256⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4678 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5435 u45 45),Z1077,Z1077⟩,⟨(R u100 Z2073 100),(R Z6808 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3642,(R (R Z7746 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5636,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2452 u79 79) u107 107),Z6939,(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,Z3915⟩,⟨⟨Z557,(R Z4951 u63 63),Z557,Z557⟩,⟨Z1606,(R (R (R Z5824 u45 45) u53 53) u117 117),Z1606,Z1606⟩,⟨Z2868,(R Z7131 u28 28),Z2868,Z2868⟩,(R Z4200 u29 29)⟩,⟨⟨(R Z808 u79 79),Z5275,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u100 Z1859 100),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z3337,Z7325,Z3337,Z3337⟩,(R Z4398 u29 29)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4711 u53 53) u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u7 Z1143 7),(R Z5515 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z6833,Z2166,Z2166⟩,⟨Z3708,(R Z7828 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z392 1),(R Z4862 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R (R Z5748 u53 53) u117 117),Z1391,Z1391⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,(R Z3999 u76 76)⟩,⟨⟨(R Z651 u79 79),(R Z5012 u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1672 1),(R (R Z5848 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2914,Z7189,Z2914,Z2914⟩,Z4262⟩,⟨⟨(R u84 Z891 84),Z5325,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6735,Z1928,Z1928⟩,⟨Z3422,Z7420,Z3422,Z3422⟩,(R Z4436 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5386 u53 53) u107 107) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2007 71),(R Z6762 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3506,Z7508,Z3506,Z3506⟩⟩,⟨⟨Z291,(R Z4749 u76 76),Z291,Z291⟩,⟨(R Z1203 u20 20),(R (R (R Z5568 u29 29) u53 53) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2252,Z6869,Z2252,Z2252⟩,Z3780⟩,⟨⟨Z459,(R Z4886 u76 76),Z459,Z459⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5780,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2619,Z7062,Z2619,Z2619⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z700 u110 110),Z5037,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u100 Z1749 100),(R u61 Z6003 61),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩,(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4610 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5408 u53 53) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2056 u36 36),Z6789,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3575,(R Z7630 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4790 u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,Z5612,Z1232,Z1232⟩,⟨(R (R Z2346 u110 110) u125 125),Z6902,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3860⟩,⟨⟨Z503,Z4927,Z503,Z503⟩,⟨Z1583,(R Z5804 u107 107),Z1583,Z1583⟩,⟨Z2677,Z7090,Z2677,Z2677⟩,(R Z4088 u107 107)⟩,⟨⟨Z774,(R (R Z5218 u53 53) u117 117),Z774,Z774⟩,⟨(R Z1790 u36 36),(R u61 (R Z6195 u28 28) 61),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7277,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4689 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5466,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2080,Z6813,Z2080,Z2080⟩,⟨Z3649,(R (R Z7757 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z344 7),(R Z4832 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5640,Z1341,Z1341⟩,⟨(R (R Z2475 u46 46) u64 64),Z6950,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3967⟩,⟨⟨(R Z571 u28 28),(R Z4972 u29 29),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5829 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2874 u117 117),(R (R Z7135 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4230⟩,⟨⟨(R u1 Z823 1),(R Z5285 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6716,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z3353,Z7334,Z3353,Z3353⟩,(R (R (R Z4408 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4719 u53 53) u63 63) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5520 u29 29) u63 63),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6839 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3715,(R Z7846 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z421 65),(R Z4866 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1424,(R Z5754 u107 107),Z1424,Z1424⟩,⟨(R u121 Z2547 121),Z7039,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4012 u76 76)⟩,⟨⟨Z657,Z5016,Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5856 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7195,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,Z4274⟩,⟨⟨Z899,(R Z5344 u45 45),Z899,Z899⟩,⟨(R (R Z1949 u46 46) u54 54),Z6742,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3437,(R Z7442 u116 116),Z3437,Z3437⟩,Z4452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4466 u63 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5351 u63 63),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1972 u110 110),Z6749,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3447,(R Z7450 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4730 u63 63),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5548 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2198,(R (R Z6846 u28 28) u116 116),Z2198,Z2198⟩,Z3750⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1433,(R Z5759 u107 107),Z1433,Z1433⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z7046,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩,(R Z4022 u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5022 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R (R Z5863 u53 53) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2961 121),Z7202,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4284 u45 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4578,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R Z5394 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2018 71),Z6768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z297,(R Z4773 u76 76),Z297,Z297⟩,⟨Z1212,(R (R Z5576 u29 29) u63 63),Z1212,Z1212⟩,⟨(R u100 Z2279 100),Z6886,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3795⟩,⟨⟨Z485,(R Z4891 u76 76),Z485,Z485⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5786,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z7072 u28 28),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,Z4058⟩,⟨⟨(R u7 Z719 7),(R Z5046 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),(R (R u61 Z6095 61) u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z3107,(R Z7254 u28 28),Z3107,Z3107⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4635 u45 45) u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u29 29),(R (R Z5413 u53 53) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u100 Z2062 100),Z6795,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3615,(R (R Z7650 u28 28) u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4796 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5624 u63 63) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6920,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3866⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4933 u53 53) u117 117),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1592,(R (R Z5810 u63 63) u107 107),Z1592,Z1592⟩,⟨Z2832,Z7107,Z2832,Z2832⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z779,Z5240,Z779,Z779⟩,⟨(R u100 Z1845 100),(R (R u61 Z6343 61) u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z3319,(R Z7290 u116 116),Z3319,Z3319⟩,(R Z4382 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4695 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5495 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2128 121),Z6818,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3670,(R Z7767 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4837 u63 63) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5647 u53 53) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2487,(R Z6972 u28 28),Z2487,Z2487⟩,(R Z3984 u76 76)⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4986,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1640,(R (R Z5839 u53 53) u117 117),Z1640,Z1640⟩,⟨Z2885,(R Z7170 u116 116),Z2885,Z2885⟩,(R (R Z4240 u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5299 u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z6724,Z1899,Z1899⟩,⟨Z3378,Z7367,Z3378,Z3378⟩,(R (R Z4418 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4544,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5376,Z917,Z917⟩,⟨(R u7 Z1984 7),Z6753,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3471,Z7470,Z3471,Z3471⟩⟩,⟨⟨Z267,(R Z4741 u76 76),Z267,Z267⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2213 u41 41) u59 59),Z6856,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3759⟩,⟨⟨Z444,(R (R Z4877 u45 45) u76 76),Z444,Z444⟩,⟨(R u94 Z1474 94),Z5769,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2596,Z7050,Z2596,Z2596⟩,(R Z4030 u76 76)⟩,⟨⟨(R u94 Z681 94),(R Z5027 u107 107),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1738 u36 36),(R (R Z5869 u53 53) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z3045 121),Z7219,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4594 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),(R (R Z5399 u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),Z6780,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3564,Z7613,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z312 7),(R Z4777 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1220 84),(R (R (R Z5581 u29 29) u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6890,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3824⟩,⟨⟨(R Z490 u76 76),(R (R Z4897 u63 63) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u94 Z1547 94),(R Z5797 u107 107),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R Z2661 u116 116),Z7078,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4066 u29 29)⟩,⟨⟨(R u7 Z725 7),(R (R Z5051 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R u61 Z6115 61),Z1758,Z1758⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7263 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4658 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u117 117),(R Z5421 u29 29),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2070,Z6805,Z2070,Z2070⟩,⟨Z3620,(R (R Z7695 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z337 7),(R Z4806 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5632,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2441,Z6934,Z2441,Z2441⟩,(R Z3895 u76 76)⟩,⟨⟨Z551,(R (R Z4948 u53 53) u117 117),Z551,Z551⟩,⟨(R Z1603 u79 79),(R Z5814 u107 107),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2858,Z7124,Z2858,Z2858⟩,(R Z4118 u63 63)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5268 u107 107),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u100 Z1853 100),(R u61 (R Z6455 u28 28) 61),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3327,Z7300,Z3327,Z3327⟩,(R (R Z4391 u29 29) u45 45)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4706 u63 63),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R (R Z5504 u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6826,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3691,(R Z7821 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4859 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R (R Z5724 u63 63) u107 107),Z1388,Z1388⟩,⟨(R (R Z2503 u110 110) u128 128),Z6988,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z3994 u29 29) u76 76)⟩,⟨⟨(R Z646 u79 79),(R Z4990 u63 63),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R Z1657 u128 128),Z5844,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7179,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4256⟩,⟨⟨Z884,(R Z5312 u63 63),Z884,Z884⟩,⟨(R Z1923 u117 117),Z6731,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3386,Z7417,Z3386,Z3386⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4556 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5380,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z6758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3501,Z7483,Z3501,Z3501⟩⟩,⟨⟨Z286,(R Z4746 u76 76),Z286,Z286⟩,⟨Z1196,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z1196,Z1196⟩,⟨Z2246,Z6866,Z2246,Z2246⟩,Z3764⟩,⟨⟨Z454,(R Z4883 u76 76),Z454,Z454⟩,⟨Z1487,(R (R Z5775 u53 53) u117 117),Z1487,Z1487⟩,⟨(R (R Z2611 u118 118) u122 122),Z7056,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R (R Z4036 u53 53) u76 76) u117 117)⟩,⟨⟨Z689,(R Z5033 u45 45),Z689,Z689⟩,⟨Z1743,(R u61 Z5971 61),Z1743,Z1743⟩,⟨(R u121 Z3057 121),Z7224,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4602 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),Z5405,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2052 u36 36),Z6786,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3570,Z7624,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z319 71),(R Z4782 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1226 84),(R (R Z5586 u29 29) u63 63),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6895,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3854⟩,⟨⟨Z497,Z4921,Z497,Z497⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5801 u63 63) u107 107),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2667,Z7084,Z2667,Z2667⟩,Z4082⟩,⟨⟨Z768,Z5197,Z768,Z768⟩,⟨Z1782,(R u61 Z6155 61),Z1782,Z1782⟩,⟨Z3257,Z7274,Z3257,Z3257⟩,(R (R Z4354 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4679 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,(R (R Z5439 u53 53) u117 117),Z1079,Z1079⟩,⟨(R u100 Z2074 100),Z6810,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3644,(R Z7751 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4823 u29 29) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,(R Z5637 u63 63),Z1322,Z1322⟩,⟨(R (R Z2453 u79 79) u107 107),Z6940,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,(R Z3919 u29 29)⟩,⟨⟨Z561,Z4956,Z561,Z561⟩,⟨Z1614,(R Z5825 u45 45),Z1614,Z1614⟩,⟨Z2869,(R Z7132 u28 28),Z2869,Z2869⟩,Z4204⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5278 u107 107),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u100 Z1862 100),(R (R u61 Z6695 61) u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z3339,Z7329,Z3339,Z3339⟩,(R Z4404 u29 29)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4714 u53 53) u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1145 7),(R Z5516 u29 29),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6834,Z2171,Z2171⟩,⟨Z3710,(R Z7830 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z398 1),(R Z4863 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1392,Z1392⟩,⟨(R u121 Z2535 121),(R Z7000 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4000 u76 76)⟩,⟨⟨Z652,(R Z5013 u45 45),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R (R Z5849 u53 53) u63 63) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7191,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,Z4263⟩,⟨⟨(R u84 Z892 84),(R Z5334 u29 29),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,(R Z6738 u28 28),Z1931,Z1931⟩,⟨Z3427,(R Z7421 u116 116),Z3427,Z3427⟩,(R Z4438 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R Z5387 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2010 71),Z6764,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3519,Z7513,Z3519,Z3519⟩⟩,⟨⟨Z293,(R (R Z4750 u63 63) u76 76),Z293,Z293⟩,⟨(R Z1204 u20 20),(R Z5569 u29 29),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2254,Z6871,Z2254,Z2254⟩,Z3782⟩,⟨⟨Z460,(R Z4887 u76 76),Z460,Z460⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5782 u63 63),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2620,Z7064,Z2620,Z2620⟩,(R Z4044 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5038 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1750 100),(R u61 Z6019 61),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7249 u28 28),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,(R Z4314 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4612 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5409,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u100 Z2057 100),Z6790,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3579,Z7631,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z326 71),(R Z4792 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),(R (R Z5613 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,Z6904,Z2401,Z2401⟩,Z3861⟩,⟨⟨Z514,(R Z4929 u45 45),Z514,Z514⟩,⟨Z1584,(R Z5805 u107 107),Z1584,Z1584⟩,⟨(R Z2688 u20 20),Z7100,(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R Z4092 u45 45)⟩,⟨⟨Z775,Z5220,Z775,Z775⟩,⟨Z1791,(R u61 Z6207 61),Z1791,Z1791⟩,⟨(R (R Z3261 u125 125) u128 128),Z7284,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4690 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5469 u53 53) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6814,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3651,(R (R Z7761 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z361 71),(R Z4833 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5642 u63 63),Z1358,Z1358⟩,⟨(R (R Z2477 u46 46) u64 64),Z6955,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z3971 u63 63)⟩,⟨⟨(R Z572 u28 28),(R Z4973 u29 29),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u94 Z1633 94),(R (R Z5831 u45 45) u63 63),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R Z2875 u117 117),Z7141,(R Z2875 u117 117),(R Z2875 u117 117)⟩,Z4232⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6717,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z3357,Z7336,Z3357,Z3357⟩,(R Z4410 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4722,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5538 u29 29) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),(R Z6841 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3716,(R Z7851 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4867 u63 63) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),(R Z5755 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2548 121),Z7040,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z663,(R (R Z5017 u53 53) u117 117),Z663,Z663⟩,⟨(R u65 Z1704 65),(R (R Z5857 u53 53) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7198,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,Z4276⟩,⟨⟨(R u84 Z901 84),Z5346,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1951,Z6744,Z1951,Z1951⟩,⟨Z3439,(R Z7444 u28 28),Z3439,Z3439⟩,(R (R Z4454 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4520 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R (R Z5369 u53 53) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6750,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3449,(R (R Z7451 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4732 u63 63),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5549 u29 29),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,Z3753⟩,⟨⟨(R u65 Z431 65),(R (R Z4873 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1435 84),(R (R Z5760 u63 63) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z7047,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩,(R Z4024 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5024 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1733 u36 36),(R (R Z5864 u53 53) u117 117),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u121 Z2962 121),Z7208,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4582,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),(R (R Z5396 u45 45) u63 63),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2019 71),Z6772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3547,(R (R Z7595 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z298,(R Z4774 u76 76),Z298,Z298⟩,⟨(R u84 Z1213 84),(R (R (R Z5577 u29 29) u53 53) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2280,Z6887,Z2280,Z2280⟩,Z3799⟩,⟨⟨(R Z487 u76 76),(R (R Z4893 u63 63) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2651,Z7073,Z2651,Z2651⟩,Z4060⟩,⟨⟨(R u7 Z720 7),(R (R Z5047 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R u61 Z6103 61),Z1755,Z1755⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4636 u45 45) u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R (R (R Z5414 u53 53) u63 63) u117 117),Z1070,Z1070⟩,⟨(R u100 Z2067 100),Z6799,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3616,(R Z7651 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z334,(R Z4797 u76 76),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5625 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2429,Z6923,Z2429,Z2429⟩,Z3868⟩,⟨⟨Z547,Z4937,Z547,Z547⟩,⟨Z1594,(R (R (R Z5811 u53 53) u107 107) u117 117),Z1594,Z1594⟩,⟨(R Z2850 u63 63),(R Z7108 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4110⟩,⟨⟨Z799,(R (R Z5243 u53 53) u117 117),Z799,Z799⟩,⟨(R u100 Z1846 100),(R u61 Z6347 61),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z3320,(R Z7292 u116 116),Z3320,Z3320⟩,(R Z4384 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4696 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5497,Z1129,Z1129⟩,⟨Z2136,Z6820,Z2136,Z2136⟩,⟨Z3674,(R (R Z7768 u28 28) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4850 u76 76) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R (R Z5648 u53 53) u117 117),Z1368,Z1368⟩,⟨Z2489,Z6976,Z2489,Z2489⟩,(R Z3986 u76 76)⟩,⟨⟨Z632,(R (R Z4987 u53 53) u117 117),Z632,Z632⟩,⟨(R u94 Z1644 94),Z5840,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2888,Z7173,Z2888,Z2888⟩,Z4246⟩,⟨⟨(R u65 Z856 65),Z5304,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6725,Z1902,Z1902⟩,⟨Z3382,Z7398,Z3382,Z3382⟩,(R (R Z4419 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5377,Z932,Z932⟩,⟨(R u7 Z1986 7),(R Z6754 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3489,Z7471,Z3489,Z3489⟩⟩,⟨⟨Z268,(R (R Z4742 u76 76) u107 107),Z268,Z268⟩,⟨Z1182,(R (R Z5556 u29 29) u107 107),Z1182,Z1182⟩,⟨Z2242,(R Z6861 u116 116),Z2242,Z2242⟩,Z3760⟩,⟨⟨Z450,(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117),Z450,Z450⟩,⟨(R u94 Z1475 94),(R (R Z5770 u53 53) u117 117),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7051 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4032 u76 76)⟩,⟨⟨Z683,(R (R Z5028 u63 63) u107 107),Z683,Z683⟩,⟨(R u100 Z1739 100),(R (R (R Z5870 u53 53) u63 63) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z3046 121),Z7220,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4298 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4596 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5400,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,Z6782,Z2030,Z2030⟩,⟨Z3566,Z7615,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z316 7),(R Z4779 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1221 84),(R (R (R Z5582 u29 29) u53 53) u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2332,Z6892,Z2332,Z2332⟩,Z3828⟩,⟨⟨Z491,(R (R (R Z4898 u53 53) u76 76) u117 117),Z491,Z491⟩,⟨Z1553,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1553,Z1553⟩,⟨(R Z2662 u116 116),Z7079,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4068 u29 29)⟩,⟨⟨Z758,(R (R Z5052 u53 53) u117 117),Z758,Z758⟩,⟨Z1763,(R u61 (R Z6131 u28 28) 61),Z1763,Z1763⟩,⟨Z3254,Z7265,Z3254,Z3254⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4659 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5427 u29 29) u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2071,Z6806,Z2071,Z2071⟩,⟨Z3633,(R Z7696 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4809 u53 53) u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5634 u53 53) u117 117),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6936 u28 28),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,Z3899⟩,⟨⟨Z553,Z4949,Z553,Z553⟩,⟨(R Z1604 u79 79),(R (R Z5822 u45 45) u63 63),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2859,(R Z7129 u28 28),Z2859,Z2859⟩,(R Z4120 u63 63)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5270,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u100 Z1855 100),(R u61 (R Z6495 u28 28) 61),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z3333,Z7303,Z3333,Z3333⟩,(R (R Z4392 u29 29) u45 45)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4708 u63 63),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1139 7),(R (R (R Z5505 u53 53) u63 63) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6828,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3696,Z7822,Z3696,Z3696⟩⟩,⟨⟨Z387,(R (R Z4860 u45 45) u76 76),Z387,Z387⟩,⟨Z1389,(R (R Z5739 u53 53) u117 117),Z1389,Z1389⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6994 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R (R Z3996 u29 29) u76 76)⟩,⟨⟨(R Z647 u79 79),(R (R Z5008 u53 53) u117 117),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1659,(R Z5846 u63 63),Z1659,Z1659⟩,⟨(R (R Z2902 u54 54) u64 64),Z7181,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4258 u29 29)⟩,⟨⟨(R Z885 u20 20),Z5317,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z6732,Z1924,Z1924⟩,⟨Z3388,Z7418,Z3388,Z3388⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4558 u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R Z5381 u63 63),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3503,(R Z7484 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z288,(R (R (R Z4747 u53 53) u76 76) u117 117),Z288,Z288⟩,⟨Z1197,(R (R Z5563 u29 29) u45 45),Z1197,Z1197⟩,⟨Z2248,(R Z6867 u116 116),Z2248,Z2248⟩,Z3776⟩,⟨⟨Z455,(R Z4884 u76 76),Z455,Z455⟩,⟨(R Z1499 u125 125),(R Z5778 u63 63),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7059,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u94 Z692 94),(R (R Z5035 u45 45) u63 63),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1744,(R u61 Z5979 61),Z1744,Z1744⟩,⟨(R u121 Z3059 121),(R Z7225 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4604 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1013 84),Z5406,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2053 u36 36),Z6787,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z321 71),(R Z4784 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1227 84),(R (R Z5604 u53 53) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6896,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3858⟩,⟨⟨Z499,Z4924,Z499,Z499⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5802 u107 107),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2668,(R Z7085 u28 28),Z2668,Z2668⟩,Z4084⟩,⟨⟨Z770,Z5198,Z770,Z770⟩,⟨(R Z1787 u36 36),(R u61 Z6175 61),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7275,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,(R Z5464 u107 107),Z1082,Z1082⟩,⟨(R u100 Z2075 100),Z6811,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3645,(R (R Z7752 u28 28) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4824 u29 29) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1328,Z5638,Z1328,Z1328⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,Z3935⟩,⟨⟨Z564,(R (R Z4962 u53 53) u117 117),Z564,Z564⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5827 u45 45) u63 63),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2872 u117 117),(R Z7133 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6714,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩,(R (R (R Z4406 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4716 u53 53) u117 117),Z194,Z194⟩,⟨(R u7 Z1146 7),(R (R (R Z5517 u29 29) u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6835,Z2177,Z2177⟩,⟨Z3712,Z7831,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4864 u53 53) u76 76) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5752 u63 63),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z7037,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4008 u76 76)⟩,⟨⟨Z653,Z5014,Z653,Z653⟩,⟨(R u65 Z1698 65),Z5850,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7192 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4264⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5336 u29 29) u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,Z6739,Z1937,Z1937⟩,⟨Z3428,Z7427,Z3428,Z3428⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),(R Z5388 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2012 71),Z6765,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3524,Z7518,Z3524,Z3524⟩⟩,⟨⟨Z294,(R Z4768 u76 76),Z294,Z294⟩,⟨(R Z1205 u20 20),(R Z5572 u29 29),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,Z6878,Z2255,Z2255⟩,Z3783⟩,⟨⟨Z473,(R (R Z4888 u63 63) u76 76),Z473,Z473⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5783 u53 53) u117 117),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2623,Z7068,Z2623,Z2623⟩,(R (R Z4046 u63 63) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5040,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1751 100),(R u61 Z6031 61),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7250 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R Z4316 u29 29)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4614 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5410,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2058,(R Z6791 u116 116),Z2058,Z2058⟩,⟨Z3609,Z7639,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z328 71),(R Z4793 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),Z5614,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2406,Z6906,Z2406,Z2406⟩,Z3862⟩,⟨⟨Z519,Z4930,Z519,Z519⟩,⟨Z1586,(R (R Z5806 u63 63) u107 107),Z1586,Z1586⟩,⟨(R (R Z2689 u20 20) u36 36),Z7103,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4100⟩,⟨⟨Z776,(R (R Z5227 u29 29) u45 45),Z776,Z776⟩,⟨(R u100 Z1794 100),(R u61 Z6299 61),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z3263 u125 125),(R Z7285 u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R Z4366 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4691 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R (R Z5477 u53 53) u107 107) u117 117),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6815,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3663,(R Z7763 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1362 u25 25) u28 28),(R (R Z5643 u53 53) u117 117),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R Z2479 u64 64),(R Z6957 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z3974 u76 76)⟩,⟨⟨Z599,(R (R (R Z4975 u29 29) u53 53) u117 117),Z599,Z599⟩,⟨(R u94 Z1634 94),(R (R (R Z5832 u45 45) u53 53) u117 117),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2876,Z7146,Z2876,Z2876⟩,Z4236⟩,⟨⟨(R u65 Z843 65),(R Z5289 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6718,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z3359,Z7337,Z3359,Z3359⟩,(R Z4414 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4724,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5543 u29 29) u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6843 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3718,(R Z7852 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R Z5756 u107 107),Z1427,Z1427⟩,⟨(R Z2556 u117 117),Z7041,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R Z673 u30 30),Z5018,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1706,(R (R Z5858 u53 53) u117 117),Z1706,Z1706⟩,⟨(R u121 Z2955 121),Z7199,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4278 u107 107)⟩,⟨⟨(R u84 Z902 84),Z5347,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1954,Z6745,Z1954,Z1954⟩,⟨Z3441,(R Z7445 u28 28),Z3441,Z3441⟩,(R (R Z4455 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23665 ok23665)
