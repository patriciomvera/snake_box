import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29848 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 1053925882802176024) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 105565599039546) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005126304) (lf 8560172030501967134728) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 963864884028997660) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 954875278705459276) (lf 128106595147973) (lf 128106595147973)) (node (lf 876589) (lf 8560009908611962896406) (lf 876589) (lf 876589))) (node (node (lf 10403094675) (lf 12080734260) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 1053965465221333020) (lf 12953460909) (lf 12953460909)) (node (lf 16040714443) (lf 15033303136) (lf 16040714443) (lf 16040714443)) (node (lf 17248805055) (lf 127554489745446) (lf 17248805055) (lf 17248805055))) (node (node (lf 10268893321) (lf 112159515082828) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8043645206227906461748) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 1103489671851704356) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 9150395792063801491480) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289283) (lf 963872582355566650) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 7453178237092054122508) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774698310208405636) (lf 116557292929052) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703013) (lf 837769590141796380) (lf 3288703013) (lf 3288703013)) (node (lf 120410416455883) (lf 1117004865827897420) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7010483408616565243930) (lf 16040911055) (lf 16040911055))) (node (node (lf 46730922074117) (lf 1008906378532012043) (lf 46730922074117) (lf 46730922074117)) (node (lf 12550840499) (lf 7527091331768779194412) (lf 12550840499) (lf 12550840499)) (node (lf 114912724066449) (lf 1103469878763061256) (lf 114912724066449) (lf 114912724066449)) (node (lf 3260675) (lf 127556100358206) (lf 3260675) (lf 3260675))) (node (node (lf 981886983751221386) (lf 1053959969877868630) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 846779546229620890) (lf 119858847760436) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 16443113520) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 9150449835259330035736) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 112163071557696) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071984270166999238) (lf 114358605185036) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1433759) (lf 136348502523932) (lf 1433759) (lf 1433759)) (node (lf 846773498580074636) (lf 900825483422728220) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5167996941) (lf 1053958868554301524) (lf 5167996941) (lf 5167996941)) (node (lf 2007267) (lf 91270202834976) (lf 2007267) (lf 2007267))) (node (node (lf 954862087250813060) (lf 12482723851) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058197) (lf 8634031084182186917932) (lf 12685058197) (lf 12685058197)) (node (lf 14295916739) (lf 1103464382010146836) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 122059347443786) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 8043645207327418089526) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393756454942) (lf 1103509466953613406) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522875))) (node (node (node (lf 1237127) (lf 837753102634795032) (lf 1237127) (lf 1237127)) (node (lf 1450151) (lf 9150566928849641881624) (lf 1450151) (lf 1450151)) (node (lf 8486466157489704943750) (lf 128655746220096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080093896) (lf 96766955749396) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456909) (lf 819754097288069172) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 14227767324) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 1116998269764829248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282405017) (lf 9150638997438796218412) (lf 12282405017) (lf 12282405017)) (node (lf 1098999269653364932) (lf 1103489670912180246) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3424537)) (node (node (lf 1318945) (lf 1117019160485757030) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 9150548930943806783542) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 7084324427007554584600) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15235326147) (lf 7822338323837052616762) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 111059801817096) (lf 6913024067) (lf 6913024067))) (node (node (lf 1155211) (lf 98959536390155) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 1053936877918584860) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035269) (lf 8486484170782192386124) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 8560036930209727168534) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1116991672695062580) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 15704342556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 128658296356966) (lf 1712209) (lf 1712209)) (node (lf 17181687998) (lf 127554758180906) (lf 17181687998) (lf 17181687998))) (node (node (lf 10805780617) (lf 14228185172) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814563866) (lf 109963242962996) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 1103509463061299236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 819738702581776408) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289221) (lf 123157785346106) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 7305631306099873546252) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81605370723245044590002182) (lf 119852807454731) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 100063074762780) (lf 103915728511147) (lf 103915728511147)) (node (lf 129207314784459) (lf 8265123246295321624660) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913457) (lf 91269800181786) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83417800140907063963435012) (lf 1035927978913873974) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 819749697698054188) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 1103486371437723656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1008926169741606923) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 1008905280094470196) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1103492972534120516) (lf 14832853197) (lf 14832853197)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 8043735262827291246616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 9150539929242110165056) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071983720075411622) (lf 8559964871516177481748) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 819749699241558060) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1035933474257109020) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 8486484176279750525014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 8560081971703559094304) (lf 1859763) (lf 1859763))) (node (node (lf 47832447000599) (lf 102263910432826) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 963864885774172204) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 1103478675661520916) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 130855843250256) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 15704580202) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 109963377180726) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 6272523563778688778248) (lf 15101321435) (lf 15101321435)) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 900803497418096664) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450149) (lf 1008889886931681304) (lf 1450149) (lf 1450149)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164155175485482) (lf 8560181044298291658772) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 837768496066019380) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 1117009263874179100) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 9150593986731289870426) (lf 7449747535) (lf 7449747535)) (node (lf 25233924200) (lf 7305766427282834440228) (lf 25233924200) (lf 25233924200))) (node (node (lf 18143619768341) (lf 981894678989979720) (lf 18143619768341) (lf 18143619768341)) (node (lf 2039991) (lf 100067638165556) (lf 2039991) (lf 2039991)) (node (lf 1098999269653250196) (lf 16442933274) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195163)) (node (node (lf 53328528777241) (lf 136348770959472) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575585) (lf 8634058111277509328950) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457250336) (lf 90169080578056) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 1008911880453030032) (lf 8633850929201975492632) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161633475) (lf 8043735281518988918842) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 127552476479496) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155085) (lf 102263641554972) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 864790088797028380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1044945627757707400) (lf 9150593979034708475980) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076833839) (lf 8560172038198548529174) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 900819990092513334) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 128650377510940) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 136355146301546) (lf 62128917192781) (lf 62128917192781)) (node (lf 2105537) (lf 108863462883376) (lf 2105537) (lf 2105537))) (node (node (lf 50031738724379) (lf 1053958868151468043) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 8043735278220454035508) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350219) (lf 16443031590) (lf 122610379350219) (lf 122610379350219)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 128655343566906) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608643271) (lf 6272640659568023879692) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 1105948) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 954865381221548060) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 123159530176596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7583965233) (lf 107762474844186) (lf 7583965233) (lf 7583965233))) (node (node (lf 117108257235077) (lf 1116992772475125814) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 837764096207568940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 1103503963624030216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178761) (lf 130855037943876) (lf 3178761) (lf 3178761))) (node (node (lf 1279038238836817932) (lf 1035947770391609434) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864795044787683500) (lf 12080513076) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1008927827197329612) (lf 1103496271203270726) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 117656804573195) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 954846691403137048) (lf 12282290339) (lf 12282290339)) (node (lf 127007486189767) (lf 9150548936441364922432) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755017) (lf 6272613642368306118676) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 963864887586111532) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1008916274136809500) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301381) (lf 8634085150467459645526) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 108862389141536) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 963875882433953856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388631) (lf 123156845821996) (lf 12282388631) (lf 12282388631)) (node (lf 1744981) (lf 1103492969312894996) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 14966595743) (lf 1106032) (lf 14966595743) (lf 14966595743)) (node (lf 12819325087) (lf 8265096208204882935862) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 81372987424776) (lf 15101321375) (lf 15101321375)) (lf 3506497))) (node (node (node (lf 9740205143286557491204) (lf 963853892201398296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1908913) (lf 10201464856) (lf 1908913) (lf 1908913)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 129207851638955) (lf 5903651740395191353366) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 954862086109429812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 1053959967663112220) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 122056797306916) (lf 2105565) (lf 2105565))) (node (node (lf 1261025489527685140) (lf 13422362635) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1482905) (lf 7822257255745224917044) (lf 1482905) (lf 1482905)) (node (lf 12618104422856248672278) (lf 1103478676466827296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3375389)) (node (node (lf 53330676293649) (lf 837753097467166744) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 9150593966940080570422) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212065) (lf 7305676339897124077576) (lf 123710025212065) (lf 123710025212065)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 8043591147639215128600) (lf 6644080675) (lf 6644080675)) (node (lf 46734412161093) (lf 954865383100809274) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 5903633720499123699724) (lf 15772442787) (lf 15772442787))) (node (node (lf 95117487743109) (lf 105562444922908) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703019) (lf 12080021532) (lf 3288703019) (lf 3288703019)) (node (lf 58829979639883) (lf 136353133035596) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994831) (lf 8560226081394077073430) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801122323) (lf 963870384875814966) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 7822230229749414133804) (lf 3691405331) (lf 3691405331)) (node (lf 114912858317001) (lf 1103458883646619656) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162371) (lf 130853695766576) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 14362001415) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 117659824472116) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1103489672254357546) (lf 122610245001371) (lf 122610245001371)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 7896071238244798824472) (lf 12148056227) (lf 12148056227)) (node (lf 56629748359235) (lf 1053944574903140410) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 104463000387596) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 128651921014812) (lf 1695883) (lf 1695883)) (node (lf 846773498580123812) (lf 1035930175722176540) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 128657088397396) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 90170691190816) (lf 811091) (lf 811091))) (node (node (lf 954846693886673028) (lf 954865381221548043) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107619411) (lf 1103478675124649996) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 122059079008326) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 119856096477274) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 7822257256844736544822) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034719) (lf 16443375696) (lf 53332690034719) (lf 53332690034719)) (lf 3359035))) (node (node (node (lf 188423) (lf 83564762955787) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 8486466127796380549144) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 123158187999296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 8560009907512451268628) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 11543863340) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1053954470104891420) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 14362214486) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 8560226086891635212320) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1008911876090232843) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 128654404042796) (lf 105015642742935) (lf 105015642742935)) (node (lf 186922681532436) (lf 1103469879702585366) (lf 186922681532436) (lf 186922681532436)) (lf 3277079)) (node (node (lf 12819095703) (lf 16643981323) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 82472499068936) (lf 14967070879) (lf 14967070879)) (lf 3195205))) (node (node (node (lf 13490069641) (lf 1008889885857349643) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 810742494416699420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532530700077023300) (lf 13422690376) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 129207784521898) (lf 7010483406417541988374) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812127763) (lf 981883680853491723) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 1053962166686400540) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966989007) (lf 9150639022727563657306) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 107763280150566) (lf 1810621) (lf 1810621))) (node (node (lf 88520954929301) (lf 13691314252) (lf 88520954929301) (lf 88520954929301)) (node (lf 2040001) (lf 8486340042399976734772) (lf 2040001) (lf 2040001)) (node (lf 122060220809414) (lf 1103473179177041956) (lf 122060220809414) (lf 122060220809414)) (lf 3490077)) (node (node (lf 87046201075363972919787536) (lf 981868287690506264) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 104462731952136) (lf 141302345375905) (lf 141302345375905)) (lf 3490133))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 83570400133144) (lf 123708011454617) (lf 123708011454617)) (node (lf 13356277955) (lf 864793390553235514) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564843680) (lf 7674737322161552801800) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 221195) (lf 94567060045852) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 981879282806915100) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 117661435084876) (lf 110514274869385) (lf 110514274869385)) (node (lf 925773) (lf 7305649325995941199894) (lf 925773) (lf 925773))) (node (node (lf 12013707411) (lf 1035926879402246196) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 123152819290140) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 136354475212896) (lf 14966972615) (lf 14966972615)) (node (lf 16040845503) (lf 96768432144426) (lf 16040845503) (lf 16040845503))) (node (node (lf 88520954912905) (lf 963886877550231636) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 8265006135112823734324) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1103490771363348516) (lf 1794139) (lf 1794139)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 7379517368183718068248) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 119859250413626) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 84671790792716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 116553869918219) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702989) (lf 900819985864507420) (lf 3288702989) (lf 3288702989)) (node (lf 129206509478091) (lf 117661971955796) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 7453205266386399789082) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170915) (lf 8264961094718503436332) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 1103472077786349576) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293443) (lf 7674737355146901635140) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 117656804786262) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 981883682330198068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 16443228222) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 109961363914776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687948871) (lf 7896161332227578953792) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999206) (lf 122055186694156) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695903) (lf 136348770959388) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 954868679756480540) (lf 3288719403) (lf 3288719403)) (node (lf 5436448837) (lf 9150639019429028773972) (lf 5436448837) (lf 5436448837)) (node (lf 2007251) (lf 8560036935707285307424) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1053944576715079738) (lf 1237015) (lf 1237015)) (node (lf 12148056213) (lf 9150539918246993887276) (lf 12148056213) (lf 12148056213)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 127556905664586) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 15436144742) (lf 6375596059) (lf 6375596059)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393488019486) (lf 5534653800828964536328) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162431))) (node (node (node (lf 1368199) (lf 837753097467133963) (lf 1368199) (lf 1368199)) (node (lf 15637815463) (lf 123155503644696) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 12885819456) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 104463537258516) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 819754091852234763) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 1035944469373550620) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 7305676355290286866468) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7896026205551489900678) (lf 1116998270033264704) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1581239) (lf 1116987273641852972) (lf 1581239) (lf 1581239)) (node (lf 1098999269653364884) (lf 16442900502) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3490073)) (node (node (lf 35736342749213) (lf 128651921064042) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926222913568) (lf 8265123229802647207990) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 87970057289736) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079192) (lf 7822194189957278826520) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13624729795) (lf 112162668904506) (lf 13624729795) (lf 13624729795)) (node (lf 6913024035) (lf 114358336749576) (lf 6913024035) (lf 6913024035))) (node (node (lf 1269899) (lf 100064618266652) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 1116987273641295900) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455598217) (lf 8634058123372137234508) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 96767089967126) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 837769595309211702) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 917532) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 15435956326) (lf 53331750412361) (lf 53331750412361)) (node (lf 15973728446) (lf 7305766433879904206896) (lf 15973728446) (lf 15973728446))) (node (node (lf 720660063086346376) (lf 14227767307) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414162721943142426) (lf 112162266251316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 1103478676869480486) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 7084387477402337886232) (lf 12013887651) (lf 12013887651)) (node (lf 954875284611965122) (lf 8634085135074296856634) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 108203214782563847118798918) (lf 87970325725196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187979) (lf 119856096296988) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 1116992771199516700) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206509461699) (lf 119860995244116) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 93468823470106) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371656237074) (lf 100064618741814) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12282388627) (lf 7527109346167288709164) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 1103489669972656136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 8560226106682844512324) (lf 3514795) (lf 3514795))) (node (node (lf 10477894764999764770828) (lf 14630469643) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 16443277380) (lf 15101305045) (lf 15101305045)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 83571943604235) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 8265096191712208519192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118210990497987) (lf 8043744292016778559552) (lf 118210990497987) (lf 118210990497987)) (node (lf 1908841) (lf 5903651739295679725588) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 819749699509993516) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1053947873035026460) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 8634058128869695373398) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 8560145022098342395936) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 1116994971229945914) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 8265123224305089069100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 1103486372243030036) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 127558247841886) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 15704342539) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 112162400469046) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 7305541231908302716936) (lf 123710025195679) (lf 123710025195679)) (lf 3375425))) (node (node (node (lf 9739988966106397196292) (lf 918817895927611416) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351817) (lf 9150593950447406153752) (lf 1351817) (lf 1351817)) (node (lf 57729796874311) (lf 116561655005256) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411962059) (lf 114359142055956) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 864790093561856052) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 1008923970718318620) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 126458467762266) (lf 5302214727) (lf 5302214727)) (node (lf 17249018089) (lf 107763145932836) (lf 17249018089) (lf 17249018089))) (node (node (lf 13745439023113) (lf 1008916276754251848) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711606425) (lf 8486322028001467220020) (lf 16711606425) (lf 16711606425)) (node (lf 1761367) (lf 1103509462390210586) (lf 1761367) (lf 1761367)) (lf 3244315)) (node (node (lf 53330676293661) (lf 774702701744455704) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559295) (lf 981884781841825846) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457250336) (lf 6272640657369000624136) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 9150359763266782461976) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 8265096210403906191418) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 130851011411976) (lf 15504007363) (lf 15504007363))) (node (node (lf 80999653353768227677749252) (lf 102258473926667) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 900818886352863260) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 126457528238156) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 110620845065368920025317422) (lf 108861718052886) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 918834388602028086) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 136347495825436) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 16643981424) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018081) (lf 114361021104176) (lf 17249018081) (lf 17249018081))) (node (node (lf 85231410240267290920763402) (lf 1117009264881107028) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 116560312827956) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350171) (lf 1103503965637296166) (lf 122610379350171) (lf 122610379350171)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 8633913979596758794264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 954875284410613892) (lf 12483166266) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777095) (lf 91268860657676) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 229387) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 981886979388424220) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 8634085149367948017748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454063665) (lf 108861986488346) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136316053) (lf 864793392096739386) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 8043645201829859950636) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1103509461182251016) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 111063962566726) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305586188) (lf 1053962168632688730) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 136351522422836) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 16443293766) (lf 1826911) (lf 1826911)) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 123154362793995) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 9150539907251877609496) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 119859653066816) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 7010483405318030360596) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731785) (lf 981879286095626284) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 13422362652) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 9150593984532266614870) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 8560181050895361425440) (lf 2007221) (lf 2007221))) (node (node (lf 100615582834835) (lf 963875879145439243) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292327) (lf 8634085127377715462188) (lf 12819292327) (lf 12819292327)) (node (lf 186922681647172) (lf 16442884116) (lf 186922681647172) (lf 186922681647172)) (lf 3162391)) (node (node (lf 10671579287) (lf 917515) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 116560447045686) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 8559955857719852957704) (lf 122610245099727) (lf 122610245099727)) (lf 3522881))) (node (node (node (lf 9740205143287027277830) (lf 981868290710913048) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1908873) (lf 136349643374616) (lf 1908873) (lf 1908873)) (node (lf 44535120437257) (lf 9150593976835685220424) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857656139978) (lf 7010456384819777716246) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1204243) (lf 954862082686615563) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 117655261069340) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449731143) (lf 8634112174264247173210) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 127554355527716) (lf 2105533) (lf 2105533))) (node (node (lf 1261021641035644936) (lf 13422911560) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2039989) (lf 8043618184630142189620) (lf 2039989) (lf 2039989)) (node (lf 12618104419007622332438) (lf 1103486373048336416) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3391773)) (node (node (lf 87045020344130017658339344) (lf 864774695634042904) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953460897) (lf 126456051843126) (lf 12953460897) (lf 12953460897)) (node (lf 141302345490641) (lf 93467615510536) (lf 141302345490641) (lf 141302345490641)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 8264952076524132401176) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 9150539925943575281722) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1053968771877191842) (lf 7305586270103599759372) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 112709673787525) (lf 109960223064092) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 1035926877187244060) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 1035940071998275660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 122055857782806) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004497941) (lf 981884780365135883) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840803) (lf 98967589650476) (lf 3959840803) (lf 3959840803)) (node (lf 123709085573325) (lf 1103463281693196296) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 107764890763326) (lf 3187075) (lf 3187075))) (node (node (lf 837756402512576650) (lf 14362402902) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844221098) (lf 8486466143189543338036) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 16443064362) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 105563317338136) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 9150639005135377612858) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 107761535320076) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 128649974218763) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 1053944574500093980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448843) (lf 14227996756) (lf 5436448843) (lf 5436448843)) (node (lf 811059) (lf 8191093047033168429088) (lf 811059) (lf 811059))) (node (node (lf 954862087250813074) (lf 981886979388424203) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 169328347742228) (lf 109962706092076) (lf 169328347742228) (lf 169328347742228)) (node (lf 5839151171) (lf 1103490769752735756) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 127556637229126) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 15033491552) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 8264979114614571089974) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690001951) (lf 16443490398) (lf 53332690001951) (lf 53332690001951)) (lf 3391803))) (node (node (node (lf 319495) (lf 774702707851493400) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 8634040080386325397528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 8634085138372831739968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 90169885884436) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219409) (lf 1035922481624170540) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 112157702848540) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769868) (lf 136353804124246) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798679) (lf 122056528871456) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782210711) (lf 12886007872) (lf 118209782210711) (lf 118209782210711)) (node (lf 855784546461073558) (lf 11543642156) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330785989) (lf 1103472078725873686) (lf 121510330785989) (lf 121510330785989)) (lf 3293463)) (node (node (lf 14966579351) (lf 16644137080) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 117659958689846) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038159) (lf 8559964864919107715080) (lf 14967038159) (lf 14967038159)) (lf 3227973))) (node (node (node (lf 13490135177) (lf 10201653272) (lf 13490135177) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 819749693805658140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532526851584983048) (lf 136352864600136) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1071985919098699946) (lf 7231844335302459260950) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3422740499) (lf 12080021511) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 1117012562409111580) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 1117012562409291866) (lf 16040730831) (lf 16040730831)) (node (lf 140753864720572) (lf 108862791794726) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 84122774184073) (lf 13690830859) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688345) (lf 837768494254080052) (lf 16711688345) (lf 16711688345)) (node (lf 122060220809366) (lf 1103475378200330276) (lf 122060220809366) (lf 122060220809366)) (lf 3522845)) (node (node (lf 123705863954585) (lf 1008889885857382424) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 1035927977370370102) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 7305793433487435923464) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539285))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 1116976278524887064) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430625952) (lf 108860778528776) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 352267) (lf 94567328481308) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 1008900880973791260) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 963882477960216652) (lf 128107132035271) (lf 128107132035271)) (node (lf 925741) (lf 90170020102166) (lf 925741) (lf 925741))) (node (node (lf 14161191059) (lf 98965107114036) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1117015860944044060) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714439) (lf 1053965465624068192) (lf 16040714439) (lf 16040714439)) (node (lf 17181819102) (lf 107763548586026) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805780629) (lf 963886874261880843) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629418) (lf 105565196386356) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909905947) (lf 16443015204) (lf 52232909905947) (lf 52232909905947)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 100065759117336) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 8634058113476532584506) (lf 112713432342661) (lf 112713432342661)) (node (lf 56631493189671) (lf 6125039685380314759180) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046280383705464964) (lf 117656804573212) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020201997) (lf 981884780365135900) (lf 3020201997) (lf 3020201997)) (node (lf 120410282221763) (lf 963886876006727764) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 87971265249306) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801187861) (lf 12214255627) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 1103473177297993736) (lf 123709085524113) (lf 123709085524113)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 117657073221718) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559227) (lf 9150566944242804670516) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 1103509464806129726) (lf 15101305051) (lf 15101305051)) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8043735284817523802176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044962122311188646) (lf 127552744914956) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695919) (lf 810742499986800684) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 963875879145439260) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1117009263874408532) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 93469226123296) (lf 2007219) (lf 2007219))) (node (node (lf 30238247673875) (lf 102262098051079) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 8265105209906579554348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 1103473178103300116) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 122059750096976) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 15435874315) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 8633941017687197483062) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195735) (lf 5903588682303826657288) (lf 123710025195735) (lf 123710025195735)) (lf 3277119))) (node (node (node (lf 1630343) (lf 864774700399067160) (lf 1630343) (lf 1630343)) (node (lf 1368201) (lf 8486511163792654336024) (lf 1368201) (lf 1368201)) (node (lf 44535120453701) (lf 136352327729216) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181459499) (lf 107762072190996) (lf 7181459499) (lf 7181459499))) (node (node (lf 10805715081) (lf 837768495797583924) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 1053958868151468060) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 8634085152666482901082) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 93469494558756) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7896026205551422750854) (lf 954873081225707592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953510041) (lf 6863008549512073887796) (lf 12953510041) (lf 12953510041)) (node (lf 1098995421161226388) (lf 1103473178505953306) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522841)) (node (node (lf 35736342749209) (lf 128652189499498) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575613) (lf 119858981978166) (lf 12953575613) (lf 12953575613)) (node (lf 193520556818512) (lf 8560009900915381501960) (lf 193520556818512) (lf 193520556818512)) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 8264916047727113371672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 918836586081779770) (lf 14161600707) (lf 14161600707)) (node (lf 7181459523) (lf 8560226073697495678984) (lf 7181459523) (lf 7181459523))) (node (node (lf 1400971) (lf 100059182235659) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 819754091852234780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249747652) (lf 9150566957436944203852) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856897103) (lf 104463671476246) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 837769590141796363) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 16643981340) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 136354877866086) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105593) (lf 104465416306736) (lf 2105593) (lf 2105593))) (node (node (lf 1269787) (lf 14228217940) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 918833287546896436) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224209946) (lf 1103486373450989606) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 7379535382582227583000) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 9150593969139103825978) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 8191075021639542636556) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187975) (lf 123151744991243) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 864793387331960860) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314800843) (lf 981901274516242516) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161873) (lf 96767358402586) (lf 7584161873) (lf 7584161873))) (node (node (lf 117108257235091) (lf 100064887177270) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 102266124582956) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 1103490769484300296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635348) (lf 14630871130) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559213) (lf 126455917625396) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1103509465208782916) (lf 15101305037) (lf 15101305037)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 94567060045835) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 116558433779736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007083520195) (lf 117660629778496) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642343) (lf 7010456383720266088468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 864785695783780396) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 105560632983580) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 981902374027870294) (lf 114912724082829) (lf 114912724082829)) (node (lf 134155586912434) (lf 107762877497376) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 84022336846697872777953286) (lf 900825487650652224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 119858310889516) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 130857453863016) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 15704612970) (lf 10805829783) (lf 10805829783)) (node (lf 12819325111) (lf 918834387058524214) (lf 12819325111) (lf 12819325111)) (node (lf 15101321431) (lf 7453115184498247565320) (lf 15101321431) (lf 15101321431)) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 954846692946640920) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1908901) (lf 126454038577176) (lf 1908901) (lf 1908901)) (node (lf 44535120453641) (lf 117661166649416) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 122055723565076) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 864790088797028363) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446959) (lf 14362001436) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 128657491050586) (lf 6375989323) (lf 6375989323)) (node (lf 140754200461544) (lf 108862657576996) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 18143619768329) (lf 13422362631) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581237) (lf 7084387492795500675124) (lf 1581237) (lf 1581237)) (node (lf 52232641372183) (lf 1103472079396962336) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 35736342700049) (lf 810731499300290584) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559217) (lf 9150566945342316298294) (lf 12953559217) (lf 12953559217)) (node (lf 193520556703776) (lf 7305658325498614562824) (lf 193520556703776) (lf 193520556703776)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 6862999526919656341528) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 116560715481146) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 7010429357724455305228) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000833945388945089052676) (lf 102263909990428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 963869282075574300) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249731208) (lf 128656551526476) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503521126143398363182) (lf 111060741341206) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29138736029715) (lf 954863185621057590) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 1053968764158951526) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 122057602613296) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590831888008332066826) (lf 1008923973335646294) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 954862084565925940) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1103509463195516966) (lf 122610245066955) (lf 122610245066955)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 1315075282931302404) (lf 837753101091291160) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 954875284611965060) (lf 136351925076026) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407277777063) (lf 93467883945996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 1138716) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 1008908577555300380) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478226456714) (lf 9150593983432754987092) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 127553684439066) (lf 974931) (lf 974931))) (node (node (lf 117110136283269) (lf 864793387331960843) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 8265006130714777223212) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1103472078054785036) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 114362497499206) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 1053962168901124186) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1116991671688364084) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1103509465343000646) (lf 53332690034775) (lf 53332690034775)) (lf 3424567))) (node (node (node (lf 1105927) (lf 136348502523915) (lf 1105927) (lf 1105927)) (node (lf 12282355879) (lf 8265105198911463276568) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 8634058116775067467840) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621357445551800392) (lf 7453205263087864905748) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1035937872303685660) (lf 11879702695) (lf 11879702695)) (node (lf 121510062301325) (lf 126458199326806) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 8560199065293870940192) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 981890277923356683) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292311) (lf 9150593961442522431532) (lf 12819292311) (lf 12819292311)) (node (lf 186922681647124) (lf 1103509461987557396) (lf 186922681647124) (lf 186922681647124)) (lf 3211543)) (node (node (lf 12819095707) (lf 1138800) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 8634031089679745056822) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 5903633718300100444168) (lf 14967070935) (lf 14967070935)) (lf 3547567))) (node (node (node (lf 10268778629) (lf 981868287690473483) (lf 10268778629) (lf 10268778629)) (node (lf 1044931881714614408) (lf 1053925883205468184) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 126457259802696) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857656139946) (lf 7305604289999667413014) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1543675923) (lf 963869285364187188) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1117010363385823260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448523) (lf 1035947768579670106) (lf 14027448523) (lf 14027448523)) (node (lf 2007261) (lf 96768163708966) (lf 2007261) (lf 2007261))) (node (node (lf 1261025489527685128) (lf 1117002667811340360) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16711590041) (lf 8264979113515059462196) (lf 16711590041) (lf 16711590041)) (node (lf 122609976631495) (lf 16442982432) (lf 122609976631495) (lf 122609976631495)) (lf 3440925)) (node (node (lf 87046200935750735069642768) (lf 900803493189877784) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17248559265) (lf 128655075131446) (lf 17248559265) (lf 17248559265)) (node (lf 123710025113761) (lf 96766150443016) (lf 123710025113761) (lf 123710025113761)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (node (lf 112713432342723) (lf 117660227125306) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 82472767504396) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 109960491499548) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251149) (lf 98963563118620) (lf 3020251149) (lf 3020251149)) (node (lf 99740291179273090748661770) (lf 1053954470507790412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 127553416003606) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 981884783653765174) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 810742498443296812) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573321) (lf 1103464381204840456) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195139) (lf 108864402407486) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 14362435670) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855787295844221082) (lf 9150548929844295155764) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 1103509463463952426) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 8633941001194523066392) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 1116994970223247418) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 108861046964236) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 9060614172) (lf 1433735) (lf 1433735)) (node (lf 846773498580123788) (lf 102262098051100) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5167996997) (lf 136353669906516) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 7231871362397781671968) (lf 679987) (lf 679987))) (node (node (lf 7822230218758660702340) (lf 1008908580441292858) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170901) (lf 112161729380396) (lf 12148170901) (lf 12148170901)) (node (lf 14430150867) (lf 16442818572) (lf 14430150867) (lf 14430150867)) (node (lf 3195149) (lf 130855172161606) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 123152819290123) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893935505438) (lf 102266795671606) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 16443572328) (lf 52232909938767) (lf 52232909938767)) (lf 3440955))) (node (node (node (lf 581639) (lf 810731504870522904) (lf 581639) (lf 581639)) (node (lf 1368229) (lf 9150548914451132366872) (lf 1368229) (lf 1368229)) (node (lf 8486466154191170060422) (lf 9150593972437638709312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 91269397528596) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940489) (lf 1116987274648551468) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 981901273039798300) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 1035945569556414550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 127554087092256) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 12885426187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953510069) (lf 136350985551916) (lf 12953510069) (lf 12953510069)) (node (lf 117112149942421) (lf 1103473178237517846) (lf 117112149942421) (lf 117112149942421)) (lf 3326231)) (node (node (lf 14966841503) (lf 126452897808486) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 8486466144289054965814) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967038111) (lf 7305604282303086018568) (lf 14967038111) (lf 14967038111)) (lf 3293509))) (node (node (node (lf 7379382255801213173892) (lf 1035911486239457304) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 864785690750451740) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532530700077006856) (lf 1117002666804641864) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 925803) (lf 7305631311597431685142) (lf 925803) (lf 925803))) (node (node (lf 5570224147) (lf 12080701492) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 15033171996) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 126458870415456) (lf 13893198023) (lf 13893198023)) (node (lf 17248936159) (lf 114360350015526) (lf 17248936159) (lf 17248936159))) (node (node (lf 10268893333) (lf 13691347020) (lf 10268893333) (lf 10268893333)) (node (lf 2039961) (lf 9150422829054728552500) (lf 2039961) (lf 2039961)) (node (lf 118211594469526) (lf 1103478676735262756) (lf 118211594469526) (lf 118211594469526)) (lf 3244321)) (node (node (lf 123708011454623) (lf 10200776728) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 1053942375879884854) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 7674728314962298044424) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359063))))) (node (node (node (node (node (lf 286727) (lf 3440987) (lf 286727) (lf 286727)) (node (lf 864779649745617040) (lf 6641602569237720039448) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14161584323) (lf 109963645616186) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 8560181037701221892104) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 98965106622492) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 11543085084) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912455614601) (lf 119860458373196) (lf 114912455614601) (lf 114912455614601)) (node (lf 630829) (lf 91269531746326) (lf 630829) (lf 630829))) (node (node (lf 10403111059) (lf 98963563118603) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 15435874332) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 1117015860944175200) (lf 16040845519) (lf 16040845519)) (node (lf 17181819070) (lf 108863060230186) (lf 17181819070) (lf 17181819070))) (node (node (lf 10268876937) (lf 981901273039798283) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 9150449850652492824628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 1103503965503078436) (lf 52232909840411) (lf 52232909840411)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8633895965198249279512) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 9150566947541339553850) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808136231) (lf 7010483400919983849484) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 117653515763723) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 12214255644) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206375243971) (lf 9150548947436481200212) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584210993) (lf 7305649328194964455450) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801122309) (lf 12214951990) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 8633895976193365557292) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 1103478674856214536) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326211) (lf 8560181070686570725444) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 1117010364392734806) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 123157382692916) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1103490773510832196) (lf 14832853205) (lf 14832853205)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 56628540203047) (lf 9150503878454858579992) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 116561118134336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166769830) (lf 82473304375316) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7600842271574581133446) (lf 810742494416699403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 12885426204) (lf 4228259887) (lf 4228259887)) (node (lf 5436448781) (lf 119861129461846) (lf 5436448781) (lf 5436448781)) (node (lf 1859795) (lf 96767761055776) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 102263641997370) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 117659287601196) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1103475377126588436) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 127557308317776) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 15436177510) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 864791191529979958) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195727) (lf 6051162634893771505672) (lf 123710025195727) (lf 123710025195727)) (lf 3309887))) (node (node (node (lf 1122313) (lf 864774695634010123) (lf 1122313) (lf 1122313)) (node (lf 1908903) (lf 8634085116382599184408) (lf 1908903) (lf 1908903)) (node (lf 57729259987013) (lf 112163608428616) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 108861583835156) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 837768490630152203) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 116555749425180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 1008926170815397978) (lf 6376005711) (lf 6376005711)) (node (lf 25233924214) (lf 96768029491236) (lf 25233924214) (lf 25233924214))) (node (node (lf 1253401) (lf 963880280480464968) (lf 1253401) (lf 1253401)) (node (lf 1499289) (lf 7084369478396991160372) (lf 1499289) (lf 1499289)) (node (lf 9003002017000365523092) (lf 1103489671180615706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 35736342732825) (lf 136348502524016) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575601) (lf 8486484158687564480566) (lf 12953575601) (lf 12953575601)) (node (lf 193520556818464) (lf 6272631650169745866760) (lf 193520556818464) (lf 193520556818464)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 8265006124671624741008) (lf 94568200896536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235342531) (lf 9150503897146556252218) (lf 15235342531) (lf 15235342531)) (node (lf 13060772241828601151522) (lf 122054918258696) (lf 13060772241828601151522) (lf 13060772241828601151522))) (node (node (lf 1663115) (lf 100064886702108) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 837768490630152220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 123158993305676) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076833871) (lf 107762206408726) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14161240211) (lf 864791193073483830) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 126451354222620) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 15704391786) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105569) (lf 107763951239216) (lf 2105569) (lf 2105569))) (node (node (lf 50029859676187) (lf 1035944471588290644) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559963) (lf 9150503893848021368884) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558295504352788506) (lf 1103489671985922086) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 7822257240352062128152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 126456320278586) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214755541699262988326) (lf 90169349013516) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 229383) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 918836583665713180) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584161841) (lf 104463939911706) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136283283) (lf 1116992772206690358) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 8633913990591875072044) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 16442785800) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305635340) (lf 1035947770123173978) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685058221) (lf 128654940913716) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1103512763743715396) (lf 14832804045) (lf 14832804045)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 100064618266635) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 8634031073187070640152) (lf 11745419427) (lf 11745419427)) (node (lf 118211393167559) (lf 8634040102376557953088) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243913) (lf 84672327663636) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473613) (lf 963864887317676076) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1116998268757737500) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 8560172043696106668064) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 954868679756480523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 9150566939844758159404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8043744303020015894674) (lf 1103490770289606676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326223)) (node (node (lf 12819112095) (lf 917511) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 8043735279319965663286) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 76974940848136) (lf 15101321423) (lf 15101321423)) (lf 3440961))) (node (node (node (lf 9740205138888510980100) (lf 954846689523597323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450121) (lf 128653061865496) (lf 1450121) (lf 1450121)) (node (lf 57729259986953) (lf 119860189937736) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 127553281785876) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 900818890580885556) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 1035945568885194780) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731147) (lf 14630649946) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 114360215797796) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 13422878792) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953493657) (lf 7379535397975390371892) (lf 12953493657) (lf 12953493657)) (node (lf 12618104422856248672326) (lf 1103473178908606496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293467)) (node (node (lf 53330676293657) (lf 819738698689249304) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559201) (lf 123157516910646) (lf 12953559201) (lf 12953559201)) (node (lf 123710025212113) (lf 91268592222216) (lf 123710025212113) (lf 123710025212113)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 7084360455804573614104) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8634031091878768312378) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 81373255860236) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017446539126980612) (lf 105557411463179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 981883680853491740) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 13691125836) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 114359276273686) (lf 16040943847) (lf 16040943847))) (node (node (lf 46731190509587) (lf 954863182198259723) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405347) (lf 7527082324569524437036) (lf 3691405347) (lf 3691405347)) (node (lf 101553901283135817486237712) (lf 1117021358502314090) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248821441) (lf 127555160834096) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897410068490) (lf 1008923970718318603) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 9150539922645040398388) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1103478677137915946) (lf 122610245066907) (lf 122610245066907)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 7822284261949826400280) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 1035930176393625658) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 96766418878476) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433739) (lf 126452897726492) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 12482723868) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478159274122) (lf 126458065109076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 7453223284083444187168) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 864793392365174842) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 169328347856932) (lf 105564659515436) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107603027) (lf 1103475376589717516) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 8560226107782356140102) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 119854284357643) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 7084387493895012302902) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 16443326538) (lf 53332690034767) (lf 53332690034767)) (lf 3522871))) (node (node (node (lf 73735) (lf 83571943637016) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 117657945423896) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 9150566950839874437184) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098120) (lf 87970862596116) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 5435957257) (lf 11543085067) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 13690830876) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989769924) (lf 128657222615126) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147479) (lf 114359947362336) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 981890281211904064) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 126455380754476) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531270608053633044) (lf 1103512760522489876) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 954863184077553718) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070927) (lf 7305586267904576503816) (lf 14967070927) (lf 14967070927)) (lf 3178821))) (node (node (node (lf 13490004101) (lf 1008889888475185176) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 1116976278525575192) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 128656283091016) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857655943338) (lf 84672461881366) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812111379) (lf 963869282075574283) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 14630469660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027448519) (lf 1053962167089184858) (lf 14027448519) (lf 14027448519)) (node (lf 2007229) (lf 104464745218086) (lf 2007229) (lf 2007229))) (node (node (lf 1261025489527668744) (lf 981896874993221643) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1581209) (lf 102266661453876) (lf 1581209) (lf 1581209)) (node (lf 122609976533143) (lf 1103503965234642976) (lf 122609976533143) (lf 122609976533143)) (lf 3473693)) (node (node (lf 87046201075363972919820304) (lf 963853888912588824) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595480224) (lf 12214730806) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 7305766411889671651336) (lf 123709890896033) (lf 123709890896033)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 810731503327019032) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 8634040099078023069754) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 7010456379322219577356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 112155286536203) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 1116991671687872540) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 9150639015030982262860) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040943791) (lf 6051252716781923729434) (lf 16040943791) (lf 16040943791))) (node (node (lf 29138736029701) (lf 1008906381149601846) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282405043) (lf 9150395803058917769260) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 1103466580228128776) (lf 123709085556937) (lf 123709085556937)) (node (lf 3252619) (lf 114361960628286) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952621706) (lf 1035945571099918422) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 855787295844155546) (lf 8265123228703135580212) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 1103490772168654896) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 864774698855563288) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 109964048269376) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 111060070252556) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 7516422155) (lf 1695879) (lf 1695879)) (node (lf 846771849111306380) (lf 1116994970222805020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 1035944470044786772) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 7453232291282698944544) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954862087049461892) (lf 12483354682) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 1103509461450686476) (lf 14698586323) (lf 14698586323)) (node (lf 3244301) (lf 114362765934666) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 837769593765707830) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 16443621486) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506491))) (node (node (node (lf 1122439) (lf 819738704125280280) (lf 1122439) (lf 1122439)) (node (lf 15637733541) (lf 119856968712216) (lf 15637733541) (lf 15637733541)) (node (lf 8486466157489772093574) (lf 126456722931776) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016073) (lf 93468420816916) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805715085) (lf 1116987274916986924) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1008922871206674460) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989720716) (lf 1053959968065929302) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986667575) (lf 130852622024736) (lf 7986667575) (lf 7986667575))) (node (node (lf 7895918115861830975622) (lf 12886040640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499317) (lf 1035922479812231212) (lf 1499317) (lf 1499317)) (node (lf 121510330671253) (lf 1103478675795738646) (lf 121510330671253) (lf 121510330671253)) (lf 3408153)) (node (node (lf 8191210140627843104918) (lf 126453166243942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028256) (lf 963870383332311094) (lf 175926223028256) (lf 175926223028256)) (node (lf 8265145767599913156766) (lf 84671522357256) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162439))) (node (node (node (lf 1138699) (lf 83571944325144) (lf 1138699) (lf 1138699)) (node (lf 129204361732267) (lf 954857684640038940) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 116561923440716) (lf 114912455614661) (lf 114912455614661)) (node (lf 876621) (lf 87970996813846) (lf 876621) (lf 876621))) (node (node (lf 10134659219) (lf 12080021515) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 1035951066443415580) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 128657893703776) (lf 14966972619) (lf 14966972619)) (node (lf 17248936127) (lf 122056931524646) (lf 17248936127) (lf 17248936127))) (node (node (lf 10805780631) (lf 112159246647372) (lf 10805780631) (lf 10805780631)) (node (lf 1116998272919437464) (lf 7822284277342989189172) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122060220711062) (lf 1103486373316771876) (lf 122060220711062) (lf 122060220711062)) (lf 3277089)) (node (node (lf 106113677861009) (lf 1035911484024258584) (lf 106113677861009) (lf 106113677861009)) (node (lf 6644342851) (lf 7822284280641524072506) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564941984) (lf 107761266884616) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p29848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1840ae416380c2058a0b2c06102c901f602f807c8147022405140a1811202820b0c06102c1057e030815e8ad31b442b445658da215922b0c6d10ac1159e36885669eb3022c7ac419d811606720cdc08b0335068604581a088bb019422e445f80ca117a22cc06508b13de62058f789ea3018c7a8505f8e1e1bea82ec2e52039416e03081cd02fe0572819d03300d51e3e0e6806102f21e3a82cc617004d415e269852a85cf1a7c173501181aa404282ac3af05711e668268798a0a70b1c06c83db05e940b60e0805b069240b2828c7c7077d11860328460a09f03b429547c7901e1f1a3b3c8430ecd413641987850469412e2ff852ea0930404013415382a604423a5c4530af903a602280e88497016c12540a98e9602a27fec05b1ff9411e27c80c68ea31d4404b504585fe031a821c3db03e541063ef8730a07f09c432147ed908a1fb281ec08d05a6031a25ac08f096940160549005029d12de04784b68f230d243c8503b8056025a3f8c7350f31001606a84f10c46001228bc7f10a2d1d3e3a780a88e8b02a43a288430e6201ba002c46f00ae001281cc74501513fbe7f7824a9063211c41886bea013015c804503781a601ce02b8072a01300bc0354ff982da034c162879180ae40244078791049200240018ff8a013015c39c875b20111f1641387c49ffb03e40df808507060d240c9902d0ed71d5c3b54ffb801602a47fd871c8f37203c3cd47e1811a3ff23edc8330fb51d463f080a88e8f1d1c0544129805a015c06981a300da1d440945035a04e0f8a819d01703e540c602b80cb012601b4817c7350e7d40b607c814c84f30e0c13c502b8a7216d42c55029810a09e23ddc8470f751d0e3cd880f0e85409e41c87ce95cb409c08d812315c9409e52781251401409629b8fe68e571cac3fc4fc58a62179a402c84710091ee67e287b8907320ec41c474d8e9a02a23fac8470fe9408e18783388f970f743e587b8a0433f7c19b501f861e0cda7f4c0df1fd11d463a888450e65407627d80c68e3f037438f501b80c207641aa815ca03306241f480e5040d1e5642187948f1b20cc3c650178efa1cd64198734a023016c808501590921ee2809cfdf0dc9060e0208182a02300b40354fe19fc21b9239ec8450e791e763ce82f6a017021402d821b201609ec3c58797908a1e5a807c05b201540360db81a5015202543f0c74510861cea3a4c0cf053e0bda38fc089007e028238dc7490151001605487450e921c6c38f87310fc2001403747e38f22203c3f1500b8436092a804c06b00020532803c0930f3f0bd439e88450f3d1e963d280a88eaf20cc3ab50058eae20cc3a447a58e963dfc0a647258e4a1e92002c005088d3fa60448fe88ea7210c3a9500380b200bc069816d1feb01ac7f5c0a91fd61cc23b6c8270ed91e267fa8788a00306fc0a64fff90861e223b4c8450ed13ff610f82908fbf210c3ef4ffb908a1d1a0cfc08b033d1e3e07f815c8eb31d64413878e9ff305340358ff78ea63fd642187309fe721143a84f77811e3dda7f8c7250f213fbe3c880a90e4a1d327f6c2f50f3b02a43ce8feb90861d127f4c04701412d8e33e8b629f73144c3298f928f6f1b4421185af0ac11cb639687b684533ee43dc4227844e08a436646598d9e19643764fe78aaa3f0e3fc86e70e571cac41f480383d2179a397cfc30e5e1ee440183870d7a162a7f2c19103593f8e3fc830f0e561eb419c4fa99f521ee27f0c3391fbf20dc3d4c8470f513f7641b86e68e5320e439487cf07b93f6e17483dc9fb314d42aa4fd78db610fc2b74fd58e56205c2f34fd38d7a0ce27e8c221004d3f3e0d68a868f971cbc3e54fcd8fee15527e5c8170e563f263e883de9f8f07bc1ef4fc58e5e3f0e3e583de9f830f7c1a68fbf8f961ec642487b09f7b1fd442388129f7707ac1ef47ab8f560f7c39487ce9f7321243d34fb7861a0ce27dac07b09253ece2d486fa9f6305241a64faf8eea1fde41d87f69f5b200c42487708ec71cac3b147f38fe63eae42488029f53212441a4fa78e521ed41a647fd90921ff27d2c39d073e0cb41474fa39f3a1b327d0c7751f3f20ec3d54f9d8042008c30d4f9b845a0b7c1474f998dbe05242b84f9785ba0a327cac2db051d3e4e37185e50a6320e441d88148a4f149c05985309f2314d42a94f8f9c760a7c7874f8d87820e7219fc33f020604da7b2c40b1ec93e2e04784fd081612da7c4cc99192e19346494f879c1611ac7024f8587520e823e1c0af016615f42ef43bd8a06076c2bb85de85f30b1c17c83bd0f3a210c3e14f838e223e061d686fa9ed715f47b5418380be03940c1807c9eff209c3ac4f7d88b63dee31886cc844702e405f80268443088411186cc9ef3019427e84589eef13fc25b4f7596c60ea461e4f738a0e031a7b8c1050a9d3dbe2d684da9edb1b1c2bd4f6b83a2177a406c84310193da62d684de842302b405d820c84170844057820a980b2ce41d48c049ecf030410643f187e203ac1844f65811e13f425845f98bf217dc37d4f638be617bc37d4f61811e10147b0448b89ee019423f840308b503a602f80e9091601f27b0c4c909ea12c27afc22505193d7628e8525018d3d6e36b86e69eb3043c0ce4f578db21b9a7aac5410a86009a7a9c315076a0e127a8c22505b6096a648c5b50a721622287c50f0a2632427a7c43f08f1) (ReplayFast.packedGroup 6 0x45f62e685fea2f714bc26d5179803a02d40be815ca2ef023c04591758a8a16827e0c6d9062a0ed47e04937926e22528b9c72b0aa945c619c87af1c9b21047ab4937803a02d40ae8377126d387e72681a91c3d38560d181a51c2924f60d38e2a926f24dc05a80b707ae00740b2908d127a07ac0ae817d02fe022c75280891c56069c72b516f8a8a17542d142a58f520a9419d422b845608b4366516d8b6a201440985e6a2d7016c10a8718a2d312cc25b91678b5244828b2c08709da1faa8b1c0cf01b237128b0c2150465457e075915d839e031a8adc0eb03a2031a8a1c50508bd3c2e7688f1d1e223c2c0e791429e170fcc1f48f0a8087010c03e51598c9a194463c51578e1e17ea8aac44b004d4536030914ca2a73d4413a5151a282031c04583a0a29f43d47ab514d80ca15fa8a5c5050e091d0e14b8742a05311cc7474e3185860b14718474381261d0c81451498e261bea8a3c5cd0af54516333849ca2870b5c1eb4fef9fde1cfa8a0c08d05ba031a89fc5f1041944f638e8732a00b0164802513b80a2009a89cc217053640a289bc70f0e0944d630986cca2670c141d6809d057944c61618217052a09ea897c4f30c3e111a896c1d3020e0592895c50308bd10d627e8434a25307541cb82dd07ad3e5e1cb8f96a24f3e7c3e747158e2a1bea892c5ab0df5448e2d58560a24315142ce41418202066a09dc141002204ea88fc53f0f6d447629f8560a237038c29644358816116a215c42b002a10d288cc0e30149445e2d3853f0ac5445619083a0a22714fc2b351118a7a1592887c7170bf5443629e8562a2170eac37d51098f7a3e7c8115107850a3e12882c5a90952166a881c1570af5440603d84949f9b020c04390d90a6e3f3440350ff902620543fa88390aaa1ad437350fd83de17b287dc3390d6e1b9a87cc1e10bfd43de1d486faa1eb409c1ef50f385ca1a92878c125036143be1d983dea1db12a43608672a1d740543b850e9850a19d2873c28507354396187838aa1c7087c14750e18106020486fc1eb035d4376815880721b720e437350d98a6e163a86bc08709de1faa86ac08901be031a869c6f909ad43462d485a0a19f012c05150cd896a12dc2028f68a10303b484050cb880211bc2239041a08201ba823c1d101da411a864c7530e75431e01880d508ea01ba862c6110ce5430e06784bf006e025a860cf11217f11a478750bd807e028a85dc08b0b9e172406390b9802e06722e9c5d3216f15142cd50b583a6041c0cd50b38b2e3d62301c6030de217f2819c3db037640ca858c36702c942be0e28349029942b62a285a50b8a166a855c1012153072c0cd50a78336067c087859aa14b17e410550598c324162851c6390d99428630d86cc908f0694423509f85ae0c2284ec1cf040d426e1a8902d881e10343664759869240b43ac8248a13313dc22d50978a7a158284ac5370b111e2610a90090f120922849c50308c1424603081d9018d423e2fa820ea11b1c3c2e68708a11705f409b508983b60572843c2d90611421634e8704a107032c015806aa10317d4106507f8e221c1a83ec1dd07ad41ee2d786fa9ee707747b94799842e1e6413d50798c2219e283bc53d0f6d41d61fd8444a0bb0764030905ca0e710242184f7385ca3dca838c50308b1211e14d8846a0df0c3c1c2506d8b5e158a835c4f708b141a606f883aa0cf0adc37d506581c6135405143eb87d61bea831c025085d145e3f58516a0c31c0437d476b829e1dac0ca503b8442090a81cc5050806116a818c3d705ca1c12806c4f708c1402e06283d6a00f0764801c0ff02b93fe637f86769fef012406f82b701413fbe39a806a9efb038c26980a49093100c2184847806a085c049874304f51fc63f8806e8813102420386cc908b01ac7fb900090871c3c2e687049067033c01a829f106520ee2fc852e8fc71f8c22348338102401a3a8c0810ea120be02d8fee905b0334806482b80ca3df2002c2c5000920a60dc900284f3021413c412981ee04a2413c081206120960dc8ff89047020481d48198596402a037c05700dd01ae02b806a80e3015c038406d80ae01b20c9c0830325092602d8248812f020404b427b810a09ea0cac0830329065e0418196888f017422340938102024a24ec0870939111602e8444849b016c126415180b205420a7c059029d053602c814c8937021c24d409581020252400c83b10011f9e41d87e68f6b20ec3da476190761d823b9c8470ee51e1641987848fd7210c81c471990861c623eac8430fd51f4e3ea87d28f831f543e047af8faa1eba3bdc7d50ef51d963ea8764902f206440b4809903220223fcc8190ff11de640c8778904320b441247e9905a20823e4c82d0fd11afe42486be8c1f1f2430748118f9220aa407c7c910211c9e4078726903f203c414481d901e208a3c3c80f0f0d1dfe413877e8e3b211438e47d9908a1f623c1c8450f051afe41786be8c1f207c3074727903a183a005c72700151c8e391800a8e431c84005471d8e3a002a38cc719001540ce06980572065400607c8059200140660e790189f3702347cd4f95811a3e527cbc08d1f2d0cfe026833e8963023c25840a5811202921a2c6d3068912ce04784b284b7018c12d4291811a0a42146c08d05190a3e046828e9ebf02347af46ed8d9e1bb22b1c6d10ac5116e032845a82bb)) (q (ReplayFast.packedGroup 6 0x88c22d47438a0a116a3a0c6110cf509e634c86110c81064e2678151880a12c2001c383052e000c0c9800100120542001c76f0eda1e6c3a082790006024a0a8c2c30e8503e60df80f902a1204602c81c70e9920262a3879388261b323b5c0ad01561014027802682f305e40af42d585aa0aac112828e8ba716a425085d28d2706fc07c81a302d21daa179c627010e199c10d882f049620643c982f310221a4a3dec1ef0f1f43d437444b58daa1b6435a870f134a423442185cd07660b9425a878f0f7a0d5c4048c371292251c5df8c0318321a8434b83d5018e30e433f8c0d0a4618040f08201157a277c51a4809934a423436c83cd1552269436c86d5211a210c25a85cd0f1e1ef41ab83cd17ae1c3c172892d07a224ac5fd86a1018e2f1c1d986b510122f34291860103c2080451489df823a0f7c2aa87f70f9d2026421867f17f91ef62d687bd079a2ff433f8bcc8f7b30dc60686970cfe30e23c7c72d07822efa25ac6d513c62c3c4d2908d10860b9436a89e313be1b6425a8bfd07aa277468a869d018e1e3c67a83b30b9a1c3c35b86b503220e1c3de87bf0fee1de4404858f092e27946108cdf1935279636a86b50b5616b465f89e51935278e4d2908d0db21b5442184b517fa0f543c783b30d6e1ad4350869719ee2c440c883870f7a1efc3fb87791012163c4f185ab0b5a330464e89e5897a154a4f1c497211a210c17289e313ca031c2e6870f1842327466fc5230c0243547b74c21898243e40d744b587022694846884305ca173438786d50db212d45fd892d12561a8433f8bcd0b5a30840e785fe984316b41eb80c7130308142918600896b12d42d6897f8cfe325a25ac9a51086173438784b509f617ea25ac9a506ae42341ea86630f1e210c17285cd0e1e12d44bf800f003e022433f89810bf63f0426e497f8e1e269484685cd10860b941ea8c210bf62694846884305ca25fc06385cd0e1e333607685fe92ff19fc4bf4c818cfe320256dc67f15b530862fd8523229a031a25ac08f096e12d400d80c70a46180486a90cc8f1f0e044d285cd0b4a15143c7912097fb2fec34b8bfc96931404335841309651e3e2e6848ba16a15ea1abc5cd10864234387881f22fa451c2fd878f06ae14f436885790ac2428c24549a58e1e1b5436b86d917be268c4d28cdd169233342e487090e0a0f4c1ea86a10d2e031c66f85a50dae19fc64285230bf52d2636a86d719ba1b645ef86b70d6a46841d983d307aa0f345a485b3232e30825a4c9a513461c3c38286a11691465e8cf8387232e1efa8d0c6d70daa33744d289a30e1e1c2438385d10b9e1a8c5a4c697018e337c33f8c850a46337c2c18681169202748668f6ea33f0644579519ba33646744fe812315c1467608d81251499466e50e8a99023a2e4a8ccc06100be080c0c548f190ae21b4092885c914323c44438123114123c608e811b11e1465e404858aa32b162c8c9cfad035d46461d286faa31f1b54371518d8a7a1b328c5c7171f014036248900d0929462635a86b712611cb61e1872ca30f15142cd84350b0146160e79140a30712a426e517b864a04bc1a25079811e023483c5179823a3f628bbc0b90156023c044917aa28f14f48a3516f8a3e181282dc08f0112007c007905a9c2b385446c4e278b4a389a865c8370f52408a856c1231f4d416e26e84db1f83147c2184fb1824a3e9e19c8eaf8f5e3aae42086e69cbf0c3408d83389ca714f43a5481f8b56443234ac695103e1d3271cc8370f52407a713c08f011617242cf4e1f8db240924f4c5370aa92336047808b0b4e23324dcc6df1f61258e3d687f91fb124de29b81231263155448ec33911bf1ebc3fd48d38112023415e48cd8a7e1682461c089011a0afa14cc0b5003a05741bb82988e5b1c4438442998e5a0a6400e80b502ba02dc1eb88cd06fa230a3d9c3af0f6523360bf891c8e5b0a6449b801d016a0574396837d12620ed44b1472d816a00740ae829906f627a4396868511bd1cb61d68089011a223a14cc937003a02d40b28299116a1cb4466819111a6226434289b891a7226446948cd816a00740b283b3016e02ac044808d011642348c28309041a3ab47558e231d4a0a5c1ed88cc9c2b1a144ea49cd89d6432a396c72d011a022437c82bf12af09a415e48ab811a022437c888e9133023c045916e8533461414c488f86020af2442c9cd0cfa275214cc299124d1ece11d82be85331cb437c89370286022404683150db2223c44c834d0f661ed43dd87cf1ea60f741748299057a2212447c0b5016e0f5c49b801d02ba0594055808f1156223c856820d123b05f4044808b1c2a387a447d179111d22ae36c831502863e9a396c0b5003a05948bb8937028645e4396891d11560c544ab83b32301255e4ab8e27230e460a713c089011a0e0c71a81a71cbd255e04489571cc6069c71c4e159c2a394c0d38e2692af022c757488f926e22ac48e86d9062a050c05b80b501120f5c4ab83b51f820d3470a83870f761eca396c0b5003a05948bc8937016e46141eb872d211a02d4055820d111d1cb636c83150286416c44c83b50e59416e00e819120b6460a70fce1f1d41461e00e905a911f223c0c89182a30b02d400e837702b9460e044808b22fe393a8c0c6d90e5b0d34373872d10813e9e0c883871f4e1ef2885c6d3221545fe75281a91c45) (ReplayFast.packedGroup 6 0x1f94017821520121ea4399878304e23c444128fb7054208ca4f3c9e705e225826f3c697218937860328f389b9b01945e382711e2137267a582711e29371e0e28790851b46f42e2806500be0a34702805f08c634bc70584651bfe25ac3878dc58c0a1bec6e1c185002e00341a0813692d7006c006855f0f3f16b4216428d88c602fc056828d0a55189623191ba85530a7c3ce428da37a171467b85f50bde02f405d806500c6018402f8055002e003425c828d05520ab47028dd91bde378c6f48dff037200f42338e1104e237d416280d91ec60d0415b8dcf099a17cc70481370526462c1d4808709d60d9c7f683d707b637e215bc2c5042a0a7c15b45f3815a003405042b78ea2025c21e873f0f1a092a156c05f1a5d0aa602f8d2f0bea3d8c6e28343017a02ec00b800d003204fc09b912302ce0d9c8598243055a0ea415b83d700c6018402f85f2851b46f425c85c519ee17d423180bb001a006426484d323823d8c1a0828d05521e7c12182ad07520504312479f802e003409b462580be02f405d806300c2059c1b383d70be737646f78de31b9e377c6f9896b1bf10aa62e291bd19ee12e426484d308c647041468f63068217d405e80bb015a005c00686250f3e05048e18309055204dc05e80bb00c6017c02a816706ce0f5c6e18def1bc638246e78de91bbe17cc6fc4dc380ca018c030805f1bae37b46f08dcb1bba37c46fb896b834a3ff22f9c2cf0be51e7e05e80ad07520c248e146259b86018c02f896a8be7021c2758624851b17d42f985ef23221e7c1468dc58686005c0068377026d1e7e02f879e9b87118c8e084d3099212e48de8cf70bea17cc2f7805f04da47148c8828d0f3f3d8c1f68df4851b0f64174828d075a0b02146cdc700be458c05e8019051a21346e18dc51bd200d43cf80969b8b018c02f82c5058637aa6e1c05f22c60194031806100aa372c6e28dcd1b8638c40dc84eb1fd9371e05e805f00320a4c1468de71b8e0a546e451c58b8a09b432584632382134c8de8cf700be005c00682711ec60d048e283a9026e470c46491c7053e37a2464c8c506fa0d9c46e88c923971b648e4d0131f6d471623191c1237a33dc7b184d3237a171467b827104da17cc23191c50682005c006837d026d47168e28660a38f017c6e74de7852e0a7c6f351c5868202f405d8017001a006409b83b106ce0aec1eb82910d2e1c1a8e1c05f1be9470600d800d0da210c28dfc017001a1b4c368813c9d5f3abc81151bd8c5226ea8d2c0bb015a4692736c8370f523eda731c06500c63bea5e3cf3508ee3cea2e2c0651cce20b423185c514522efe2368e6a8b8b118c416846908da17147368e6b00ca018c030805f0bde17d47328e5d1c8e395c0c5816d177e46a42b186c70d9619243818e6306b62f1a8ddc0bf015a14aa7f7c1a51fdd1716736881f0b8a39ac02f8061003600342fa8e651c8e395c0c5842d02da134c34a8e171c9e069442b4dfd8dc632fe35f8834905b017c6e846298bc2432c65f86288e8f119c6fe462988c602fc056805f0a5e382a312c03510590516363857c81fb005c006813881f70b1402a87470e9a278c38e8ff10c52189407d80fd04921afc0a288350dc622028dcc43d049546de1678790a36309c47894cbfa362432c23180bf015a018c65f852f1dfa09b4777802f042a09c478980d5058a46d403587890e623d247ff824aa36b018474b80bb015a059c0b682091dad46c68658463017e02b403291b10a5e3cd28d9c371027d46c623790cb08c602fc056852f1e8d46be3d4833aa35b16bc88651ab88c628a28d4c01b001a10c27f7c02b1fde02528d3c5df222e10c28d2c1850411468e0328e66a34305b47235197895219ca8a3c05f00ca3812865c51313a142e61f4820e933f08544f1494d9f8a1ba224dc40109351a5605d90b885a3018c02f8def00aa384c8a382d10d29247e86586e890ff106c3ec8732828b051c0a28ffa90fb0df443e894d123e0de41b4887e923f019402f8e0f08da3ce243fc0bb015a083c284919700ca018402f801b001a1c34376865b10fe3f048cf8dd91c0a378c232891f1bfe05241a484311bf23b2c3819147133d467e032806108da3a4c0b68ed090ff21dc289887e929b21f4284919706fa02ec056806100be005c006886906f20dcc1b4820f129a244473f8de3029205ac4b38e571d9604f28cbc06500be197c249487d86fa21f28a3c06500be384c3138e049e9301940308e971e6a0d243138f1f0e063d2243ec70d0dda0de405f80bb015a0194031806100be083c32f827104da196c2978e0b1d2e3bf479a8eef1dae3c4c0b6894d058a212c43e843d105143e67428de902da3ae27e0c06300c2017c6f78e8702da3b02765c06500c2345629e857c99ef017c7074cdf8cbe28a265fc0bf015a14bc7a24c9d817e02b47d98528923f247c0f7890e99371ea419c496b85d209d24a6c96b10d207bc4a64c3786923b2a610cf9f1029300e1e088f1874a0fda450c8a111e12ff62ef870897f7205c2f54bd780c601841e6832706b52f1e1a4885e977f21f4434843f10e128a605f80ad0a5d27960918fd893c70b1441749df9f7e0f7a4d2c6c70d9608ba4a4c291051e0c9c4a3c3a9073924b610a881985a2092a053c447014e092a3f7c03f01ba01f23edc0150036007c0128f550ac91db63ed87ee8447))) (q (q (ReplayFast.packedGroup 6 0x19476845fd838a46da2f9d011058a3faa1c7c0bd01760e3c1eb45c580d2451c0b7811300c2017c0c5887a89ab06a426a4529810a086c38e44d5819a025221cc0bb002e0e3c0cd436f803600342d5879e855b16bc29e8566828f11ac3a340fd853e025a07dc215049101a603484630036005c00680fb0b5a16ac2168147027e0dc409c40fb81f601a423180bf015a14a426880fd028f019402f8dd11cce11a473240fd80d2118c07d80bf015a14a437886f50df2327434a84d50b5e134425c8509028e16cc8a6806100be005c00691a501fa04fc0b3837506de0ab421c856d1bb211a47474439932a260c45289a712a243fc1c8c1eb0bd90ab6032805f1c0a3b4471e8eb301a63fba07dc069028e16cc0328017001a171407d91a5055a451c79a8ed108e6467c2f18f2510ee157c8d942ad8b6603ec8d282b50b6645340318061072211b477e8e971dae05b400091b081f7005c00686030b56061409c4069828e16cc8a6806300c2017c15685f30b8a01a48a384f1056a37d47058dd91bde036c162856d10a209b44088de91fe2085412483491bf2455c05d80ad0722061485c406980d201945e38e630b66018479a8f111d26139c162826d1dda03ec8d28ed10bc6214c41440fb817602b42fd85fd0e2e061410340698b664534031806109e20a34237846d1dfa3a5c789826d038e15b406a80011dde21440b38069042a46d44f185fb08721bac07d45f3855a051c2d98463017e02b403080550f2246ac314846908de277441786251c8e3a2c7478e9d0be6035413685f91d0a14ac73f802f0972134c0de82b71c3918962318147055a1e448d5862908d211bc41789dd0b6645343128e6f1e2e17cc00085f902da3b72312c1470c52118c1568791235611a4237882f13ba16cc8a680bb015a1894730800102ce05b42f782071cad213614f8e168c4b15b40e3846308d227742d9914d017e02b402a85f30a56268c25c8625217e0354000806902da09b47668eeb20d20adc71d482f8b66453405f80ad00c6018472e8e871df23c042f9856d0a5618944d14629828e46ac2d980651cce36cc314400189e201540e3856d10a2035416287eb200a1cc4000806a8f231e448d5482d80be34bc82f4791828e017c69785b3105a18a62f9905e8c4b09b426982c10d0a233a2f9c6f31b8617fa2f7c7170df60fbc2ff42ad80be0ab46e882ad234611bc1388e6e8b8b019441682f3977e399a156c147055a0bcc37985b308c602fc0568dc320950ab615682f2856b0a3415a42ad828e0ab423180bf015a1c3c29743ed9e4a11d479d42ad8b66118c05f80ad00ca1bec8df91c1030a0ab42ff852f07d911e6234846f1e5d0fb61f6846d08d23ca21f6cdb108e6369a1c8c5b3229a018402f8de31c1637642f1856d13290bce1748271056a0a346e642b580ca017c7c38e10851b11b42378f46828f118c31485c5237a0a3423c846d08d20bcc0a3846308da11a417989dd08de1c3c37d8dc3017a02ec056806107da09a41388ef31dba3a7401780d302da06e403587370efe07d418483a9056a050472281a51d690d061388f2e85e725ac79685ef1e51051e14684790b8a46f43878dc5028e370c30241478b8a46f414684791b8a11a438780bd0176018c0308dc30bfe051c7668e8f1df242fc069816d037220941628791068e3c6c1f283d70e060e3c1c68f311d623c1427986270106086c41741478b8a46f4146870f08f237146e185ff08de02f405d806300c2051c76e8f011d3a3c5c069816d037220941628791068e3c841f283d70b921c0c1c68f611e9a3c247a184f305e5051e2e291bd051a11e46e28dc308de018c0308017001a051c73f8e8b1d0e0d0413682c51d0a0e442f98e1d053e232409b439180c2018c743821501a602ec02a8017001a0ea40a081371cee059c04181b720121cc47ff91b90fd5051e2e2828d1b8618a423180bb003600340a38ec7068209b4069816d03723b9c80487310e6e1e543bf81f503f20f641c883a902823ab421781a509a638da1c8c0631dea17cc1d88e370702069475683911e060b2c89c41478b8a0a346e1862900c603540a38ec11f8209b40dc8ee1005e01ac39b877f03ea07e41ec83db1dee18941d4838f0be63aa40d28e328c4b02f405d806302820f5c75483471089051e14684790c4a12e4264884d09a60a4c6f08147010e38fa426c28d08f217cc4268deb8d0a2742426c463017e02b4426852b1bc30b1425c84c9028e38ac71f826d09d620a47174147858a035402a802b012e1cfc39a878d00d605b41368eb9042a0adc0a382489b8b118c234905f13bb47046d544798b8a46f4146870f08f201942318f351b6611cc792896b1b8911e68de828d1bc21c3c032806300c217bc2fa8e931df63b446d980d302da06e423c8f3b0df637ac78882c50f223c7438186471e7a188435489dc9bd701941f682691dda00bc03280631df602f4056806b0e661e0c1848215052608d23f2c2cb201d11e6146806100ca3a4c8de8de10bea3b440b680d30c5211e4792803100d601840328e930bea3b440dc816d01a6018c77d80bf017a02ec056805500361cc439b877f03ea07e41388f11058a0f6c78e87030b9242ec79e8eb321ae06947998e3d099a12c223cc64b00c2019474991bd051a37842fa8ed102da034c0318efb0a12105c13684791dda) (ReplayFast.packedGroup 6 0x171470e80cb02261e4474a840109d6021c016805502ce404439887eb038e070c88b86951ced17ce030805f1bb10936826873e838f01547ff824b0c3a10fc12688510e320dc408c81c68b7f16bc2b345998a6e154a1f8c78b04950fbe39486e88683160c2ef42d18b32067215ac1b901b24012126c983087e263a0e3c8f5087e240a000c06901ea025403182d108da05ac00082b51dfa09c478980d520220b1439887531ffe09b47778789042a092c1f88f491e8900061f7806905a205ac04a80f50226018402f80010316071c2df824d0b9a21c2126c06905a205ac04a805f02260184000818b109611bc234806300aa10ec1268ef906823b3485f80d3037217ca126c095087610fc1f7806901ea0b440b5805f02260184000818b038e16fc425846308d22774237806300aa17147b187a51c563b7476080cb04e23b1c80882c50e623ffc3f5814b04991e9602f811300c2062c0b5875d0d2a445c3d28861074e22823d2c0bb002e0e040cd475d80be044c030818b10ae1d1e0d481a31c45189602f811300c2062c05d8017221646440cd886110ae228488b8873032245fa2dfc463012a11a403481131e5a1e442e285be838f16cc2b6914d10e100060e383ef0bea453403482d102d60254237846900c63be47968341000242fa0e3c06902260fbc2fa85e108c60254168816b01ea1e442e285bf038e13c42b683f10eba203c2e145bf812a11bc034802d00c63d2c77f8e431e823724040840120221cc48b5826d1de10fbe03482d102d602542df86250b6615b48a683ef10e1189604a85bf0c4a0b44034816b08da03d4089806300c2017c43e8881031607842f5881b0fa646ac15a8efd06ee25841388f1320221cc43a990af07bd18964df862510f916fe23180bf015a14bc2df46258b6615b48a689948b7f0b4404a846d08d2118c79485bf1d9646a22dfc09505a211b42348f2900d2044c23180bf0176006c00685bf0ada469c7a245bf80d20b440b5809508de11b4089806100be265443886e9031620fc0f088170bd913961ef843987661c221f7c37d134d0b4603480f5012a044c231806100be0fbc1688de3031606e421c84e5087613ac7058871029e382476587550f2221b439e8dff083200ec43584d5099a373a21cc3ef00be01a4089806105a2062c4258de3012a118c2df84391c22119c6ff85c51b9e06a442b45bf80be01a40898061031602542318e0b08ca432c6ff887706de1c3c30244398372018c02f8def01ea02fc056805504e237d416280d9015240143bf856d19ee14bc05e80bb015a017c2f081f5034642ec6ef42d187de0254034805f0b7e0ad4705846509ca37fc41482d1105e18940e284391bf1189607a805f00aa1e9404080871b9e382426786248873118c02f80950b7e382c2328dff0e8e0dbc0df8ddf087220b2168c46300be02542df8e0b08ca37fc3a3836f09ca018c6f780bd017602b41a48df90e1e17ec38190bb1bbe020c41981bf05a237d2419c0950b7e09c415a42d180be384c06d86ab05a11d1e04a85bf00d203d41f7805f1c1613943a382109053018c02f8def058a20a2417c05f01b620a61388df48e8f018c02f8def00aa0fcc1f48df51bf20b1406d8349038a1e944258365109d16fe1f7809500d2118c05f80ad0b7e14ba375c3e30bda205c3e845bf81ea02ec056805f002e00342f085f5229a383c0e384f10ada0fc43ae880f114a16fc2c1819d1bbe069c2c38dcf1c12133405143ef80be025403480bb015a059c0b48de307de37fc2328e0b040e044c3a385f70ad21baa3a3c0bb015a08221f7c05f00d205a46f18167017602b41f782088bf31b2c1ad43ef88c601a402f81691bc634bc1b785f907ea0fbc37d45f980be01a40b381691bc602ec05682068b8b02fc056905687e3071c2b6814e812b17148a3806507e2025478845bd8e6601aa04ac4630b7a1714034914700ca0354414816b012a17e473182c520221cc439c8fff0e4a09b477682150496187405d80ad001a028414982f507b2081c1be86608bf30194056800d0e8e028a04ac8290226118c0328095178e1e440b580d50176019403180551df617e479982c520220fa43989081105e3ce23c8c01b001a13247b0842da22e10b204ac82902d60354016846300ca398c80887310e661d4c39e826d1c7a006c0068095097210ba04ac0650032025404b81a701fa0a4c14b87911d4e3e5c771482f838e4592414c06500c23a4a408c29f042a0b14419881107b21cfc3c2878d22c20924199834706fd204614f8092829b071c0a6479180ca01847418ee901ea42ba2dec5c5228e01a403285bd0f211d9e17883e28dd7080c1b688a08b7b46ac2fa85f700ca36cc2f785bc8bf30354032806300c23a4c77d8f1d058a371a2dec3f100ca118c05e80bb00c6018402a90c101aa36cc7498efb02d603d480882c50e621d4c3b390af1e3a28a42fc85f508723ce475981c3010640043f5814f068e16f41eb8381032d0fc61f882710dd51e7e3cf847308ea3cda3cfcf2308ee3c9a3c8cf2508e63cd21f8c27107e61e4417481e100ca118c05e80bb015a2f1c408820702ce0fc41d483670f3d204605f80ad10751e7e032806300c23a4c71e8f0b1df6032c2fe479180ca18941388747978e134c1f646eb88c601948e08db50c5311d46d34625815a003405145c58b8a)) (q (ReplayFast.packedGroup 6 0x47de0f783e29f871b647e185989ffb055c1ad4cbf8daa181c65f8ffca3eb0c3436c834aa3e733a429b8cb499cb19f467251f1800221a28f7d1e7073547b61ce839f011a479a8f5c08b011a0e7a8f4c0b30bbd479e196832f004d3e961cf808d1f4942ee85d84dca3cb0b4c1474fa58e220f047d2839f23c70b7c38351e1818a177a8efc39b177e1b325b1c71107821c225b0cb610d022d8a8eec6450c86476e2828458a3b30c9c1e6839ca3af0c9c1e6839aa3ab1f341f1511d8b4e44723ffc7a90ffd2d8668b868516c120064008806a3a71c3438251d19a1e194c63b4b599a1e1a145ac4fdf9fbe0cea8e7c1eb0bcd2c9e5938e5f1421473630a86cca38f011c07080a0a2af0c9c8ab8101074147161d0839d05ba0a3a8e1c3271be13d260f58f48a3831b241cd51bf9f8a1b9a8dec04f085d3f263bc8fc8a37703644cf51b98b4e14fc8dbc051009a159a8dac327074544e689c86e2a363048c2aa51af80a210c28d5c30d10623f728d4c1231fd5469e010828ea2af0c9c1d09157033946963608640923b24742ac4b6b8daa2daa7edc3b31fb5212e59f884b0d022cfa8d1c0c1040d40868108f56a33f02440d9518f831a06b28c1c30d066d1e4e2088792a2ff14040634c95a2fe2d643438c94a2ff19fc3408b3ca2fb04947f551698092028a86fc2e905713fae8c48fea87c31dec3e981eb07523e141cd818d0766437c1f0809105d20af28b1c67f1931458607180a28827104c30d515f879a1c228abc32707960e6a8a6c39b03aa0672810c30d2041452687890eb1345451e33e89d29e833d0486c513f8b5e132427a85610a8214fc25b5139906e201464850d789ea14ba865d02306720c345de50bf83d642f60f38a629e470eb47914fad9f5a1b9a7efcfdf0dd142ee25b84f509bd3aa67548ac6a16707ac50045318bce14c43715049811e15842b1840520911c561d68714a157040409b5099a15617fa15bc0cf056d42060f585130bd93ab67568d10a0d307ac832c3b5229d416e386870892eb00044ba50578046005409e504d87660d2a825c521018d40d63679148a067151c0135027a06a1b9a808c1232049403e1e6870aa0131c443824dfd8c0e1b546fe5005845241ba800c50105be0a4401284b6998719f46614ffd8c9a463a7f8c6c70af13fbe0d183de9fdb074c083819c9fd71b9c5d7c8370f521fd45d74fe790721ba27e9c18d1d1d3f060f581b29f5b46bc41b4f63824a3d8a7cdcf710d993e5e013832f105315243664819905220627cac54902b216027c6c125024627ca7b1c1eb1ec53e1e0928f639f6e3d7e89383e29e9b036c28b4f4987c6409c3724ef78a6a3bda7a2c11d20493d067d690f09de314d47784f3d8cfa30ca38ac6cf0e293ce62f685310dd13cc641f8841102e1f4c796c5ed0d620f8a793c43f0c553c8e18082c09e17147c2fd4ef7824a3bc636b8fe69dd319f466c4ee38a42109426f4e6d9cda3d5a770c30d024a45c2760c1cb018d3ace7cf8fb693f7048c09289fa9d6300044774ead8cfa344a754c1e914753a9e000889a92cb00044b24e8f83d606b2741c07b031539967098b10844b089416d82909cc704940f58e569c8702c405782910042066a71fc101027d38ee33e8c629c6308f41604e2386060b02709c67d1615383e33e8d009c1319f465d4baf9fa615524e4c9c90cfa27424b5cbaf0cfa2ec2001c2c70005171628085c48eb30b3c3ac483b8d9225aa416c6d7107514a6284882c81fb00d407e447980b614a20a3c46f028d0fb623c83ec9bef16a48c14df18da246326f6c02f22c137860e8913e9b9b0b5c8af4dc98e1e45f2094c16f0251209e015882685a3075c16844d5806613526e3c5ad20b505e60e681789b8b03548b14dc383a24202411c0cb104536c61d28f8c93071c444c1497f864225fa6d3c70d0dd932760eb90b2978f011c8324bbf8cda3e6a514c70d0e0d278e16d8f5e93bb012412149bf9282268e041808521c9265628382df018d263e18083f68e571cac7ad498387861c1a4bfc3a7073525ae1ce83a307523e6a4a8d02d213124f60b7802d2065233e19083a70739232614a905290ef140416f866f0d4921ce2a285d50af121c62ea912090d71c3c3844857809a04fa429c64d185d21463268d08909f213c428868319292146687884f8cfa25fa425c685198120ee29a85728e8f1d1c49e8ea4906716ac2b1482f8c9e194c686482d88da1e7a414c28d1f0d20661468e1090232e24635812515a50a361468bc68fd731ec8ac8c748f4b085416782488f23037485e417b808203fc0bd81388ebb14fc2ce472983ae050234ac6cd0812189630a80268be7100c83545ef8c661d0a2e2c66f22d10e3e1128f9486df185c2538672838f0a1415c41c38f061e2a04ac04b014101a6104918b040d01563138818800301842318095000217cc2368e97145201840318001012a01a42f98e8708c6017c2368e9708d23a3c2378e9d04e23a2c2e28e1d0196358c016811306de015474d85f50e1e3d8c0c58e7f04da06a40b790331d0a18943ae8e8d10220da41c7405588c601842f984691d1e017c2368e970b8a38740898055031639fc0d4816f10ad015623185f300c211a4747836f1ac616cc2f780bb015a081c03080630be63a1c2378e9d08d23a3c1368e85042a16cc8a6846308da3a5c1388e8b058a) (ReplayFast.packedGroup 6 0x23416d80c683e713ac2008444832b03dc0db819483e3038c27a84cd01460054258413da5521f32093c5a70eb901b68fd85e6800b266c0f8800510fa1c346d385b30e1201b443e8001137620942f181270292197c434412780c2337c74b406d817602b485c400583e223f418686df000200144ba886924f6226a002c1f1202e07c41a38001015a018c030805f001a3764743837f07b2001413682711d0a3a2c01782c501aa01bc39c872505ea0a4c14f80a11c3900160f8834700c20dfc38880631d0e017c6ec80651d2623f418689bb1d3a01b43848e9b07660f9c2dd8e8b23022154002406d80ca017c249850903e20d1c030837f07b2376447e830d0dbe00044dd80bf0176005c00685b30bbe219409e81f31c8e4604440886d237e049c09281bb00d922068d08f5b03c22fec41f48658a7e4a8a430c9632045217e1d991fa90bb035403743f58b66179a0f8c9bb017602b40f885b310fa0fd4107887b00c2017c932837f17ae23f442e8961129607bc8118fd50f5921767ad885d107e205c903893287eb07c42d9887d13760d8c42f892f1eb620fc40b8803111507c60f8887b137602ec056886107ea238439688eb041e07bc412486190c22d8c396890a90c302ec056806100be005c006820f026e4682412c06500c221821fac9bb017602b4032806100be0fd4412820f24ca21744b081ef10c339fc2b68ed090bb1b5c757482580c2017c388872d0e1224bc1f486d724ca3aba1fad05b07660fd41bc8369121d0fd618789bb017602b4030805f07b2449c107922e83e326ec05d80ad10fa0fd4440885d10be3d6c3968bd7106e2104107886510c21ea43e981f1203e018c0308cf71dfe3a6c76d88250f120edc1ee43f5817602b40308cf71d3605b476d820f07ea0fa438452b58c2243a2959cfa103594ac61da8992a55f018402f818a8bd70194030857f123107c642087d3107e205c0f885eb01b60f8a316c2470c590156279821500a94ab624b8672a55719bc25952a98f76264a953c19120554a960928fb6a02f052443d49a7861a49ea4c9c30f070d07ce4d3899300c2005c0068881027a05240918e4680db034c0f9901700d93cae2348f2aa54702fc056806500be1edc2968492a54316bc2b0529f80ca01842be529d80ca01842a285d50b014a6e0b581691bc94a6618786bea3ab08440c551738cba191289ec5a70df5439e89e806ea00345cc3714f5f862a0ed41a54f0b8752439a6f0c5ad1e15053e0b4814e8fc719bc80041c78752071a07ec0cf01f9189e06f8de082f303fc0bc43578b560d5a15bc05d056d015631387e300a9053e0dc814e854b3d7c81142a385460a948ea42fd860a0bf406352978b561812309c61308b14a560f38faea527010403e52918cb61bb2947c6a30e0d095e12b8642a51b0494811528b875e1bea7eec6d71fb94a260e782e50bf64a1e076901ca50b3f94941cfa120454a0638382df23c60e7c086819ca4ff081468b50f5a1ea1b9293ec30f24f7046c7d344a18942166a892c70f22493ebe29b811d0aaa3ebc7f2516385b2456a68bc3c7078a031a64fd1631a2e1a0c64f52798cea278c324525b8112023c26e43ed87da37fc92d8e10a4ef05642be925f0af549d612e835aa4e709648ee40a581ba0292001c0cf000549c6130835aa4df094411747698ed21cca936c547082949ae2848f4ea4cf0a541ee4f03811602341d04ee7811e499a772c1dd073938d671a8f031c6e0a6c7734e359dca0a5414f8e349dcb38bc14b8ee485a70b4c16c867483a7074c0af526983a6041c0ae5267880a009a8d0d2651cae46846e8414f81ea053a932d2651bb205bc73f526582d205ac6f1526385ba0a42930c41109611eae3d583368b0b1eec4188585070d497e281845aa4bb3b747088f171d3a2094780525b88ce381292cd2510d99088e2018222a4af042c366525586460c940135251865249427bec04b1ef9494e061845aa4a30cac01343839e123c841c18eb4a49f152419586cca49b056c2c04103820604143664bbb861e0c345dd524b821215f2924c50d08323ca2923c18d072a47ec2c64f77801a006c02f80650866124224fcf6f219a127c7bb52458afa42242bc4bc5978a28f40a48c4ea217100c22e4f278e2e442a625c5370a6a312a345c68b1e4d490e1e0908c9f1f3e3c77548018a722002920c7130cb1478e1e791e3073548fe291851b018d48f6363854123b948ee36686258c261892900c615240148e62108566a46f08e411f8026a46b151c89a523389c63fea918c5db0e0946ae36c91aaa45f07bc6f1816b1cfd200636f8800a45b237c2ab5209a4121e9a400c1491002162a3ffc3390ffe15c2915c30d02460ce2914c2f123ed2d665ac867d0d022d6a913c2df1451449e7e39127067148963d4875ea447141c384522188921052400c8010ae11e4e2808793096d412e28c904aa43f197c6d3521d8cbe1bb290dcbd3149a052465152198b6a179a90bc30d126d437636b90dca42b10fc79d52138a0e177a908c10b02c1483e061852ca41b151c2258414a417151c36652099f56162a903c1ef0bcd3e661d9905a85df14e42da8f9885d7097432240a985de0bac0544fa587823e92902c12313d1480e2298492a403094c32251e5843e47923ebc7190fae106a8ffc4530c8147f62c591fb8b661c228fcc4530c89)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3a4d7c6d7135e210c66349b38dd205c43b1883e9363151c22a857c8fc70aec16086f907521f8c26d49af9362339c4d789b319c926d626f84db080a12da4d9c9b30b5a19f43418c8a93671c3c35086a30dae1b6433e89b51366332c5f485cd211a0f5466680c6936326bc36a8cf30cfa339a4d7c6d70daa1b6434b869f0d3a26c467a8be719c626bc66485cd0e1e42341ea80c722fe1a0c64485ad0bf545fe36a85230d063222673c4b519cd2e460118015026d2b9e573811d02462a72573cae702362e5254bca9715ba046c5c84a97823a048c54b4bb5811e018c171917e96272c4c08d8bb4a6e7147c7b453718d063e229b7c46508e638129b6c6110cc14dae2d4928b8da64a2a7eec4232585337e1868cdf1fb94da61428678a6cf12a433c4241848204d41a253658de2135c26e936381c602828aec10103390b96172915ca28b0ff48a2536189464312485c32112154d7e2018458a6bb18843f2535b85864d1a3c3c7870e714d6631986609f0b100c7c2512f88de44ba80ec0ef20394d5e804912884930d2412453558522251c147463d8c7a1b3280ec2d920394d4e00a807ca6a30d243d2534f84560a429a6c6110cde190a208c67508214d2e282846082cb07640b24f4d85c6141435246ab8d563d3292bc10924ad44ee204913aa693076c0af4009801209229a3c29505ed4d1627f8410a68744244c941f7a0a60f6c0dd81f69f0b12042f7446588ca37fc2368f2888cb11942348e0a9633291456b8c8718fe310494a8c0a94ff14f42bd4a7987523e12505cc49159e04945c34a07940e282c53f812314f1282e08d811d1631281e50589eb024a281a9a0c047027d4c2e02586d1080a4c2a3acc2150eb10b361668516a603012c9804f859f0a07541cd533fa4c212c488d86cca67b07ec2ff4ec383ae164c0cf4c379d0230dc761533b821a066a700c46d08ca380299cc1eb1fc942c6858818aa583023c046808b073e0e8c37c86cb0b41243e999890f13aa19344e34fa99eae3ea47a947b3811202343d947478e8e4b0299bc08f0112136a99ac089011a1bcc15f5333a0f222123a0c08f011a1d02998c6c90c81243e48789da8f3f192c237879ea65f023404583271f0946d6046808b079a46d2996c08f011a19e2995c6f10dd9223e044808d1c2a0eb44475327811a022c9935329811a022c1d4839ea64f0e941cf5115811a022c1d39114a5c3184497045a38a8a168a88dc02500460cc2868c0230a96434488d859aa64b0ea415582d70742075406351ed875247b414091eea3db009c0cc91eca6470a141d481c726430afc07080a2a63f0e64366531d875e08ec15c531b8baa1c1298cc65d1ef14c5e1728674a05f40bc411404381ca010a98ac4a30ce54c4e5d6864d1761087610a821d066d404e36c901323054aa626680e325514c4610a930f858a092a986cc8f0d063402985c4cf08654c2626990cea60f1b3c3698bb3024a2c3297ad2f517314c163418c82a6071b6487a53018da2212297fc6cf0da232f297ec64d14e14bee5748123153d4bde36892f725f3193465b52f78da232ea94fc6c3253d4bd60928aeca5e71bd4377852525e3080430252ef8c2219d2976c1d116c5477e1cc8c9d23bd4bae30886970ce9437e1da8f5307ba09dc86f52e983ba177a208c4110b2a12da973c103004d1ca686887290b354b9630892e4a5c7114c97152e588a61a5c971c65d0c814b8634b8640a5bf196c6d350638026418a96ec0e504114b6e089910ca2c7141c8b152d98bba1c2296bc50709fe4312772c1d71dc94b5634b8642a5a7494434a468b8a8a4982327c64f0d15375e02b8dd6a27b0c4419c4dd780b201746eb4f938a7a1db60ab857c89ab1b4489e40938dae16d47c94033835200cc06680930d0e135224ec5a5033902961fe849d0eda106a01fc03f01494b4629e910d0ac2013c84551038a7a440a967c81f0b564b36027856085a30a141cf839b0d9204341688678a59713340239118a50f023416f928690ff00c41fe84bf10fe032e065806ea447488c35252c985be0a42963c4f708bd1f2e7a983b50f954b163888d170e114b0e2d78568999b33342fd52c19c2e393c0d28e56849b00d414f824d01f907de0fb87a38efe1e8a95fce8b02da37d295ec021026d4aee0818136a57307541cb90a682a313fc0a852b78b0606726efcddf02da39da954c4f50a5539ce0dd8e72a54711fc2f9508b81fe422a59dc6851675492e05780c30a5548be40f87170b5617fc0c5856306ca076c0858164a02f004480b51fb862a0e1a88dc1d7033542e60ed816287e30b2c1f85017804610ba7eac02500460cc42044aff899214aa564c65f0fdd27fe57f89ff03de2b220e9c7130c09041e08381d2958b058c0b080af002201f251cc4fd081611824fbca3903de07ac4fb4a39947207a4562462f8c9a18ba23cc05900b60d3a1f8c47907e13e6633287989dff12a48684edb8b4a17242ce4e9b82fa391e07f816099ef07640b14cdf8246326a5fdc5a710e12f5e3958f9092c3492c366493380a2090a487c64b1b4d242e1d3834491d7044c41948e182661592440c7050baa21a627f84b090cb1b2c2bd48558b5e137a3aec5490af9072e1d2839f07ee072c94347458c7e12422f1c4cd223516ee38986ec888b16cc7cc83de87cf072c0cd801721a90f6602b874485b7) (ReplayFast.packedGroup 6 0x86c095855107521b841d793b484371be41d4812b0226086c8868ab084371be41d683a9075e04ac0fa811325f61bcc8868c1303d60d1c7ab914f107e0ecc40b92d9239e16cc8b041f582262ab45b68125221a2ffa095c3af075a04ac0fa821b024a2e1210dc3ad158d07d61d6812b02261be48868c4682d31be496d412b862a1b642b58293076a07d47ab914f230220dc41a884102d203d40a787bb100a1ec43e987550eb63d4c8fd834b07ba1e5c7f98725010a068c34982cb0436036415a827b0932162433e8537268e408409547578d5e0bda0fac56b076a0c547ab914f230220dc4208169037a03d40a787bb0fa61d5c7a991fb07ba1df404282c303461a4c06c82b50b6e07d297dc3a9075a1be437992fb27f14fee28084b0a7b72df49ed8abea7f317343848dc927ef073c8b053f581120aea97dc36725f54fce0c88caf024a2e929f8c01d026d4fbe0118015027d4fb60ac8110a7d71a0c60553e98df21bdc0728068a7c3493c6f8813727c249429f3cc4127cb1a0c63153e3a4be05129f0c4031f254f360c88125279948260c8920920452ede5db92a516d94f7e04f842526e54f767b292610af931266248b8718ae282c7f153db824a306a9eccb65154204945dc47a3846e08f40134003834e000a0fcc0d905ea1e8c0fc4e8d838206fc7464a97952e29240928a1898334f6460c8a14a7b3046c08e8b70a7af14f489144e3898e138c3a853d58322046c94181aca7a7333410385fea5f70eb437c86f30b9a33342ff82072567073c96c50fb87be1f343e787a9107243ea7fec0df040d3f8e7f189e8972f408c0f392b29443288497d811d02362e5a510ca53140a04945104b138222189253bc2271ff903365898a76812f033404b50c9a192025a890c0d30bf93a061da91fa8c731be437985d510e21c2431c91209cb3396494d8e80a7a34cec7d1819aa79f0d442be53bf974e2a640f58b84a7731bdc31e835aa16b19f49dc46398a8a1be437b86f30baa4c6c4388709277e0f4c2cd8501216a19ac31c8580a79b4a0c9c853cb824a27ca9e4c7ad0ec6205c0bb84770bd94f1e0f781e71569306660c8ab1024627c260cc125023628ba55ecabd1831305e60b896a957b2af40928b7a982f2aec0928c169d673acc3ba448b8a8a175424553c5982a4a9455b46398c721a92580cb0114e14f0e04f8136a24307548b04b018cfa29ba568d2d10af929a672182ba947b28f462d8b0103ce299a51fca69147e07ac5014ac193ea2b040f78ad08917122c89053c19692166a9dfc5450baa21c438486cd03aa4cea9decac7024a311a9ddcb0b176232ec8be8d12a76f17549db53b9961225ac688917d19714ede2a286f907521bdc89090b51eda219436653b596ee305455b917d18694d3e36286cb269d452e2ed914aa7331b24365822b044a4b24321537ba6ee1682086c10d034143460968131004d3806076939884930b3c124446b88d63802252c4a521a10b461d482d080e70354039508f83a2423a917c203245d000e0e08002893713ac24d517f80be45fa4d7c5e1135d3d3631f8f4c84830ebc12052398b5e48e296ac61125a94bfe97b92fe819700ac06545e389ea178a0cac1a303290b6e03182da930316b44c0536f8e1e4dea967c53d259d4c260719308a50316ac2b451cd879e4a024e6c0d5139945be2d6916e9f4b0e947d24ee3865247324c0c7171301026e04d8ee2a1c7100c20685668be73de42f984daa167037c8674fd1809a3f42857c1370276013c88e40098eae1e3400490ae9e4b012c20284cf085d2bfe27a8afe8553033c15442df85be19bc871446588ca4dbc7924acb8b561c4c2fd4a3d947a07a40f78aca947b42cc51e53b383d61baa9d8c5af21ed36c61da93a68b2f1b2c5b185971b614ebe30587d6936705244d953ad8b523e0a7e2cfc51eb54eae2818fb4a75304c42138564a74f0c544dc53a5883e15829d1c5ad20bd4e8608e9000a73f16b487b539d8b5617ea9cdc3b523f6068c8a7539989f60b929cbc11d1de14e561e98706a727027424f536fa6de3cd29c8c12503591d263c5878d0e7a1e8407e86830e9144a625486f10cf219dc36386fd0b35429e2ec90a70b3e0754385467b8cf6429e37887048cf7167c2cd90a70d8e2d8c807870b225219ea9c7c6110c2a0a42394c4a90e52153409c804f008e37da9c6c57d01fe4912439c87326363e1488e4cf3829233ca9c5c28b045d0b86170825a87e3086c1f850eb8322079c1da8fe521d647ea7dfcfbf06954e261d991faa70f17542a29104a70b016402b8174989331241b58a36a3bb00948ee53838a6a1b5c800538182da373a561c11b02462b0a9bfcb910c363e740098136a6fb14fc25487290acd4dee2e793798d421c128aac57b0af205648aa5377833606840eb859aa28b13bc8a25057809e415c2185375a05a1162969c013004204e28d1c0b1234548960279072a3231c5c8c8517f81ca46128b0d0310e11410627a84b083e711a482081f29feb015c1628ff4a06704148194cf5808e4582051c047014533ce08d8171244a3eda417c6d324aa1b320c9c679057e14040c947eb8fd620bc67986511a1533ce4178d1299cf0a141d482be99c70ed40f3930299970ebc92a8344999310a42df4c8b83ce046c1524c898a7a44347c98561026204b422a92d297d326bc6704be783ce)) (q (ReplayFast.packedGroup 6 0x1c9db834b00da04ac0f582a500da4edc97d8007069605a444a812b0d6b4a0c99c412b93762704674819104522fc409586b484533edc1148e80912b05a497d8007276e0d2c03683a9112a30b46138c1b11d21f3445a48e98fea27a245ac1eb07521bcc1ef83b30e0e30f434b867d1875225637990230f4e1eb47d590150ef21ee40c88ce903d60a9681187a90f9a1eb440b86f3054a0f7c1d9870919f616cc35885e88f73264c74783b319d247cc8fe4169a5f6001c9db834b00da0ebc1d486f90de6044c092876103d605a49ed93f3027a0ecc3838cc50d2e330a3b0d10d19691ad681187ad0ef242f47f245b9a5a215ea263c3b50f723a0215ac30f149232a45e783b5224d01b600393b70de601b49488afa80db001c586836900d904ae37c86f7191101b637983ad07520ebc97d800700da04ac15a84c7153e2a3c54689ed0cb20ed40f78a9307be1f4440b85ed0a262a72263c6f3075a0ea497d800702560ad437c806d06962afc5558a05061e0ed490b912725b62ba21a5c6f325210ad69488b048257001c1be8b0c80db4a445674007869601b415a80070256131c48f43f58a7a0fd2263c653075a318a260c4032296116a1fac5611f2603e4881434b8de64edc09582b5000e0d2c1fa90230f4e40547d5830f1d5e1ad45f481911e720e1a1fad0230f521f343d688170b710d2e15a812b000e408c3d7884100da0d2c374406d856a001c09592fb075e0eb437c86f70de601b43b090230f5a205c263889511d2130484b910d1d96109c29e8aa7116a227409b89fd004207bc1fa9154913b3b2c83b841f084e04b47f9884e898314f481187a90f9a3a9c44e8aa3128a3f1c26089f4928b227475390230f5a205c1d987090b663abc2f386d51582322456a48e9a0461ea43e687ad102e1bcc2dcc1eb0b71225615a812b000e1d8481187ad0ef201b49db88e926722252474c12b056a3fac57048958de63fac81187a90f9a1eb440b8add03d63eec15283b30e1216cc2f486b119591d8603682b502560eb47f58c47056a04ac00390230f4e40549db83ad061e0ebc37c86f7212e443476584c717862b1c629895f059a064451d838707661d82263c30f22e113067c99103112a15842018ee324bd01b615a8007061e04ac97d93b70de62bf46388ce10322408c3d387ad1f5640543bc838703620ecc38485b30b16163429b84c1196241dc647400787524bec61484c700da04ac15a83a91fd6001c55844c780da0ea415a812b075a3fac5ff40f98806497a06bc1e902ee05c40d681b30bda035c01780f9098e4322036c3ad075201b460048958a7a44347c990d108061582036c3a925f60ad409586f90dee1bcc4748891112a14f403693c713e2443409681310ac2251441b87a906720c2c186923b1542440c7c9840924be3fcc50ad077109d251644888950dce3d5c36a8aa119122ae2036d0fb0766251419c806d0f59251635b86e700da20fa474c2b50256001e0f5800705530f8c81387cd019f1adc64d400783d643ec1d986f3019e001c19d8a150f59001e35781eb21f60b1c47486e70d6e0ce43d68779102e06b40d990e1239e17b40e084e7098e0aa4003824c91d320dc41f87730f52205c0d9913d0d2717b4263824c819f07ac87d82c707520a4c3748fdf106e20fc3b98817035a06cc8e785ed038200d406784e70d62131c4a2875089cb4fac61942b582564bec9db83af07520eb437c86f70de61df415a869316ea2db45b984e516e214f4886856103d623a41ef914f0fa22d9440b84bb220523a647488e507661d845b28f57107e28563848817097513960f589e921fe473c3fd85b30fa61392349d2fb075e1a4c5d348399f923f92349d3b7075e2e8437983ad075e04ac3be82b50d2607ac8c04761826214f47c993e108061b2453b90d08d2706447f287750ee21dec3bc87f7202a206c3e889e90b722dfc2f385b322062d9c9c48708856b1df497d93b7075e0eb409583a90de60ad450a8a191436285c0c881eb1d1e1dec3bc881b0fa216e61ef83b30e1212ee2d991ce856b1df41d783ad25f60ea437984bb16ea2db49e382b50f9e20541ef885f10050ad61d492fb075e12ec1d68b6d278e4edc5b9812b10721d843fb86e702e227a415a86d502862dc47298b7889771df497d93b7075e0eb409586f309762e0c5cf81e703223f943ba87710ef220e47d587d107be0f8c1d987090b66162c35a86e50d5e2ea225dc77d025607a416693b7075e0eb45c086930efa12ec9d986af174512ee1d793b70d5a2e8a166c1e903223f943ba87710ef620e43b08fab202a206c37386e9270a05dc40185ed0d6a1adc356847701ae16e42db858f070e0e2c04384bb0599043e0878e4aa3030ebc1d68b848efb0ebc54c410f8342043c0119180825705a409583af233504ae1b383af0efa04ac5b45181821a067c7f680c303ae49340ea93b908b53fce92880270c3237c279cc85f0b1532062a893bc96f738e4374477d8efa044c09586f9221a04945e9877d02261be48868b6f86ce46723cbcc8119811df637c8113221a1df457044e390261f340f784e31f8d1df6091812b154e0d9c4fe475ba16a4eea349c6e9107e205c379878f09c7217c2f3406d902e01b2068c0d109c504f609e83de8697194c58542b587520ebc97d8b75151e2dbc0f58b7b0437144c3298f388257) (ReplayFast.packedGroup 6 0x1544032806100be005c006837d13c20dc432e8f77027e124c28f91d484230844032805f0bd624641be892f1256209443e8492904b24ac36b864b0dca209443ec51f1225209641b87f500ca017c24784171f22245421189128bd708442b58a2e842317ac10889bb12b6222c0f5837d125e20947e245eb8422256c4dd806100be24642f585b3031621f4089892f1d96245487f91cf111528be5178918946b3f84186892292271a0c4894a2f8b9a17aa516c0d301aa409a515c00112dd288e6ea84691cf9272603192d51391287e14583a0943714fc7ac4a1996b61a1c64b446b88d638347958f368a530b749a7446b8a5211ac7034a17a3a23442505c08b1d81044636186c50221281637786f50bf5280e27e868b1ef127ee01b82c093f302040438e2093eb1b342cac59509fe49824f6c3a9073527067aa8566936b19f46884995a1a215924c9c5391889251646f85de926f1c3c94749318d9a15342a5802691d31b1c58948df8e1e1c1a44ecadb1621225630281d10bf52036387886b251217fa3b4c7b70846147c6f085412126123a280d3690a0243a2004c34920a60b1c00487a0832b06543b4806a838318641418674837f07040df81b9038a3a820e0c80d036e070473c480d9ce639c2404c3a9050a0af23fbc19d07451f3e28092aa8f7302344ca439583aa0e5499d452f815e030c29747b58c2e18648684157a7ba21a40ab8617101219d41c9933e8f5738e437147618da241ea397c3c1074a0e6a36ed3e31ed91ad602c805b1d111aae02f804125cd170e2a2857a8b732b9c5018125143d161627486aa8aaf1c1c8b1870889db4cec08680bb0b52129492a406b805a034c0b7806a898f03bc297409589b6025426b443999321a1c5ae434b8de61a5c947923f0696031a1fac231203d0ad6141861924dd091e141822e82a70f4c947412ba6ea192208fd1230ad24404087c543026d035e1958152812f0a0c30c822e80db19f417b4037800e00dc58692fb000e4edc01b80d7025601b41d4810f185a1be408f8cb5012e044c3b0409799d206444e0822920462fc43d687791fca079c04b8a6a823f33a40c886f30aa2049494687a70f5a3eac80a87790f71043e9db8037000e33c408f8191021d047e095811f024a035c0f58007276e00dc1d493910eea3e7c3fb89e9251a309a08fc0d703d6001c9db803702560ea408f8caf183606440fa83a9000e00dc52980d718360d9c2638bd8823f035c00393b7006e04ac37c810f023e44340898cf1032208a45fc411f821e035c00393b7006e04ac37c8367023e29840b4d2db0d69047e379811b02d2408a087c3a9006e001c61a40978a7a0fd4886889d0ac100de06b812b00da4bec9db83af07520eb437c86f70de616e401b8097021e047a0f1cfbf07bd043e379837d041604ec087811b06d2078c0fa8bb902d23eda0fac11b0d69078e09d820b1cc5043e379837d243a07ac0f181f5024a091c5168a230322043a123c53703d615543fd87f50ef6204c99c85ed0a2628d20fac37d1499078e0f5830d03c622d451741e38a6e0494498411f812e00dc37986f70df20ea41d7806d0b72035c095829306fa078c4fe830d03de24dc5718ab10dba0ed42718fc7224e1eac3dd87cf0fa2047c7a987b5102e3d7c2f382471f3216120f1cae113fa24dc18783691541025e06b8037276e1bcc37b86f907520ebc03685b90256025c559830f15ba0df44fc8123224e0ed41b48aa4812f1bcc37b86f907520ebc03685b901ae04ac97d93b7012e30441be8369152e0ad204bc3af0de61bdc37c83a900da16e41be813b0256049401b80d703d60eb497d820b1cad00de9db92fb07520ebc03680d702560a4c67086f30dee1be42dc8037156a304c09283691776225419c4037806e2b7c7f1837d13f500de0c88037012e046c1be8a4a812f08a45e8836b172e292a01bc1910ad614dc09293cd251a078c3d387ad1f561de43fc90d90b1643c42ab84ed097e00dc04b85c3101a1cea06bd2fb075a31649db83ad18a60eb40038c6501ae1bcc37b86f907520ebc03685b9075a311a06bc12b000e4edc1d783a9075a0a4c21c80d7180a064456740d785260eb41d483af02561be406b837d1f1a3f8a06bc56b03ea27a43fd87f50eca204c3978a2b242e035a397c36b11bd10e62a8856b0df21bcc21c875f10261cbc1a380d702ce0dac6248c0481af23a43fd877b0f5e3e34811833b155a035c51548e9a40a4f2c4f4472f8aa2237c1878fe3126e1cbc50548df955a07d45db889591be27a2397c12506fa27ca21cc5370f761fd440289e90b1607d42d98439132504ae03692fb276e0ebc1d483ad0df21bdc379812b0b721cbc5bf8b8115222e0c5b6877d06fa285a3bec1e91f5d1cbe37986f70df20ea41d7806d025616e497d93b7075a1cbc3be45b98dda16e444a472f86fa1cba45ac191098d1cbe105813b143a1cbc0f38c191cad1cbe50e81e717423ebc5c945b986d614f484b8ad10b723f5439748958a7a443484b8ad10b722e44397c48124bd16e629e85b886970274152c6f9136904ae00383af176501b61d786f3025601b42d982a50e0901b61d7800706960ea40958b7d00da4edc5d28191075a2e1c97d8bab03d61cbc37983b30e0e0a9634b896a82570eb4003834b18ca0d2c00383a9025630d20b4c7a909c504ae44a816925f6))) (q (q (ReplayFast.packedGroup 6 0x31e461f8c6d18e22b4c1c386d703d6436c40a9219167619f4637928b18ee1a3614291288c731b5c86d4599814a0e1c36983a720bd16267bc8648870f31ec63688111de102966358c79014a0e1c45885890b521c5459d458998f22cec05288b10b520e1c38686cf180e4dac37d8b89102218e44308c6c876f0d5467b4387814a31e445885a9070e19f459d8c771f0612a46f387eb0cc236f21c3cc7b18d60e1c5c4917d15a50e1e61f8c7b180e0e1c6388375076a453c0f58ad2870f02944588c790e1e4dac59d437b85224b2416e870686eb0d7c5e442298c2249e2052cc6b18f22cec11480a50d9e22c41d693a3180e31bc5698c710efa0dec521422998d602944588c0718de0dd461f881117122b4c0c8822917920e1c1b58a42870f079c9e6437586ea2cec63c437598de1b3c1d793a315a631c43be836186ea290a052cc6b014a31ec637836d17120d8c5e486d9062b40441bb8a42814b31ac052827b98f219f463b40a5916231bc6038c7b187e0c545e480a518ea09ec325831d84b24b5213dcde7092e14dc13d85b30b123f9c403427b8d2e44dc3858c7107661ef4521836117120c3c47286e8814b31bc6038c7918f614dc4b8896d0cc612e48ac86d520021b8c41b86850fea201413d85990d1a00ec05288dd0b1d09ee36a853720021b8c41b883d0f761fd43f4859900760c7435d860b0c12106c9d787dd01ee1e6c1c3838b076e09ea18ec8310c560c7418d83fb0fad23be18788e50dc90c5663d8315076a3d5c472c8370f760e1c46ec19115a51f863f082bc8fe716643f9858891ab3d9433948c5a5c23d946f34595a4c2165484248c1901a210a45cc0e30a5522c663388a18d0631e244dc28523824da243dc87b072e3bfa43dc4a90e0619da436d1050d8e193a42dc1131215193e2d484a926ce4ae42cf45c38b4a1724363859b0cd602fa268c6cd0927000482c43f380021724713880d017d066e34b92b4817f172489b40bd8286170a05dc38d0ced02b61e7869f0e0d019634b870480c716a425491050b3e15340cd40618baa15ea02fcfcb0bd9015600080892682009c7aa801b88424a8200bc0ff02bd003692b815e800302f41bc8000800b181c3274001817a0db46f5800d002e22c409b8001017a0c04002885a80330fec02a4005817a018402f83f323410006458886d000221ec05d801b015a001494f806500be12440318275017e14b400c84d10925006e032805f0922006c006851f0866019402f849100c609d400c86d10b56124e2498932800321b443d80bd00c6017c13a823106c600044ba88c51d6121b64eb864b10f602f444d88b1114223041b1886d11fa02f41b18a34913721ec05d88b1002e003409b8ecb000a16ac44d84890ad122c61bb80bc817702ec43dc36d017921b636c86d50cba24a205dc8fd017602f41b189228177275c05d88d489273e0c05e40bb8db2124c41b87a91162397c9528fb7022621b443d8ecb117202ea436c0bd06ee21b2249c06500be1b9432584929137207c02f80bd245e16ac46e80bd000247c4758896711360d8c488489b8dae000444d48dd9e4e02f246ac975000202f41b189110db20ddc8f8836d1d62226e4d3889a918b408448848c1817a00044b2837706c60db48f8891111de1b6466f901112ce4a744b448bd82463aba107c20f068902ee05e8711017e02ec030805f0316445c1f48bfc912322441a248b9a33202f245bc6d122491ffe0a4830d0ffd2296190872e91231b2c419488b8b4e444a443cfff0e622172412c79d0d0e145a107c6cb0acd02f6000896f017a083c32e89c2841f27244e180bd841e369c05e89d6841f02f44eb865f145502f6000896f017a21ec4e880bd017602b41078207017a018402f8017001a04e48d0420f8c9a256c05e80bb015a018402f8ecb133620944dd820f000a07bc932835f1366248a412c8870a3e2092443c5ab017a02ec056870f1107081c302487d876a499c7a9421183ce26ca05ec367000225bc43e80bd00c2017c1b882110c96062c032805f002e003409f8423092108461b8837d0422220c08989d70db21b9441b87a91f6e23f2441d2af017b084405d80ad03c2061410680bd222e20cc36580bb002e06741be888313ae221c4e1864d13a1221e36c895b26061b941d983b510821f4c4e8895b0ece23544a3893e91071b1c032806322e502f605e898890fb2744412c68312f117ae2b68e8a817b084405e85eb0aa2256c36c806100be005c006902703c246cc0c545eb86e2084405e8551001a005c09f86d912b602ec056806100be062c0f0820d0bd6209432586e5260620dc1d987a90fea3edc8468fd911e92096032805f104917ae2a8806500be17ac441812510fa240a441c06500be22dc43ec65d104b124c28f8f768bd70ba44ad85eb110e22f4186864d05e2404c981888304620ecc1da8891211a071c45288b90a6a32fa2f5c2e912b6019402f8125120a19341789303118a0ecc1da88e5211a23d45eb8417092225ac13681c6817b08442f5837d12b6230405e882503c20dc47c38908904b20941b88908904b1544030805f002e0034199813f031502f6460861d0aa2018402f8017001a0ba44f388dd06e204fc48481251f6e1eb43d487790f9a062c4ad88c1017e02f405d80ad03c208340d983df0e1e02441d983b51296202435287068bd7) (ReplayFast.packedGroup 6 0x1a8c35080c68dd71b448dc903a8d2719f466b46398c7234041b1835f174e31641b38afd14c6046c0f386af055118e61af86eb0c722c2c3498d0b0daa0c9c5d8836306ce318c53881eb0236409c37390fb1f5a0a8441b83b316b61dcc8c789468d271a4c1af8bb08d270964193836306ce318c53881eb02360aa487d83b306b6050c0b8875f0eca1dcc3d4881b036644f4349833a8dd721441b18ac706ce27f40f786ad0d5e1baa428c35f06c618e43268aa115a21b843f5864d0d0a19f43418b5710a23e241d482851fba447c8ab4aa18c9619f435686af063a4ecc63046398c722a84574ce1316112a8631c836316ca30cc6808c6303d60d7c5d88aa1061e31e4574811b27920ce2550cae3109e41dc88f8aa096cb0d7c1b1863916760d9c33e86af12d62c046458c60967719f461846398dc2192c31c831d0fd52c4e63886531a012bee3428b4695b71a145434ad39a021a145a84ad195a232da31cc36315b62b4c57d86e10c960c7431c937095f70d7c325831d16162ec4619830f1a161b5493d8ae986ce29c2571cb0b197645f45d84adf8c9a1a145ab4adda5aa278c97546398b5e41dc211937d15ba193462f8b0719d618e466a4add96162a866198cd9154233ba56dc64b15b92b4e56986e10c9632ec3268cb706be096496a90b495a72b6c1af8ad295bb3404326831d19f92b6e370835f216a25ac56ad17d16152b4e32586e12776193418e8ad1975a45f45834ac193761b324cdc54713352afe080813895731f7400d4ab5894e4d92559c5ad0c092ac6934857a955b16ac8c54aab8b5a4a2a34dc1df018d13f634c869b018d09e634c827909fa43122c4c58921892a967f6835a9547174499e48eb8a6623aa550c19121b92a5e8c9858e948707bc83248b183d233ca13dd2230e0d029663c827b014a1b444588b3b13bf16bc7c1427b84f630fa477d2f1018d09ee47780a50e1a277c13d48ef948623ba549c6611db9290e052827b0e1e277e54b8c7884f709ec61f48738a7a266a13dc27b06fa09ec1b48a9304f6369c38680a513be21cc5214a9384f6029454f83691487301c5698a4318de2f240f388b492e71f742b143758b4e122a13dc37504f623be5498c78901b2034382427b814a2a7c1ab8c0715a631ec637819106e22e24458827b11de192c3f5936f14d523be052835718da14e436b89730b561c3c37288ef106e0ecc402858b0e0e16cc406437598f20dd4549cad3152631c435786ad27650dd6052835706e92a7e2d5870f0a7e445c76d85c921312a760f38766952f1b4445893b116752a3e357902686eb301c63d8c3f15a631b45218f5b03ce2a3c42087d307be0ed41ba4a9398f631e461f8ad318e21ba40f58f30951f31ec5698c6d14862e2436b927c94d71a5c5354a7785f60c0c0634a6b86de11649704a618d2e2d62529c0b11ecd292e34b870a949307340b14a358166030c1034a2f8bb6031a26cc4fb09b128ae2ed937894173f542174937a57e3b1a3ffc3d3126d1b7e36f87fe93cb20348e949df980e30fc6388bc918da290c452c3b503de277c9d348118952379a1b0c253134904ae36386cb025502961b08379014a31aa395d2d3068902961b0837701490c561e0871116c6484c38340a598f602941b083150e562d8c1e0907f0e224b642ea85db264e0e948e680c7114a2e244088fea914b0f041d286d3064222944678fed033a32748ef87c30042008c36682d12146186a395c72b18f525a618389688e5731b45218a0b17121cac4f249c1840a181218aca0b014a0d844e0924318f62e246368c6f0dae0c52505c36d06c127062e48b62800300044e047b980021ee24f3c001141524c6000893091d30004474480d800220324cac00113291ed600087b493c300047f949d780023f422abc0010aad0d2e000834a8f4700043d149d1800243424e4c0011c01270e0008cca937700048194625800218924cdc001247520be000882e9313000489d497980024072172c00105c925d6000932492e300048f6496f800249624b6c0011f2d25a6000904492cf0004962496580024a1a4adc00123dd0bf600082fc9297000468b493f800249fa0e5c001039524be0008ee69257000492a4929800248fa491c00124a12466000904a922b000491b49138002479a34ac0010d2924460009048921300048c24905800240f2481c00122b523f6000914091eb00048a848e58002373246ec00121a923060009046914300047b940c78002031a3fdc0011eb9009e00080268fbb00047aa46bb9f7a48621c3c3cd21190d866358c3f18f20d8435d8387014a31c45698b89102207ac3ee8a430ff61dd49c881b3167619f40c68091075231dc40491d905d23d8c5e447fb9f3e3edc1b58bc88fbb0d8440886bb18e20e1c38686cf014a2cec45884e321ee1fd42d489e918dd0d861b08c788f3707ac3b343618d760e1c38680a518e22b4c45883610642047459d867d26d631dc637828513d20f843fd46bb8d7631e238ac0010b9a230235dc3870e1a1b3c05288a1167643dc2d68c668b33185c9054387870e029463d8c79187e31c4569917d17120e9c1908b3b0cfa31dc14291d707c239345e4438791620e1c2e68843000216b44b9880c870f0e1c2cc88b10b5231ec61f8c6d18e22b4c637863983d6486431c88148b330e1c2d688b0870f22c42cc80a518f6)) (q (ReplayFast.packedGroup 6 0x213c28f8423223e14942464c6b8a8620ca1d5c0a917ee1b641d58b0118d6383c6824c6b8dce20fc3b188370ee6001c23181e9270a318c633d0e109cd0eae1c88c3f075631263888c458ec2213a61fcc3f06da0e4261fc39101522d641d7823b187b2c046318e6503ce2fdc36c8bfd023a30ee7048cc097fb1b9c813883705d21dcc8cf82c087230e444b54ba9961619345834769909e2ff45ac45259f16135a1c8c525000e2ea432583910b561da408f8423109d2f7e140822e86c30d843ee46a38d46190a101c717040645ba3adcbf7197629c466f8cd88a4b1d6c29286d1109e16bc5ac86ad1f062f7a5d4cba90a4930b63c891528a4b001c3ad80a91825147628e8525180d309e0548bf687230e445ac4c1995c23f645764391909e0e443ad89df8da2277a609cbb117ee39b44278c1182263f725f8c1e90bd92ea633e8ba887230e445f8800687231d6c42783910a122f7e357867d19fe31849d98b0887231424054800720ee2f7c63186e7107e205c68083911615301e84690f3108514962928453211a1734421905d0afd301636b86d917b52f7e36b86d917bd30063db854120192ffe806854122452ff621185af0f6e3f7488f85410a864f0c85d436185020d825f8c51f109d2f760548bd28eb71b843ad4bd78846137a5e8c427009a15a25e7c7dd179204dc013841f00012f262b193a513a107660ec870897771b6436a8bf29773407c8c18bbc976f031c84885dd0af52eae8bc8cd6975332e48be8b0896d71b645b545a58daa16925d2c427083e24aa395c3230e552d9e22885de9627079c0d945a58dae1b645ee40bf8b4a02fa28acb670571142e06f82bc800f001c05243bb9306445a003cb59000e0eec2d586530da202a42858c6316162fdc7ab88370f761ea4387928b21ee2ec461990cb20ca068c958450b81522fdc25a8ba4872b17241ca886a8777194c0548bf716262d645d48c630526273c4e98b0b07733d5c42087d3107e205c36c8fbb03d60ee41dd90270bda1454285879c9753194c0548bf70db22e961b68bb106ee29c44d38b0a90e71b44439479f8fde09d20a3c79f028e37ec2388e02974714f42d7801b16f327448864ad58276385a4b1d08d0b9a26044a540078152001c052865319b232ec5fb896318c63d5c41b88410f761fd43e98b5915aa2ec41d7823b21be30cc42d8fd892c70294329836d15c502f6946812512c5001e052865301522d640038cbb17ee1b645d1823b0da60dc41b68c631eae20dc42087bb0fa602f43878ba50642242c089902519de15142d2936b16f21b325d2cc6317ee437c61940bd8ca602a45fb8f57107e205c3b18a7119762c4c90381ef0b6617b423884771f8605d405e8cee97472b545d84b9f8db20c348564b97818247825c6ca350c0502fe36385c9278202fa5c4d34b21261c125c3c69d09612e0e081813897030bf410283ad07ed1e5e63f86830f2d23be47785cf10192dfe0ed835a96fb17542d3918696f32dcc5a4931a96eb152493b4b738baa42da5b8c7dd0ac12db63438b8c87d702c4062852c87cb0f941f54a65946a18024ffc9ff03ce07ac5324b67a2d20af2106c0b3018608324e4c9c903152d967ce810296770f542e887088d031a045ab4aa19f3a493a412d11715424472273c6e710821f4c41f881703de200c2f6902707be139c06d81c9058e2092547c5a50df5160629e858093834dfc95d49838a7e169c9bd81010b4125263ee86cc8b371b1c2cd415b82b6077a488c6d10a7e1b3245ec42700a520e61f980268f8b1b443ee896e8ed3109c24a80410ad10b7616e938e8e5f0f4c06343cb808e0b021e4c3c90796031a375c037057d1a4e1f989108c8f04d43b446398b5e184c2b1856108422742309c5af0a821f744e884290ad115be32386430a06184a1f9d2cd0ac50d6629f86ea869713dc9ba41a18ff62704063418f82020682054c18f015218e4370835706be4eea0c7c3630c9a063c1b38a6d015218e41a5835918bd0d760f38a8e86b3079c3268357211a2b4465b83b3079a33ac08e883910a50d2e3268b07031f194c05280a90c72192c229908d0b9a3fc42bf83590c8902a634980a906c6318a054c6390d261c3c66c836714e20d2c68586d71616273c4e98347121e3d6c9cb81e7106e20d44208cbb25ee409c40287fd0fa616ac1ef83f3101a0b1c67785b30a72162c2b78191031e110c61983bf21ee1f140548b5a86971a4c66c8b0b0c72243c1b38a7106961c5c9b787ff06ba0f0c3968983176216cc2e885c90d2e046c0638cef040a14e49048c33064e1cbc1d28949071e0bf41fb434b8d2633641b38a71161618e44878c631eb64e5c0f3884119761f4c36883df07661c3c9b7886b0e0e17442e486971a1e19fc64b8b5906964e8a3b4c12f004d1a4e326869319aa1da453686390e1e2c1c9cb8cb70b560fcc675835f117a2eb23b4c6390c9a1a4c66a8b070ed232dc77b8b3a8ed31b843f5807b0e1e1da49b84b3b86be2eb2349c64b063a1a4c1b3864b063a18e43ff825912922ba459d835f12d52cee36b8b3a92931c3c19383cd22be0d6c2e8810702be0e8c010894896772c0493e8b3a91df1c3c55187fb11dd2b462d283f29543107c4e8480d8e1e203245ec64d19aa1b5c37087eb0c96404465b86831f12108c28f87b7091a4e742a0909290a322f48088c228d43) (q (ReplayFast.packedGroup 6 0xa4c98e806d02c2058c8968cf702120084060935480db3a147458e871bb20b146f680d50f0a1e84036431797ee07b63428b2480bb01741a741e5875e08ec576811d02eb079c5fe405d80ba3ba2090c67d194901765808a2b00ba0514090405d8d1e118c02e41218cfa342a02ec6d9029238ec7ab88350ffa14d42b8882d09e2017441e87e9106e1fd4003862d0cfa37f422089d306320c5c0ba81e503da07bc7fd874f0242203c4f485c082eb05247ab883f0ec61b644d9817502421a02347c1151c111a0651689a68887045422186078cfa2942221cf57106e1ea433e8b9515ce3eda107ce9d02c63a6c56281cd03bf39bc708816f1db905ce28f91230de6434c9a2939c822b0d3c5ac800715622fd408a868102e619f460941739c7608ec1d785a50dc620f43f4862d10821f4c41b87bb03be110c0b989fd0cfe29142d78423041e437c089813514622ffc5898bfc82e745ec0b086e3107e1d8c41a87b11b6205cc58989b30226242c79e41738292118c4488e85022626cc0b981e703ca07b401788b307b1110e303868f088618aa0efc4630b4a1b8c41b877303be2bb452b8999199e19f4633462d8c0e1a4431641df8da216ac0ef46818d021da45fa4681875e08ec8bd81610d022f1460c820b147a39fa340cab117ea08ec34083af0b4a001c37188410fa620d43fe87b1106e1dcc60c8a3d20ca216c4a1811307be0ecc4d0494392160d14519894317be0bbc5d2888b1849268600389b31466299c7e988ce90b7001c500885b15751a062d280070dc620dc3b98af114b626846278be719c60ecc60f88cf12fe0c84485818d1ea20a0412081130c8e3a3c4e2841f2246334208acab1000e342408a8c430d0104562d286e3106a04545778b9b0daa2962621cab118be001c55885a50dc620d43d88d0918de08ec5838a6d1886079c42d4bffa24608ec88a8bff04ce27164e287dc97ff448c5ff87dd04ca271614089a4822b27145368115175931be33e8cdc988729b466a8db1185d045681081151cd92fd65fa8b58960727f45768ac71b622ada566cacd03de2c0a5fac6e118860dfa002cbf717e62fd40028bda98872ac43708661000e306461ec20b16263b7260cc3af116d103622e840d0ac1077e5768a5719c6077c60e485b90b626ca551c70f15451306260910a882313fc2084825919a209244dc3a9113512962d484a4975703b48474b3b8e1e2cea4fcc08313f114a61c98528964f150491c4749858a1d220c9c1930ce9269e02b90e683974c9c0e547298b521ca24bac0d51fe91616164858492e302244ba42b78182473201ac035056d07ce01881f28dab1b644d341f781b207da317c6d50c5d256e99489708db747ac4ad40058db600121a7c34f17ed045601c87b1061a11e408a41c3838608d2589cb13217e3aa462c4b13958e27f40f78afc95832c9c5444ab1828a28ae370837e920b0ea445b482f808e42ea351ca2502362a9a0efc3a920bd05161b88144831f19f46188b0918c22fd48348cfe828b2d641d7823b031e1cac427882b028a242c089836d06420d7c36981df246a1a8c417809f009e0b0415f90bb0de228ac4dc8904905f0c8488a86d302722b0408080ff119e3db41e883cf0bb623d2415c09d1c451a8e2d485450baa2ac443841df800e1ba441b87f51602077c61e460d802a0d8604f804f217508969348f6c83bf19f460c8bab1971063e5ac884f047605144858321222a0ebc8bd813506c218941c8801b0c8d05161b6818f0cba2d641af823b075e1b4c42787b3044a077c138905505821cac14892c9013e0304062860d0d360d1480181391376008c417882b02891a6e3648c431255183611d835f075e1b4c9d18b010c1a30f234ac2c1057e0bec148422596b2213c3d9823b075e45ec34a8225055a04d419e88728d2b213c2d78b590f660d7c11d83af0da6001c9d182252586447495081130a8242ec04886e9106e1dcc580860d18c62c4c732460d8cfa335c6308c3117ea229467f43238d960cf4191418f86da2d64427818f06be08ec1d786d3000e4e8c1058edd187a19f451e43958d960e5476d4433809e10ca0c7cb59031e213c3d985af075e08ec8bd86d303be08941078135067a189443991dd129108961d7917b0da61084214892b0d2a15744e141df847608941309054831f0db45ac83af047645ec1af86d318da058442785af2516108c10793350e1e04d41058625031e1b2c9cc892b09da415422683032662191420a8bb50dfa1bfc0ef418f875e08ec8bd85af25164cd4211820f026a189436989110d9a063c306854104a6480485d86a30c86114404e86fd0dfe1a6a636c4530a7a491262dcedd07b63c824a4c6251291310e22a8648864748e41914c3f86421b4c8399225047e242a191c3230c8e332449541299d6a39bc76e81291c212f7e62d8cd11b6230aa5c6c3d1079e23d24dcc3d11dca1c224c9c99318851d6e9fb886a8d7f114c29e938d222118362d784230f6e3f7492d85410c8d14ee83f85db129514961e0827a8a3b1d6c5d8439184a62f7a003c391000e02a41a7c67d17e9045608a834e872314741c8434f8f6205244dc834f042a0b3c125878b0e3a183429d86be8a3b001c1b886d90cfa2c24537835d06da3182003c39106e2001a246c1490ae50eae2e68c070a3a2e32003ce65187e001c32583ab0b56) (ReplayFast.packedGroup 6 0xc0c53c84fc96072c0c5534bff88e643e414f893697fb0b045604a4f8ac6443491e4a27949e289c6e949939326144479449b39366373a5facaed087e2c1a441c82d10b50c2644a888285a70b4c1844b35966a3c6a5efd0d709b903be8e3830901de137a511ca231cf51056365841497ab4c8415c45118a2232f25e2cc15188e3ea45e9451188323262287c50f0a212e6e6778cbb1e8a2c2a55dcabb141d2e560f481e718b92dd66898a178d063262333c667142d2d96522868314e12d4e78f8df908da3c72073c0e705812ad62108ab50ec12d06934900707392cd66fc84691e3925fe34e897e965f12bc4c1446188c2123a588c69d246124ae364892b15e3129c33c4aefa0ee2862573c41f08961242572ccbb13d233ba561c64d196e40946754a1994321a143418b3c95832d743428d1295771a145384ab1a05a15f2544c0d503e529d681c881894cf008c5ba4a5d87da029252dd079105128ce519857a937b19844de49a78856269a4d9c9b31c8129667868e8b1dea24dc2fe4a5186460d12527ce5902de05b472440039e2e3ad47848f211cde000c7224a3d88b6051a508ca111bb520a630888289337149c2158a2c905320a44cd8026946f18446f84a338186400a517c023086128b623880a494573a5c8148dd888ef37d4789846d1e2111ce70e93811c5511c623b8a2b08e211cc7084a2b9c1611d47a3451198fa31a42888c72944f4a6c6ed492d925a092c1628f1894233a642398e9094031f742b249bd903202924d9c46d1c79269e23280a49343149c40c49998b5e13724c9c50f194233149248d0682d705ac708497f895619ca4a1c6750cee023c24948eb9dba38440b68e9c88ef3cbc79484771bfd233e0278b82917f37a4777846d1dd9216e0278430901f203c6f7484b9bde3bec2368efc82d705ac737420f9e5e38441f68473258e3d1a0b5c16b041d20b60118015027115660898e9b0ab2486c74e480f9df211a477d42a7854e4792235c4f7098d051e0a3846a8ed308543a4930e882b1b2420a474fa256450c8e9469199ee42e4435468f94ba334c0f48af48a1b143465042d985b21a92340c8951ff91896585819119dd0c6689a862512dd02867f480a10a4618120f2c2e30e0d00161a78b59000a07944b5830d109e1b640038c611fc20c64584812519710c6636c80070dca20d43d888370f7625ac1868fe10226404c1188b090d0220cc961842906324e6c61843198d960ea478183188d031b6400386e5107e205c67f81eb1e9217b43588d0e80c3151403046658d6217b2316c53d2541079600281e48c0f41a4619400586e200122b8c0f707e10ee604f842500a507960f28b59077238ec4b585ab0db2001c37288350f6220dc3d4830d20263edc2b88231022620cc2b4867d109e2214332842906323ea461945c187523c0c14089d087732d644b586d91c76001c37288370f523edc08988350f620c3423c82930ee6213c7ee80a50cfa383c1dc8e128b730ed474081a3260515c67db88eb23550ee687083b88aab0e5436645519472123a28ecc4b132514165c28443958e4a946234281865a0a041d08a7922b905ce387842302e61d8218cc7dd0d9627141408245209a27b20c7c1e9166905164de90e1117d01b67c68ac3146d00161a78005000e1b6403686e3106e21043d487d30886063c18c896b028a14144218c070b9a1c3c27d8a350c0216b464a45058aa2001c36c86e310821f4c41b87f5147a147428285330aaa15c43b38a1127422a222b8ca75023a2c422a8c53d06ae141636980070db21b8c42087d3107e205c51e906507be0ecc2a887670a0a2a242b88b528aa31b4c6828551162215c68e7832112fe16cc3668bbf0e150c665608fb70ae21d9c0898ae5103e28f20c7c44300da001401b8a2b028a08ec0c783190b7228d460345b99086301c2e6870f09f618042d6884e863328f48328c31000e1b6437188410fa6242c1f183df05d20ecc16088cf008e2afa0c7c00506ae01b42218005006e28ac11d8319147a082c0a2818f000e1b6437188410fa61b841ef83b3119e25fc9348f51186e28543304319947a1b642a88319162115c653a8e5f1621154653a8c391486341228eca4f168233049148cb28a0b2cbc51992291855110e0368c6087572d9409c41218b722b9c528406d96b2110c11d814500da154400280070dc204840528661187a4234421870f0b9a301c05980c309f61414818890b187e4a4c23541218886051471d800508c62c0428e8121075514767ab883f0ec620dc3b986d916264e1433e8b0b18ce3402221c06d0aa2079633e8ae280db01b4425806d1456001c0f2823b075e1b645268ae119c6079c60a83199216044c5fe41e580da311a090c0b9180d01b6515806d16b10456352870a80db1b6400280070dc621043e98e3b00da0d5c0a286e10cc208ec1d78b1307c60ba482a82c11ea21e7a036ca15000901762ee8a2e800b001466b800514de0454002805d028a001c2d286e3197220dc3fa917916110176002896b022a01745ea91a9144d017600380050dd220dc3d4896b022a2b947db4005800e04840a285a50dc620f43f4806d00ba0014052406d824205140368e3b00ba2d6437086610db2001c58081e50292083a090c1150cfa1472036c11500ba001c22181210c0e0524107826d04e609c4133884b0666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1562107c3af12160d141928161077224ac2768277055627c20b5c6e1014a1fac1078ef31dba3c047088883005e37b4069816b0f0616f20bac22906da0d7c00283af02520dc42d2813904821b9c41b87bb047620ac3d981c7263a09dc7a8827f04ea05d408984c30e522b0a0bac3af000a0b0404f807d038e0d144e1830b0d920c941fc84a7094a25fc20e8161018e10540da848702ea2ea427385c9071606447a98be4848308a41b6835f000a0ebc09487b3047645ec19183450482124c2308261048e290a230c22902520db41af80050f660c8c1208371075e08ec160931d05063d44230879e82730dc4369822906da0d7c00283af02524e8c11d882b0f661b84325866104e209cc0e382c1263a027c13b828304fe1184323864f027226ec07f805d0af5193e1d7834513861b24253841d2419191e10583af09860d144e18325094a05848d08b131462193c51d44c38b4a1b9441b87f5000a044c3948bc513d23f6466344618b5e108c5b8444f97762b0a0bacf010d6a3bcc74e8e6f1e2e3d1c7a18215058a00e407a80db010e48ca094c22906da0d7c002823b025205d4219d323008e339a0bac17506e208a41d7823b0e5604a419e836d06be00143d986d30866113c4f9830301460afc58185450baa1b34338866d214e19ea227cbbb04e20b040238139137603fc2bd85d5144d10ce227817502520dc4416843304520ebc11d86e108c227cc137900d13351186330827104e60b040518cf501661182227c2290da60db41d7870f151e05d4094811306e208ec26189f305d20c0c05182bf04ee1f2c22744c386da05d411486d3075e1c3c547812902260dc4325844f8dd220dc3fa8acd15c905d61b686d304520ebc1af8005224a0dc409487b30476134422783af0b4a044c5b28c3d175205d42e4444f84520d7c1b6800502521ecc26886e10da60ebc892823b026a2f541418647165e3a6c1b8866104e209cc60c85a50dce20fc40b820b16ca24dc26189a11d9a0d7652e8d0082532244114823b12160dc41af836d06ba04a21cac495089e14b21aec061160504a60948891045208ec1d78345064a0dc41b6835f0f662a144f9826f06060d744cd8495092213dc296435d8d9200141ca835d17aa19e433a8015170d2a16114823b075e0d14192835f06e205841b68273153a0db4114835f075e08ec1a283711122242c1ca85a5144f2b7c5b24129912208a411d83af068a0c94365890b06e20db41af80050f660ccc2158463150a0ba4137827105f60c0c86782bf04ee2ad455c820b0f96289c934812896072d945dd8adf97362b363418b188f971b847c484e70b921f2c3418c2695731c3c8468b11176d2ad60b0835d153b082c612435d82c216943878395153a0d745134a9d946a24242ab4a85845208ec1d78345064a0dc41af82c10f22433c85980af02ba3092448c229112208ec1d783450d961592513ca2716c9130e5b289a119de34042618a5d83d22b32261c5ed2432130c64249a18d061ac458985ed191d22461b6822904761b841af83af068a00143d98ba5014a1b24609866113e609bc44889a093e708a41af83af04760b04616931c93e346843a389ef13e23d4c4f94a43826a2ae432349e389222972488c1ef150921ae466891090a72b6c58545518aa2135a245cbf70c9a2fca0eccb2d0d0a30ca030c5d50916018437881d922c11726631864d18bd139e4298c32845308a450c44d18a7a1b4c19e812f026a1342114c35f04520db400286e10da60e9c9d184e6845308a41af837106da290a114c36d06be00142e4837106ae08a42d28b950dce20d43d88b0310821f4c4358a3118662a74596486b9576079c832831684531a5c86289e3263208a2327d065144a2a9c5e9929517c917261af836d000a1b8455a837115be286400285c30b9228c45de8c15156e308c36c8f448b932e5455d85c9096a2e6a2e4cabb0d0a30c45438b2521d62d322e1c5c90b86193c4354adf86da0d7c00283710dc22ad4521cabb172a2b7c3428c331a02290c5fb4adf965a2d445218b24956b1b4c1d384e7274628624e7c6970c22210c7cd45e7874e445409a8ab50c8d139e61c83b3186e2b7c19083a7073a0dc4934836d041606345898a7117ee273c6808b0b13a61b647ab84e7106e20fc2318773102e06b42f381130b66242c525826b04da1fac5134adf86420e9c61c83b3073a0e6c1458c3706e249a41b6820b162630fc485826b04da2ffc55d8adf144d30fe0c68321222a1b4c0898101187e04d432389490b3216943739027106e0bc43b98fce987f044c55f804f008e28643428df7164a2cfc70f8b4c98730db41b88c3718722aea542c1e7150930e65898ad30f7a453c02f86ad17ed30de1b68b9497ff09b412e92d4972b2cdc3428c62914b29cc5fc8c35114a336a116cacf045a0a3e8e2828f22b924462498910959f0e8460f915c948329045ca8ace90ab108c42a428f81820a3c60f4b5597fe29ca509ca1316aa07bc02f4b3994822ffc59c4b5796ae1a146854ac3958632ec8128cee86bb2ea41ae8b9b14e10d763268a6d06ba317a618c685167e2aec342811d150d30ae027804726e50e4630a8390984b46845b249e38c2219d44f1864285a70b4c13a4c1f873607541d04c19883e191a609c435207219ca603c3af058113f619091150c2208ec0e390e9050a) (ReplayFast.packedGroup 6 0x191c2f3884f16ca1a0c0e38ad724fa302a0abc69700ca43140ab8706891702a4245464f9fd62f72324c6971085191e5388b0b1762397c5fb45e797621a0c5c543078772057217fc30705fe223c06345d38ac60fcc2b09017026d1726367920a88231b1c20844ff8c2e2bc200dc5410035055e27f8156823f16ac08f45c581562e0202ac04700a916f643d886c81c303844b845a5a40628b22d1c6831925167e16887088b131a5c46f4575a35231fa1d3ca6f235232e213fc28526460e9c2198011002a222c2ba86c904fe441a2bad3690a0212c22acc5590d062b5c8be8c7e8ab32c2c8be8cba8a8b1b4455645118116023c2cf432186421ee227ec3b305d20fba276c179269217fa1c8c047072113662d383750baa2dcc8e18b49201d134629e899484a309449c544c39e9207ac332444f8f2e25ac249844f113910e629e910d07e62e4493b8136832b10e40ca44a581de10962128b6d1639124e0929189175e1b8a230c5d516c5113e33e868315b110e63428683164110d6092922d254910963418685162d107620b926a882b044c88b43cf8ba2031a1e2d02f210507e616383db03f10ee62a4896087571be416043a7a646012c67342cb85961e621d0c29f1c790e465ea80a301620a421b9caa5128d08b61168b2b0d062cc21b8c0af241d064e141819286db102412343619232137a1afc6f90de633321a2c6350e890c8e366822f0fb90c8605791e885f710d43a1867685cf3d6415fcfed0af50a3e308858885130f3c14482e684ff29e40ce42478442428211fc69f0d3a031a11dc69700ca1c1c96b92e884731c148ff87070c8207745b3422d8d0e1a14606422584560dea107c711078a4a3a0cacb290d0e2f3208ac1151f0504d636488e8825f340c58681eb18c904562c89008821b147c82040ef86be0dcc07786d3022a06541908371025e48d41d385d5021a0e8443885a30b8a459c3788880821b0dc409786d3032a0c842a286cd0baa0892077c115032a0c841b8812f074e04341078b41026a065419083a7159e1b4c08a923506e24454086836d045a184451b89cf0d2e0a2c144896d119e1b34355823f008e08e4229857500ca1c2c37883b304160c8c07784df16722d542848a12847319241338640825f0454097810d032a04d627e8eac825f04345b0810d022a04bc3088697232e10e2097c20f022a0654190810d0da604bc4168f710d9a1844756412f821a1b4c08a8195222a0e9c190820f026a04bc4a4823907222b3c1458b60841f0654485823b021a04545ff8b60832b0dcc1af8371041e06541b68060841f04341b6820f048d06561b9819484f31c3c34b92ef00ca237c13f82788503012c34a420f821a083c3878aab158109f6308806513ea379a08ac373022908a64948f6e822b0d7c147811506420e9c88a82290da60d1411d83711056242c5a083b904fa1cac41683ab0c36027c02786cd05820afc2a282fb06c20174378827b0e0a0f4447a887709b109f61dc90770a7a2df43668281159e186c13e902d00ba16021dcd387050a2b3a147c10d1d5a04541908229051e0d1411d837119ce441c485809f157d0a3e3698229022a0e9c9d18321021a0db41b8907b051e10541dc82850d1a2b3a20ad11512162c9c2df854312290ee636983a720f60c8409a85e726ca0a2c2548ace875f16b46e3871482b7031c02e83d502b50a3e211910b0fd6082c052866115260a3c79d411584521b4c0ca83af270e16a42e9854510e217549e881d5018204521d7c36d0da60d141d7822927460dc41af810d048d06561b686d3068a0ebc11493a306e20d7c0868194868b0434560433d8a2231ea192ccdb1fb232f2191c42b014a149c4c942e1a13e28a2147c68f148210fc4ff422d845a4634969828e85b715247d141e584b60b840f2424798ca2c4c12342798ba20f5a0b5d08902d5091e6788b0d186a22d45fc4233839e1c220cac19518c908a61b9820f821a2dd20cac8a51a0505d633a86770c2e12c20b5d01b0e1104e685c87088253067c0ea81d70e110436114836d06be00140868697038218443d983af04761b4c094836f02724b5413082c1013e270c0818026827304a4114836d06be00140868697038218443d983af04761b4c32e827104ce1624160809f0d36296a094c22906da0d7c002810d1bce1a5c97787b3047604a496a92e104f22314205813904c2301a09cc697038218443698139067a011c49841398d2e4bbc1d7834513861b2c04c82db0bb2292c38293570de21672094cde70c221a5c32e82670b12192422a8f65140622042ea86f114964d5c2ce410d82721b4c114836d06be00141d7812927461b841b8823b10561ecc1498333041605ac9c381750e56083c137826105f601740868113067a20b40ca8463048200a404f844f1de63c047088e45042a08cc3c380ca8483009c4dd80ff0af50656052922508e211ac1f6410d875e242c1a286cb064a04340ca83b90c9d06563f592451dba38447378eb51e9610d40ca85871e85083e11483af04760d7c094882b06da00143d986d305824c7404f8f5104fe09d403e864f02f62e0c02e8f6c82eb1344528416b86da1b4c114835f000a0ebc09493a306e2082c09c87b304760a4c19985a504821cac37388370f761fd40ba826f04c205ac1078113105a403420b8425004e2afc0828eff1586)) (q (ReplayFast.packedGroup 6 0x25c62d5842a885b10142168f6492df160c7b0496d81b2410a4b1c0ef026d25867b2857892934bf45394105827604dc082856080671ccc39e803292631c348e9907d0e0d1cae6aa86fa893f144c39542e1a10e0b82152c6f9093e2994152435d86ba28fa3dcc8fd0f722512179c2f31ba124ae15181b3122b1dd43bc8f9f0fa20a8419d46ab8236397c0f486aa8ed713247b08aff20c610ac80b876b222d17ee56587130bf616b450286031b4e245482d9019134d246653a8470922b20b42f780230a8e15ec0bf81cd21360572485c767163505be1a381670292242c22f8e9304e6292474d8e051da205bc733445f88c6117c885845d258e008c0b08a2a9217059c231890b08be442c22e92c700460584508490b82ce3a4c5248e9b158a3b4c734816f1c0d23d600992bc91d33b446f1846d1dad1a3e3478b1e8fff1ffc83648df83ba23f2150c2a107c5233e8029022916b048c27187a90fea22d2462c11b03d24a1245ac3390d7a46c23ffc5430d8e4b0c21484ac8f6f196c2dd4411a6de2cec3ff80c6856316ac368870f08461edc28f8ab302e63f7437d93730d9617ec44a8c2b21a60ec406f906705621f742088bb5012d05460a88f610bf5053607a814c914b1b24938489d92260e8a07dc2c501f522466318b0b03d63402441ca8716a207ac59b428180a20a020e3c711038d21ee88386c926d121c67bc92c72216135a436c51f17ad131e01b84c7058120b631991428a2f15dc896403f81b61e7428b8293097200fa265c4cb0df5209e0e781d120b51fce4fb8a54869711c41a583ec8fb737cc78384691e091f2e7668ed108d2378a3d9c011145d17de5d585f71019117e22f845d01664d4a3c3c2c50f0d1e7e2d78a188f2f19c415d47878e9203ea3b6c0bf16e91d160108011048518062d68929013a18047b78f690b66125c20b87f28e872bdc678917d174114565c887da8a17142c28a46258c4a30ca115c22104551cbe3d182ba80eb0cac03a472b882e3d3a394c1e715d51ad61d491d88d573e840d9469ba2da40aa347cb43024a2a2a346c6cb06560fcc09b85628d0f2f7c293467b9722438a324cb91164d0ad619482b48c270c0456044ab8956107c91046078166128c28d80948be741b421785648baf0c9c78545c7864e16541d491e3079a09ea2decf790be61372287c6170db914362878d070a1a31f2115c22b17a9165619383cd1e150ad611b82b48863068c8154251809a090a0a3c661028d04c6193825080eb15249f6405380ea014a00fc00f003e10c492d4053813e04c421480528b1702349fa410f8f6e043c7ee45558fba2f2227ec70f1565064e30c819289b3129c01344a18bae128225acd2f104e34f2256c36f0cea0a2c013449d847e4c521afc5af0c262f22165c3a9050a339c04f809d09fe022448986db183e2e3411f84a30ced08e66738555013e244a0fac6970c2208e20e3c3c10b3d055e38b8b1112c50456254936911361b1c2de40d78046067205fc0ef109e03845c581c701522b5c05f8c8f022a31040f580d719061b5c7ad8f49107e205c2f686b1192d035e0708b8b038e2b5c05f8c8f022a31048be8c7f09b2321c29e86d117162b5c0f5897d143209fc605928503ea044c5229111221a1db488186f11d86100c8a5815701ae116c21389e0838f071c070811518822b5c05f8c8f17961b640f590270d5e325a0e3c0e1022a310456b80bf191e2f2c36c800522fa31fc0f5901326063d241da8c0b04fe0a8459e40bf81de03845c581c7109e0384054870f15ae25f425682cb06ae02fc45b8a191906321c1d486d70a72302c372819106be20da165c49318fd071e070811515ae2e2c5e58005038e320c77b8c7f093a038408a8c4115ae2e2c0028bcb038e320c77b8c7f0596192c3708a9f118a3e22165c8b70db21c3c37291cb106e044c3dd8833222e1b1c2ca86791432325c13b83a91ea64faa0e3c6e1038e19247c491ca838f044c092881f18fd038607782cb0d0604540708c63109e0c9c0548a19038e13f4785413d87660fba070c13d0d060b2c07080a90bce2c2c66c86d70dca20dc3d4880515c630cc8118113261a4a9c88b8cee81c30b2c25a80e1109d12d634182cb186604f442780a915c61c3c45b84b513aa336405f86e5095a189467788370a720d7e402858b0b660d7a165c0ef0b8e045400286870d0619fc09e867b093a301416586e7106e21043d487bb0fa62fdc2f38fb718660ed47f78e808597301454c8aa715da2adc7ad8eaf1f52408441a80390f6205a61658f5e827b03bc42785c70bce1a3433d853d0d06181c58584d9143209fc98689d5186633bc31281eb02d207d4942813d0de229c408983b30e0e04a47c991110d2e035c260842708062782303cb0b143209fc986860717ed1a361ab867b8d062b8a2e3c11527c9166e38784ac87230e4434a450184b2186a256cb3b047e1c1438385cf0e5d0c7634b831d04b2197414741699a0205a4677449d84fe2862070c3271432339c99191071e16071c070801103aa067424e85010b8e12b42cd45559e163f6c0e340bf8da214fc05f85548ccb18444b746478cba0c7213cc19b04f115667e2914f04fb16cc1d98a4a822b0d8c323871101de179c50c884f0ab2379c18081c70d2e0194368811510d2446c13e464786ee0d8c50c8301177603bc37388370f52) (ReplayFast.packedGroup 6 0xa3c15281cf27d224a440c42a58de61b44383866b020620ca119c127011e028c37983ad234628d410586f90a82150c119828f052323942ab428f811e1cbc46e92a90e3108ce29f9261011e0a0c33787dd0e0e10a48bf89e2824f0eb410580a3024e08cc330825904f108ce01b80a30cde0a3c3304127824e09b41d6827105761bcc06f86f90612082a093c6f3075a082c37c85f504664f4a051c0a30de60eb410586f9024e20cc2a0854305220c2405587a285230eb410586f30df217d49e980b50f45049e37983ad04161be415286f30df24a2c05183ad146a049c5c884b71fee082c7b7884e824f0eb4568820a81471bcc1d691a3146a082c1d486f925160f9c05188cd024e172c48188dd0576445c1488021215d028e05186f3075a082c37c928b0c564a04306884e81471bcc1d6820b0df2028c152c5f527a6073c37987088147028c37983ad04160a9405f837b243e327a1bdc3ad0de6028c1d4820b054a1be418480eb0576418c1bd40a3875a082c3a980df01451d4e37983ad234628d446e81d10416027c3a9930927391d4e37986f9251618aa051c0a3219e4a021f3c9e707ce03ac5344179839a05fc0bc8c6b02bd1d1e1008523252d0c861d491d9079a475c8af81d706421c1a3a1d02318511c9e393848b02923352393c64d0916052466c47238e3a03bc4be811b17522c32390ccbb25f232f238ec94914d91c6638788948e2f14f49c6418f831e27ac50481eb1419063e488818f14f91b5e80f8c28860f42342e688430dfe4acc7f8857f140a0c1a357d0c11be91a9e010801d0c721eca34cc66100f6123a05cc0b301721a7429d464f8f22011c09d810f0fdd10c6218921886ff03bc1bf462f81521b92315c1050ad10d0e13688be840b0d0c102460f972246f2300c60114d504ae361812a8c1706ec4b646098dae44e2255c5410955143e308850e8c0f16b430341318c3204c22e2c7170b8912862d484a08c031a649b041a18e2e06822f7c2151259028602380a0823f03bc08f44ed81fe13b21b0d25b06c1151e2a38ab08b8f0d5c1d745c5815e17122e1c1250a6e0644904885f26851666995910c8aeb00bc44380fa8ae707ac87a456d8f5630a229ac493196114161e485d689871c342e34479a2361662229cc9d263d06a67378f171c22391479081a91db9110611880be835306a449e43ff9a6636d42348dac80db01b454843a7854606ca070c4b901c10e6e7ea91bc870b1c4460143738a7e167444591b9215503d66fb853f111603d477f43658bea1d6a085c10b004617bc2bc434d8afe2194319895086370d0c42b42ed9c5a38a42b68e1882df10fc0b742cd827639ba10ec32706e5086652c8df4840b013409b41fd8df61b141cd41a3803620e20abc6f70d99053610281fd041e4dbc063413999ee04e20a1c4530eba31b209eca2115a904662d68714822f30ac7ee40f5808e42aa01dc3cd064e1fda005c0f50076002c0778b691fd601960928aa680170d8c005403b801603d40a7836517a5002e00580ef1726053c0ab80f5043a02a465186d70cfa32e42ca8c15061e3f843728ae1107e205c623898d0076130c658403b8226165459d85c30b36067c04e82010e8d002e07a80ef043a02a40d1800b19022e12005c0ef25ea053c0ab80f501de0874005896b0b2a2ddc48080a90dae1b9441f88170a6a059c3708a990076473c5d3859b16761c3c2e180b1040218043a1403b9532045c47d88ff0cfa25ac05486d70dca20dc3fa8f91007620d43fe88050a6a1b8434185b30232053409e8bad00ca20443878743254e2e9a09ec683027a0fec21f87d6827b1b5c05486e5106e20c418588350ffa20f43f485730c5e18ac0a182450d4e04f41ad414d80760ffc38e87230fae1c9c3aa843f029904664b5831b1062182c18e8bac8017053c0ab80f501de087405486d70dca20dc3fa8f91007620d43fe853502ce19f43418ef702322c2445988af0b2a0b343d5929904320ffc00587210fae183c7bf843f1fae05360a68572843b2da45e98bdb1dee2a9a0d1cfeb043903d6077834705da001436c81570dce20dc3d487bb0fea201428280f515322e4c5cc8fd90a6a4e6c1a683a9050a0b2c27f81a3229e0ecc11e86da834704545d083a915324efc0d185ad20be163c360849726d103d636c86e710821f4c1a3800502ae39b4810823105960b341da80f507b90d365bb82cd21950bb61bb814e859b30540928ab6843b4e0c5cc41578d0a2a1c34280ef163645f459f414f843a1a140778b1b0bce25ac5c9814f0b2a066c08a8b6b1742466c812414f81de04ec077821d16ee179c5c9896b143a1a1458d8a9902ae053c9cb929517324e1c5d0415781de2a648cd89011726287438883ad05da2e8481282cd0dae2e9c0ab8b9885db354c7d9421d85da0d341d38385043a16541658231204228948d48bd2874f19f41d343858666466c736864f123d0d363428abb23522cfa176c6830aea2d9210eca31235230520a7cb85188e46a451d40f58d5e1a9c176867d0d061a141a386d9061a4c0c8e480050dca00e441b883d106a1e643d487bb0fd21ec41c291f5069a11e410e80f5046a1e043a98fff029e092c220871912f6235c165894088831104304862a8d171a2c4b0497f804a0054121497da6262eca3f8c0d5226200bc3f8453b8a7640221cbc39724c5))) (q (q (ReplayFast.packedGroup 6 0x37947678ed315123b2203ac227047a096414082d70606007403a8241026a115c2ed8f94826b1b44140815906b616bc1f2836727ae082c113853d0202007489a82210b5e089c03c837307a642ec04e815a80eb0a046f886d1044e14f411082d7006e0c0c12c815906b616bc00e80790ace04d403a831916e63c944ab431983aa00dc8eb819e86070b5c2d7828106ce21cc8bb8963103d089e1b38227055b01e450a422786c6089c40f8369055a16bc10580bf1626149c2868ed6855b14f4113856280eb056403a839706b5089611283cd0e0d089e1408079006e14f436888c3055a089c0098015008e0b0434a91c30c360ca431e845706b60c0c1e44227850201e429e86d11be20c7c18c82270a010c6618f82ad006e039c18c832906560a046f880790c3614f43688f7b27ae28b4235827486570ab41408df1063e185436e4329855a345218fc281055a1b442a34319806e230c140853d0afa15ec201925f048314f4368824106310ab6156804f01de0c7a156c36900f2447419482ad0b5e1832194c15912c50c7e1208136855b02fc64f428180f20c7c193832906560a0442785af24b60f2c5d1813705590a06140832b063e115440f8367026d1156194832b00f2213c29e90770b5e45dc0d1428186520c9c03c803705010f2e01b853d013e3324026869485af213c03cc0ef00f20ca419582d707961154047802708163e4c09b445580f21b24194832b05ae0f2c01b853d0da219e4046802708aa157c20186fb0af21b2437e867288ab117c03c86c90cf202341e583290656009c906836b05ae49b422a93d70ce603bc22c80a50a4e4d640c3891888bf0f2c03c832b01de04dc16b445988b219e4046802717462e4222cc08f09b10f2e16b804f009a011c96783cb20ee16bc4cc84df0946131a1e5c36905ae01343b642d7a22e0f2c03c82d70d9214f46648f650ce644440288f85017e16645ba43e78cea4fec33c43cb80f214f49e740e78fde039c03e42d780f21b2499680790652280403c83290656009c29e8403279d01e61b3836300f2207c6f886170c3228dc01b853d0da2444483683cb02b20f9c46180bf004e109c105852706d22c4c9b687eb05ad0f9e4c4826911a50f2e03c853d20da207c1b18367041644446f8857d0a1e120c612437b826e013402386eb041619c426e80bf16260c0c9b687eb0d0e0b5e2868ed880f303bc6f886190c2e01e416b803706f6009c1c8c26911850dee29e804f009a4a841bd42d7806e14f436888d313a20a3a03cc36302b237c429e857b04821d74281801d00f2229416b8303176d0a3e4698b9113ae0f2c09b407980424f5c0ac832b006e14f49509111020237c422c807914ce143c29386b50b4a09ac1c8407988b20cac29e85611be24a8488e81590eba3d942bd850327ae44441b48021003a008c268820b006e1b443a58aa108be19dc25b81dd11fa01e424a8bc716ca23ac1a980a91f122c4c68683e7051d12de0ac832b006e0d6c93a826505822f1c24a445f8e0619b493a82b888b314f4950836904da1db221cd1a1157509061b3832b02b2152412080ef0276157c36880210af624cc93a803720c10906120836701de04ec211837a87cf188476f437b817e0da45ba424186f609040ac832b24e90906077837b06ce04ec80b8023003a00440108241126600dc380876086f70d9c19580ef0276157c21c8a3706f609bc32789fb16b10dee19580ef02761b4421c81590eba1524011801d00220084120850304b20d6c0ee8f7b146e09d453b8b5886e7175444c80ef17460dca1a1c0b912ce14ec34f805c808b15a40228972854b15a4020862a8467074496e41cf8a262fc20bcc151222203e611980f9202e418c0bc4151839e0542119c53d04664912147cebd1c4a12fc75f42238d062fda0bcc179044508ce2a48023002217ca07cc53d222215f407c857a839f2e4409d845b24be14f4519417980220054929815c82a31c5c09d41278c2218cc46a40eb9032442c23840ab81fe1b74081409782ce052421f845f1d26391c73340698d4e405a032c06516d1010e068809703060eb4379820b0df200dc9458a35019a010c8d186d1104e416c03488dd0bea02ac114860f08c9034637986f9251600dc1d68a35019a010c4138097075a1bcc10586f9006e4a2c51a80cd0086028c8d186d100d2237407680eb0da21bcc37c928b17222b446d384b11ed2013c09b810304da1e5a04bc3ad0de6082c37c8037251628d4066804301461b444199117250216ec365882700d202ac068815108521f741368267012d03461d686f9006e1bcc9458a35019a010c10588332346209c46e92df0da201a407680ab0b76028c13893d327d205e41d485432152150436382930ce619e43818283004e02941b4802906860794425821516a60b3c6eb8477136603443a4824881a33a5473b8e971d1a0342066c67b08b1010e0218127075a082c8d18a350df203347b7871911b903361d686f304161be42fa93d316760dfa021c0a3024e379c1d68a35209e033402189bc819b1bcc1d6820b15a20ea437c928b0526078405f8b0d039e2ecc3418cfb1eea033494241cf948e2e3c64693d5181d049e11981270de61be494580a50ba6028c37983ad146a082c0e7866f0e0a1c1c2fa917f1031073e37986f9251619241d6820b011e028c8d18a350522) (ReplayFast.packedGroup 6 0x22a447c893b1346040c3df81130ef206bc0f0815a82f303bc09a89d90e1a1b3c2d590f702ea03c404180810ef61f040bc819313463a0444488e3035e0dac0f38a1c8327020c0408893035e06c40f08192826b2764386817500fe020c0438085026a1dd43bb87711f3e20847d59015044243642c6858f041a16cc35c85391346474c4c289390d1204640968669132108864ec80ef02ea22a447c8987024a3edc1b4891a826b03bc0ba80830102088409a88a911f243c44c3422181e2020c040889711da43c44a7413581de020c04081ff044206bc09a81e710dd088607788891146048c42c41938226056a0bcc8ed134624d20bac17513b203c40778ad1111223b45d390e103d61de43e890ef032505d60bc89d901e2020c0408221044e1c340ba8935075213544a790f1024a3aca0bac22102ea2764386822702f21b3c0788083010e43840f587750ef23e7c3e88fb723064a941f183df022608c417483b320b6445c49c83a921ee0b042c985910c4e3a8a0bacad1044e0884041808104561eb43bc90f102ea32c2115cad11f6e4a9420a8cb0844f05e44ec86cf15a21c341158c2912420ea411390f684572764386822102f21b3c078822b0b4e43dc49a890d21c20dac3b984e3146108ae4ec870d02f203c41158935121a24e445a836b10c508ae4ec870d0d9e0ea487b8227124908860bc89d911261c341d484d50441089e8ec859322bd0886078889715a222b44ec870d114622d442c81ff86fa27620bcc8b302f207fc0778ad1174e105408141ff82f2020c04080ef15a22e9c8a48cb082f305e4041808521c21dc480a8389076607fa106c0ef11e507fe4ec8193a1c21dec40d84bb20b505e607880830102225c07788ed13461efc3bc90f1129e05d620a81b082b716ac94b928110664c247b085ff193a27e20acc4cd2231051e46b81438d0a274a073c0e7118d04d6041808121e206c408ec11d1439048e0918fcc820744244d140f186f22762073c685120d035e1428ff9113502e600793f0815743844444099943a408c518408b8e862e9a034c079004a04241bf86d10a7a00dc0788099028602e41ba8103011601e4034801d01ae02ac07341038442064a073c06901de0cc409a850f0d99035e04586d100f203c40a18069003a14f42f940b98132022c01286d100f203c40a180690212007434b8741218a18440e0802702060dfc5d1842d0771026603c814301e21b4401280690212026434b8741038213441bf409980f20074078810902861b440348025013237c404580ef006e14f43169111045602ac19840998c2218641bf84d105321b72045c02502860424078835701de007403c80370a7a1b44009800f00220cc43668a37011616bc664842917460dec147408b8212035c5ba40258da203c401b8f8311560d0c1828025013238c2012c6d100f203c40a180690172007401b871109aa1d842588de708b603bc7c188ab06860c140848357004a149c15e8791014a282c0a3406981de11e2012c15901e200dc3688f8311560d0c388876109aa009405c814302120d5c00e80790962009c6f3845b00d2379c18280ef014a282c04582c101ce038c0a3408b860a0abc13583e901150566078803701de1b447c188ab06861c443b080b902860d5c00e807920fe4b6438485270d3e1a5c17e83f70a1607fc11988dd0cda0b046f8826d047a446c0528a0b1479050e078828503360d5c00e8079006e14f436881430b5e1d849c382cb09fe08848db86db05f645dc5d187010b020a147f69107073e0cbc1e8815c82871b4429e80f104fe08840a185a717f61a4c5b9414381e20a1400e80370a7a04b437885630ac22b3c8de86c9080a4da2096c2851622167c0ba83d10e060b9c345887a821300dc386876100f2007408440f1803a01e401b80f10e1a1d84084cda701de0df432d817881e301e47568005006e312206bc23d017d022e29380f080d3008c03484d080c31b6c06b839e803b01e4368907700c2022c213812d18da050c010801d021220a4427412d81de487c030907700f22dd405f82310bce04b48108222825b3e245e58a452396046c56b408b80c20564077911100c204b4026813701fe0de419f80790d7e4f5c83b86d105b6071c0ad808b0e3a2dd45dd84e724fa2ea2045c08b16c9056e1bc8a1d12fa022e135826d0116125407688ea82b3425c3788079243a0dfa096d0970de2487483b876c81170e54248406180c22852012c025011501860309111025a14f4470911d27ae4ea483b8079006e061c845874b02b21ed40ad843317aa0a0c2688331089612ac57385c90afe1f0c296869882b701848888187025a1e8c1368ae680c314f49d4907700f200dc20f8a1506ee01842d585a70abe022c09a874b14fe16cc0ad8e8303c242cc1068a5312063dac15e8809058212040778da704ee08c45ba8bbb261a179c5dc87a70f5a1ebc80a8817108217a437286ad0916139c7a98c6282b700dc0acc39111a504d60aa8fed004e24bc43d82988117186409a4061a21a04b43688037142a1bec1bb841f0a7a4ea483b807901161ed45bc828303820f9c37f895b00c1022e03c808b011a023c43d894305321bf453f413585060f9a03cc2ad00eb0d8c1b386d10a7a01e4140822700ea0da41b693d71be2091c2078221082609ac105856b04d209b43f58b131daa)) (q (ReplayFast.packedGroup 6 0x7d41d682330ec204d2119c0a501de04ec8cd8e6f1c9e194c312420986c6083c0fa80a50e2203bc38487070d2e001c5ac830306ee1ba441f881706320824993830111e208cc460881886070ddc38880a506c6018c383869716b2001c0fa80ef0dd220fc40b831904124c9c38887070d2e3d3438483bd0a0e083c0528301028a23c42ef8233118226c40348471235e09d2104c00701de1ba441b87a92196466c42789df16b107d61b1830b06ee0c0c07781f50c96029438886e9106e20fc3d4881704da0c64138831f074a0f040a288f10e0e082434b882b16b10c7e07787112196466c36885af07ca3e0c530870686332ec454c8a1d039e2e9a185c0ef02690c0e181826d017d0c0e44781f50e22053455982fba6de083c291892905cf17444b341f58dc2198209ac0bf04620b9a04cd01f20422ef2031c0ef00c6044c1bb91172335018e1bb80630baa16cc09a8ad101de0d8c60286e7106e20fc3d488170116026486588031531018e388813503ea1c241e38063017e08c439680ef05cf179c810822384462f2a0fac13516b2213c38885a91f06144436184a10b3a1c244a58e43226504d617d8b5905f60e94388813503ea286209ac30b06060bec1e092c1074a0d8c2308ad10e2203bc34e837712d223c418c82e706b204d218cc2fb0b2e441450c430b8bb22d8a181c37701de001c181869726260d8c245830d08c2301437087231f4d0c0e1e0907e85f70bec0e3800685f7071c17d42e7980a1b8c41b87a903c216cc17342fb81de0f043888377074a0d8c5688461180a1b8c41b87a9060223c40f08b630b663114173c531174e298c658922b17dd0896112842485b737740d28dca85af386c0d28e7485631b5c5d342ad87aa2dfc384429983221a6a14bc6970e1616242d98fb9196105be2b5816e851f2c6c3428bb0820f09641b3810706b508b6116833b0d062af2116cc0909262aba112d01f045901fe1df87c7044901860ce91a700c100fe03f803e850301fc8dd427f80fe25d2123c07f0b09090603f83d8847301fc4cf422b80fe45aa113c07f0e35089603f874c844301fc3ce41a9811206a2106d35f0186057a0ffc5cf0f7107d68768fb2833f260c44541758d9e42342e688430b760d541a685fa82b702f46774145a5da0e1205ec14502b605d40a180a503ea07fc0cf8c23135a03bc2d682b10e2a32ac66380bd15ed07fe4d6870f0752067c2d687610e2a32ac6638ef715ed07d60ba814318a607d46638069035d07d67ad883f1082205c3e98ce115ee07ac79641af995645f457b419f8d06321a0bac14302ea067c0528c2306c6338438881af16f608c45f28f2306ee024452f86ab15ed06be32580070c9a07d4675419f82ea050c2a289af195621441bb8a5e82eb071c0ba41998fc602fa0bcc761001505d633e8cec82b7048c67841478d0a2d3a0a2c6851699050e0778ba08247487c05240f1a27e12ca035c06b05360a7c6cb406b9af60a5c6be404980920562019c03300d5039e8108194815715b45d34085a43e0dfa041cad11a0501860cf819d00220182040c33d1a9901fe078807f106e040c03f883702ea03c203fc0ef00fe08c40a3814301e202fc165815a80ff020c03f87a901e20514040862e8107051c3d4815b0b2a0512040c7bb0f52020c04286b707160cdc473407f81de020403f80e6810305e403f80810ee6048c077890501562e9a0bcc7bb02f101fe03f833302871eec0a1407f80fe051a0c9c11320d9021e365830b0672044c5938cc9122501fe091808110821f4c3d4815b00fe0a1404384ff0472056c1d487610b5e048c142823106760cdc089830b220e3c2c60f83b307ba0ba44048a1b0ace133c06b408782b61ea404080f1010e02fc11891b9066e0c2c883819910d5021e07884410f52201419b86bd0106021c2c789aa82f303bc0a14081810203bc47f40819316020c3b9808121e222ca0add1471395048e078815b024605d67ab892482b703c408181238246274a0a2c925230623fa0a1c9bf11fd04d63b080be824720dc3dd895d024619f407789cb11fe268c0e3894082471a1446b410982761b4495d410381521ba2078c14311ae2764043817501de1c340818123021203c445488ad1112229c648880710163e7c3e089a311260ea41908761111a227c8c1867f046209fc45d40f193b2048c08481030e1a03bc0ba80f1026a05144d4895521c21dc480a89a312760ea43b089770d0626da0a2c0f1020627640918109010602040a2895912a616d429c919503d20df443341458206276409181090106021c0408145132e14e454b81e706fa21e20a2c083010e43840f587710ef23eac3e884450b1904d60418087010223e44768ba711ee07ac29c8a968247040c077817501e2020c0438081024623e44768889174e083429b81eb152d048e08189d90e1a03bc0ba86cf01e2020c0438081010a048c0ff820b027604d44c38cb1129e21bc87081eb0d56046c4628771152e392c7288e55122e24e47d58533248e0a143c98224826b04d44d48955116a21d209ac083010e02047a041238206276438681750d9e03c40418087112e22a445190d90246201c40588591f3e1dec3e089a3112643dc2d8836b111a460c11882cb117619f40a2410393b21c3407781750d9e01fc0418087010204d42d590f7101a16cc0bc880b0b1a) (ReplayFast.packedGroup 6 0x9f48df40e781de009437086970c2200ec052819b0cea379c13b849703964eec32986e9106e1ea43dd88051772432c1188335017e20440d780d920de0e2c1d98191149616cc84a8ae081b34f149ec403b81de00ec09a8647109e00ee01d809d829a03bc1b3809c807703bc972803a81670cb450f400ba70e002a04ec96b029e2c048d48c3a8007000c2d68dc70e2a000c077803b8dc20682001c03b0006129201dc0bf00061c3c568809d01662cec1c383cd0e0e0c9c077874512fe00ec0ce854f177e055c8ec40b38006039c05f409d800602fc04e80a901cd027605f823101de027441b81030329027605f82310f520892001c0d9025a03bc0548103106e165400185e7017e08c43d4901f0459000e06c8dc7025a166c001852309f9000e0778ad10e1e04b4054802501b216540838dc70b36148c04e8103106e1fd47b48b3b016208a4202815307661c1c384866f0cd602cc094890304020af40cc813b0dee0144001800d1246097c1ad4153882e07040f0878f02a507062918ab282a7311c28e8552820f0ebc09680d90b2a02fc0778103106e1ea42f3823101de407c19d93eb15790366077812d015203641d7844e81b3213c09680d9020e0d9c012812d1676371c0a981c10e1e02c42d68308838316b438781ed11de173c532410781b204b46e381530b5a2cec38780250dc202940e081ed0166041a0f6c70f15a21a9406393930e0907060968dc702a61b84052870f01b216b401280b1020f1984075860503120c2206cc12d1b8e054c2d681070e1e2b440948b3b01520a4c370851f0a36148c494880d0cc24e541e987b90bea0e0c79082d91dba06ec78b80d918b6002c17c4153a6de1c3c0a98b3b15a21044494809d219a08a2083c12d0e1e2b441d48387079a0c9c35a82b70e0e041c911412d95a203bc01286e10e1e053413c812d0382192c48787210fd62ea498991a908c61c740ad85370b8610d42738417015a167c88083d10ff5070607781ed17621a0c5c585c7038107b607786e1202608c405f85c7034104b656880ef0e1e05345b48bd317ca2a9c77b85c317b62ef42e3812c83972e145b48fa916ed07060058bb082d33ea443e81688343002c9dd40e78462039a0cad013032905e64389214829b00940024145a7362b82088c2871285037e1bc802516e902ae4ee82511c2d02667a18f4b0b0e3ad2031c7090a0e1c1a012c36300490186077805d817e08c43d485e7203e1392012c37700c20534388802500ba1a7434f80991c2a28642d6851f00c502660a6802500c2017434f869d0e22151418585ad0a3e371c031c89503410176077802500c20174031814d0e22210c04c83ad0a8a070409d830b06de371c9ef93a302521a4408880268133286401288431c2a01840a680630e2216b428f860722de2254887893f12890096030814d00c61c4401286970c224b8c11d402580c603bc02e814d08c6056c3888bbb01561b4401281350dce16bc41a8f810ffa2aec14781d915a649f455382ef15d900960778063029a118c0ad805d177602ac012809881572eec37080ab029e1c8438e8ba909ce1df4680409994320a3c0ec907723363aba030c05d00c60534231815b01de001c03083631776037c1bb80ab01322bba06fc0070e22213c5ac83ad0ec2037a04cc0611776051402e8063029a118c0ad871101de0262055d19b0dc620dc3d487f5219605e204cc3ad003a1d8422080070dc602ac41b87a9100a026454c82e716ed05e64f48b92828b213c0778007029a080c0bc406180c20f0c02e80ef000e1c445ac83ad188a25ac1a786d923961b8c0f688370cfa1ea460b8b09251a32e2030cb590e22018438481d1075a263a06fc71101de0822030cb59075a1c443838709041e01740318301111e0fdc35080df11821f840cc405d80c61c441d283c100ba05141078b630e0e1a5c7d281d700c105e60b9814f03d905160a2837700ba03bc1b183a50e220a3c50c817915761d845fb8b9f1975051602e83c1074a490c5b185dd0b66176c1b18bbb0e220bfc1fb8ad303c246fa02ec3c1074a018c388859f056e14940a28b630bb60f0499385dd05fa0e9438883f700c60adc02e80df20fe072c0cc814d0b3e07d47ac8fed0e9507d641d825d0cba47e20a2c711074a0f042cf800700c603bc0fa8b6304660c540a281d7073e0a9c05f8761041305e40f641f58e220e941e0859f00c61c4415b852483db2c2c5d88493197505360a68363061505360f6814d0dc21fac0fa8711075a1d84077837723360b320e5c7110782072c1c2814512c907b61b1814d0dc21fac0f68bf7161603bc5d886e9106e1ea41bb8e5f14e107b61bb86e100c60d8c0a687eb17761b940f688350ffa20dc10480ef014a053c1ab82fb13fa2bdc5768bf50a72123217dc7a9051e397c55d420981de0a3c1b18317029a0d8c5dd80ef014a1b9c41f881706ee08243428abb0daa2a1a173d2a71731082618c8bf716161b54538414d84121a5c0a68b58841305340fa87110e0e0f04181414d84124dbc10781f500c61c440a68705108617442b79333018e097405f860105f64e4a119d36f041e0f045b193270b8a0f3a0a6d3330d2e0eb4104936f0e22053411983f70e06252c4c0884e84670bf418282e684130ddc10483c103ea08cc181cadd16b108ce077871100c608241e0812906c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c756417d8156057409f84630e0616cc36792ff0da625f411886c10dde1b4419d800326361e9c0ad8fab212a4ab4756415381a602ac36181530af605f46a9415381a605741b3864b027e1b44369900d004605949f7818a815700e46d08d2f01a604fc231815d02a6113412e80ab030a013430e8167121e035403987310e723ffc3928199052606746cd821f055e009c08081a19aea12d469e81a51ad1067614982c30ead066602686d30486084c9878d9081571b0432586430c3a059c01c86d31a3635246a68d45218e0b1439887331ffe1cf43f2824b1a8e084c0cc80ab05be21fc6a841998072352414982af1c2e0f1486184b90f9e35420a9c64b02a506563118d0c82d31b3c06a90c70e721c9417a82c70586233c61a40d38da21b4c069415d827e05742428dbc82bb04fc136849082a71b04175413f84da029409f81571a6504fe6d580a5025b11d469740f78da211fc424403b8dde079201cc03904de34ba01cc03b00721bd4360815d02d221c407b8261207d03de01d80a501ee11d40ae80391ef21bd40b485bd2602135c83580230d86054c09684f714ee1b141558a7926ee0acc01886d1002a1b4c09f83f910e2187437b86ef105a18fc6ca872b1ad615c46ce40f782ba00ec01c8f790dea05a42de930109ae41ac01186c302a604b427b8a770d8a0aac53c9377056600c436880150da604fc1fc88710c3a06546cc8d4d1ace18fc07b83f11b1d054e0ae803b00723de437a81690b7a4c0426b809102a506560ae803b0dea00e40b485bd26023de46d486c10d9e19cc6d7819504c60b546d686671b3106560ae803b0dea00e40b488710d8240fa0b4c2710da200ec2158157014905761388dbd007602942378db282a700ec01c81532546029413881579b5611d46de4031806200bc6c0415384de00ec0528271028a3df41ff814f829e18a4696414f88ce11bc69541459a7e34ec2378d18826b41c4382403b807604b604686f7121e022413882691b3a34fc6c488c30536236201dc2710da21b4c01d80d38276466c6a9403b807200ec06186ef01a604b47da89790e0904b6377845108922e22069c4f9275500ee368800300764bcc1bb86ef0d9e034c53b81fb22de2dd2069c6ef213e421c383403b8da2000c0698a770075034e1b3837700f6059c231803905d21bd436786d10da61b0c130826901a623940ee81d50b3a04b4001815b026a31445f08b9d194e334c7b18af4826b1b4400186d30d9e0f4437785b5174e32c461485c3160904b60ee84631aee34c46e08d931b0e40dc01782150e661ce43c1881d013a04b2069c1670da2000c36286f70dde0a4438481db1dca075c09a80d31a46356c6b691211af1034e0698d1d1a3e1d6469240d3805e01c43988fff01a635740a287a481a700bc03887311ffe4d446b78d6501a621140a2c6cf186a0ed463241359a5236946b98d8d1afe40dc01782150e661ce43c1881d025b08d4342865682431bbc38441198d9e1b440018d1280771b3c56040398d9e0274309803b0dea1c5436786d1013a0ba437786d300722ecc6818c65116a29cc1b38bf91ec62c32083c2851d590276368800280771b04046808f0cf2221201cc09d007200ec083409d8076000c65e921f06fa16ec96f864b0139041e5e98a4d000632f4386921d014a2b8465880ef1726002c65d409d800632f4367898d013a173442181190b7617ec925834d0216057204ecbd3014a293465b816f194500ee0018369197900e6001837d1979002e72f8c21039d000e04e8039020621043e9800b0b2a009400180ef01b200ec42940d982422ec201dcad322fa311c65d879b167d00e601d800301de041c01c80ef004a000c01d8bbb00161b84373883710821ea43e980d9059608f414283a9046213fc36d83b3025a04d44be8b69277e4c0c5c24135a3063eec5e1412d954e2ea48098a9881b3009400180ef00762eec37388410fa61b849dd812101b22b6a090d3bf12162e1206cc0d922fa311c3b38b3e81b345f40f58c46807303bc01d85e7017e08c437080d92026088a005c0250076000c077800b0cc600e2083cba719622fbc6808afd19fa049432691ca80731b84083803901b32ea48be87208073041c5dd86e5106e1ea486580d910821f4c41a87b10f7600e4623814517a5041e5bb8b69277e41945c24039a2fa3fac06c8bb9154e00e4563400b81de002c02ec10300ba20da073c103106e1ea4147901f03b1002e0738cbb001603bc5c98025188e000c6588103106e1dcc6558ae1182a2dbc99c40e786ce03bc0a78bb102423faa01cc03902d101960f5878f04fa253201dc03b014a01940a68007020620fc40b80e715d2009400180ef0dc214d48be812d188d039e077896a80cb0194081883f102e000c01d80a5004a1b84077813501ce2e9c9df8106826b009400186e101de32c46238ae1025b07ac083c5ed0a264eea073c065020620dc40287bb0f521a5c3088feb024a039c54385950cea379c55b8277092e407c8378231076602fc52588110b6642540d740e78dc203bc34293ba80cb03bc08380e717a601947f540e7820e039c077802500061b8436c86e7106e1ea4221812d27761a14441412d8dc2041c01d80a501de1b6437388410fa620dc3d480e707be0ecc9dd82970ece4a94543410781de00940018ba7277e2da45c286d9229e) (ReplayFast.packedGroup 6 0x358c02c82c9000e06e40198483090e36ac6dc84e9048e131401f8d3c806736f40048dbf0d9e36cc8d2861f013a3432018c009011d006601c86cf00323682004c009013a001c01c86cf005a09946d08dbd0062121c00cc0191b7100c66c88dbd0d821b3c6d98645032900b61398006801300c4003803b00721bdc01682c106ee099406e88d3052606040b38033013a1bd437786cf1aea36846b18d910012368c45085ff025d00ee1358006805b001c38f80070062061c04e803b007a0274016403d8072350c4268d4880771b3c36886d30d1e354a018c09d000e00e437b86cf0da21b4c13587ef05822884018813d1a86015c6a44033813a001c36786d10da6062413581830fde288401c86f705821b3c6a18d4900ae385a018c0070da21b4c0c3813a800f001c6dc80490d620462016c6cf0da24c1c65e40198d66344a003cd2f007236840038463005a00ec01880d5003201bc39c881d0e4a192c2488d85007a36dc019804d00b61aa46df8f4d10ee198c3f88d9a80b71b3c689935b01523d446cd404d88c618741a286550d5236fa01ec02d007636ac00384630062035403787330fb20ff425e841a8077001c2318019121e00b401c847f006600ec6c28d2f1b4236cc017885d0e621f7c02d8db70802273401e912f0c3a23046df87030099016e01c8da11b0a1bdc98584c9058234f405f805a807b001c2318d2f007236840168d85005e217439887df08fe36cc019801908022734897861d007a36fa02dc6cf00af0a7c5ae403b8c961b0417186410075001e00c864b005a00e436086cf014a1fac13a805b02ce015c25c812d1b56132426980070ce618fc0a2806b1a5d015e00c864b005a00e436782750fd6029436086ef0da210ac1f684f70c7e14ac07180070ce6102c4408f78800f00e437b82c10d9e001c1c7805680b71b3c01686d10da6016c21580bf233604ec040405b805a00e400c864b0d9e09d43f580a50da21b4c038863f029e415c8cd805a80e3006436787eb014a192c01680390d821bdc320807300e20b04697930102ad01ce32586c1000e34bc33984c902ad01c605280190c9600b401c86cf16ba36146978da1053e055c2698d3c80af015c5ae406b807211bc1e28d9f053e360a02dcd4f08de346a02bc03900d634e469a82951a6d00f617184fb005a00e436086f70dde1b3c36886a50cc6000c38483531ea2096c15c867900262d740ac806b1a72016c69a403b849e095401d40338032192c016803c803334bc0388463006600b46de8d85091212146d58073005e00e46d0885d0e621f7c6d983fb0e6a035402b86c3058a15d400c822b068e36fc07987031b7615e42788165044e41d40a58d62811f1bbc38240719a5e00b46c286cf005a36f4330861d00e218dc319803309ee015c01c8da11b7e364406a82c90bde1da43c5878d1a7a1fb407192a9260214ac6db8dab097245142778d9b044e06d447e40719b7a029401c86d1011e3612019c033005a02ac038865d1b1101c601980710156118c30e80391b7a34bc6d08db3091200bc06a8dab00de0fec39887df1ffe111c2798dbf0c6a364410a80a6815701c4019861d005a00e436880a51b0a36f4697808f9b4236cc2348dab0856134c69e876900e7099c6c84071806636f437786330e0d00ce37780330e11016e68c87f11a6d00f601c827480671b043778033011a023c05b867904f500ce6de802d006600c4367866108c6121401e8049009b36146978da31b6635d406a82c7037601bc120873909e613ac3928dbf1b6e232443b8d9a809300e46d0403d807236843678661090a36cc0168033009200c60188d2b007a348a024c02d1b0a23042fa83eb09721b3c33084630066012469e85e31a5e36ac6db80d500de07cc398856b0faa2e5c2c1849a80931b3c330846301fa1cfc39a80cb1a5d00ce3678dbd09121982016c02d00a203dc136825d0d9e1b04322809d1a1a00cc02486231b65012612e8d90806709b46de402d8da2000c069836706ee00b41d9804d02260574325813f0dea1b1437b86ef0d9e1b442488049188e2f641da8c1b137207f4019839c80934c1c02640338dde1c1c38489650a2e062a016c25d009a034c0b3815d121e192c09f846300e605fc2488d2f01560d9c6d18121089615dc0aa87a31b7635d46c881bd0072368406a802d00b601c439882c50066459469e80491b6d0486806802302c902ae0bf81670d8247e432183671b4644b423186d302ca41743a280e305260682039cd911b46013408980d302ba243c32586c100e627243214073809a034c0ae813f0226243c32586c10d9e12440c584f701da0b944848675000e34343108dbe809b034c0b3815d121e192c09f84630072097402680ed030a05fc2488d1b1a9235146a084f701aa01cc2fe87311a963ffc17289091aae4d746a3404d82ba02ac069864b027e118c0a98121092205f42bb8da30d9e09740c5804d06ce4bfc369897d02ce00e436286f70da20c6c71f8745073a0a4c0ce81991b2206946af8d611ab20f6c8be8168834b1b3c1a4848b17f1067601c819c82fb192c36986d1201a008c9f7817c833b349c6928d21001234720ccc0390332357c6b891211b15066606a80730e6e1dfc3058d590bfa35ba0bece8303b642c2090c12102a70574055813f02a61c0c0be864b0d82124451c8673000e)) (q (ReplayFast.packedGroup 6 0x483b803d006700cc539403da23e108c2d78fdd0ac2006c36585c1158100ee0b9932d005900ce5d98bf91a06336c4588b0c802f3aec74f85871d6d00061b380ef084616bc00080110c5500060778fdd0b5e108c0008137008e215489f84dc8003005c081883f102e20dc3d480a90b5e108c92d80ef20ee00cc28485210a32147c1b380f506c600ec00582b50a0a00f407784230b5e022c158811304620004022809f117900f604989f70bd900ee00b80330a3e1424081883f102e0d8c58985ed15a500ce0198423007316bc07783670c5500ce83b84230b5e135c253925b10aa00e401980770aa100e63658923008e16fa019c0070b5e108c92d865d22020d8c12c84d7269a184442a86cd0a8600cc19180770136027c1694033840a3f7200bc36901de41dc2d7842306ce3f7401986490ac2043c152868d17a2403400b804704e2099c15686f317f900ce0199077063900ce1b48eac802f14fc2a080ef002e16bc211882f021d005e00386c701de16bc00b809b2575005e36390770b5e108c00b80ef021e011c1b080c504aa17e447e9316802f005c0af85430acd00160128005003300245e14005800e00940778003000a00645b48927006616ac387835717b63d6c41b87a9062e43dc5dc90cb04621a8c01680be806700640528bef154e07ac10d8bf680330094004400b803233c41be800b14bd0066019800b06ce297a005c15b00160064678400b95ee050c08d800b0bc22fa401c81e71f5a43ec81386e70daa49f493d8231058e20dc41f8311062603843b9876302e209340e281ab032e41443b7401995ee050c00580190076207c3db803c8077002c0a1846301de059c3db803b007b0da408d8be5198e025c675403b86d2054200cc01918a6050c08d80ef02ce04ec65583690016079c2dd826704da09c472e8e5b1cc2085401d830d17c900ee19c891d0f5a10643bc824d036500ce00c800917c9002e67780390286002c6708af703d6056c289821b19e2017c2f688130f52308c1da902317ca046c1b58a5e801733840a18af7006600ec0ad8cef00160df452f403380662f9201dc01915ee00cc01d8beb001233ea01dc0190076315c0048bc08077056c01d8be317da07ac10d403b80320024678403399de33840198039079a2bdc0f5803b0cfa33e42eb81468077001c0ad8513079a0c9c514905b0b6617a440d87d30ece2d3435a89ed043a130c31d8452807300646294033803200cc2ca8cef007600e433e8c54807700cc2ca8ce519dd00e60ad8103107e205c289867d0bda07ac57c403399de056c081883f102e00643428b33169642045414031800e4e7a00cc379004a33c2004c01900124f9a00cc0ef068e002400c8c4d158e001436c8b851dc2311c0188c591eb639b441b883f0226201440b8fdd08620294629853f220a16cc7dc8c6280630d1c0048ac7170a3b84623895f000a1b540168a3a80431864010828b065a02cc9b3914c805b18e430c8021002616b43878aa30e8e127411f8111018d00660048ac70db2006462380ef170a0c347d8401998c616bc83b80a50ca600cc0778b8480131b6400480ef000600642d7802d0dca21043e9803100d20d5c06c8033a5b6472a018c009003200b437080030c3a00c433080331822472a019c0190006002430e86e1006219842118463005a16bc0778bb1173200cc88f807b017a1544284851f01262e9a019c3470dc20dfa018c009003200b400180ef0c3a00c454c8b9900663f7408980390422287201cc0030846006c0c3900c80672e642d7861d02f20292018c6d9068e00140048019005a1b9441b87bb2026472c118803119b22bb42dc8c1d05962bea018c019001200b400191cb02262c9c30e8fdd014a117490a402d800603bc30e86e10c96193432880a5084641dc4be8ba90daa00b45384019817e08c407780090032404c2f3401984621874370902112f9002600c864b068e001401892e125aa1a5c0018611121e4bac6f38253001201a46f8853d15ba0cbc1cc839317f61c1c7b286f1034500266f3849725aa094c12292e1000603bc7bc8463001200cc54c8afd15da3d6c81088370462201405f8c910952056a019cf790816000c07786d900662e64667830d03d649ec0f18a57076618e44128869149500ce00180ef006600e2004c40b15a200247b24039974e1b5453188250c723d92019c1eb0ab100c60778bad00062c1c32586e11a161fac2d1907708461b54536802d80f6300200cc347000a1b6437288370f76006480991cb046202fc0168b070b7230bc1658b56805b0d1c0029013046202fc8e581130db21b9441b88050f76000c97588111bce16bc13b84971ea600b4611910d03b2307413c8c91185100b634b90790ffd00661a380ef15322eb4002801900ca2e9a00cc00504f20a3a004c423021a045c08f4007805a006400480070d821b3c36880311b7a01ec0bd8d5304ca190c39140318012001c36086cf0061006600480070d821b3c00c802d006336f43f582650c8500660168d63007236840048dbf000e1b3c3618dbd0d5200646d9857d234a187c686807b0e4e29c200cc031006635d40e8800701ca1b3c36980091b7e00e46d08dbd0d522ec448780670a06121c063803b00f61c8c38e81770ebe1d9400c80cf1d5500ee00486c104ad00ce0048dbf007236846de86a908c6) (ReplayFast.packedGroup 6 0x2b02010c021014a2c340038d0301de2ecc63289db0b6a02148e787ad10362b04043810707c1023600580071a0603bc5d98c35161a04bc01f93cd022632f42d7910d0532336a003cac1000e071c756408381de020c5d94007811a001c5ba408d81de2ecc61a83ad0e22002c5868b750ec2020e2e18cbc80b302245d9405784e63b72022c2a3122a3f02021ca73161a046c02185ab0106011461a805918ca079c02b892b16b9015e1d48056808b002c2d5811b2046064494287a70f5a079c80a877918ca43940d8829d008a2d72041c5e10105010e2f080830085022e5608ead022a2dd2021ca730016022c61a8ac100862dd2045ccbd161a046c7f14089986a0c3c5398d031a263ab45ba8b0d118a07a408d800b067216a425487ad0ef21fe440b81ad039e0634052917500020c92042c8171a0617942898d1280e301c42f0868516ba021401b9387142d00de58680ef176601a465e8125006e002c01f828505a23c2c1cf86cb057d021658680ef17663194038868516ba01a465e81250bc204bc1d983df142e1f349c387a900163edc01f83cd17f101c6681868516ba00dc02d8a1680870ea402d403d87662f9a01ac55d10b500a684e8042803f026c1be801f243e210c2e68da70e2605d40498071021605aa00fc08f1b4e02b46d380ab003e0de4058852305c2147c05285ad06fa023c6d3864b0e261abc1b492df0272099c044808d0052232c46d816f11a100a6047851f014a203c2d68523007a12e41be808506f2007c568800b01de1c4c2fb89e50ba224a48d090f9013a45745c88105011600a403787cb1bbe025c6e282c51bae1f6c23988470ea200d424c8f32813b16b4050408d803e283a01ec08d0079022604786af010a02740538089007b00f44f240b1803e2862056c03b0157487c32d874e814f029c3ed82951dd5029e05384690fb60a5477640a79bd20a546f9409d8d5e02746f4829f1b9d02767c7846907423bb2047c2731b4d022e07783b1015a42ea00fc01f010b09b46d3403b88ca123c052401f803e09c46d3401f8b16007c15d83ab0e2a00ec406803d95a217440ff403b9b4e09cc1be8369007a487c052865b0b16007c1d5871513ca44ac232852301da099c40790b90c960de406480af01620a4c568800b0e26178401d83a902520f5c59a81bf011e28c4042808b0431023e87c8937011e02ac04e80a719aa10ec11c40ab83ee1f2a053c09d087e4c1204ec7cb05b605b416b408f842a0b3c6eb808f05ee08843d0878d2622092421e82d7144500ee00f83ab2069007e2c5801f0df216b42d582b90f22369c01d837d0cbe029c04e80e30126269c2e6912a814f492c2e88092813b027405385cf23a613ec30140a7818e23f4913403ba4824dbc21588b9248202949b78da715a211940498633024e18c431b85cd145204ac294803a813b037c7fe409b86d20df401e401f86fa162c4f285cf0ba2369c1bc871515a203bc3898ac9010217dc98481f101c61ee409184630a56027c082801f06d2058a00fc4632342007c5804097837206dc73b408b837607e2042ca231d4a0d240c889ee81031a04302403d9b4e0de45688713010a09c413680a50102209c045836522c2173c2f891a312620f5c46e8097007a1f8c021842a812f02043898379104e022c8b080ef0be20ec401e408b8102209c1bc8085014a1c4c07792df0982369c139826704da09c4568800b234628d410388dd01da0c1c42588bf012616cc2f8808b0226183c027804d00ee042426d8671157638d45a38b1b0a7211dc4d986df0f0d024e2fd91d281171c4c0408379010a03bc96f84c1104e081c07683071b4e09b413980a5117e28d48d188dd04e2192c568800b0b6617c40268abb0126022c5838aed02de11dc4d9829f14f5024e0498b9908ee26cc179829f034e200458a4093952a2a340b78a9a811f2bcc554816f161d022e08d82f281031c4c1bc808501de4b7c6d3827304ce09b41388ad10116023c2d684d30a46146c2ff8dc900ae174485c87b905760ec40408438803f16b433b8679047e1b1c419801e810303bc0278081051201da047c379010a03bc6d3827308560d5c80b81610c1e3092045c713156625c40e940818172183c4948ab2800f001c9d6407b800e429203bc007138101ce003839a80e3001c1a6406f800e132a035c00706950196003866480bf001c7bd400d800e003202dc00727450166003919080af001c82f404d800e43da023c007081101160038f82807b001c37d403b800e1b32000d21f000100ce32f900c800303bc0008033008a008483b8025007a00243518b68806703bc83b8001007600cc022c001008a3f740108133022641dc012803c808b2b04003911f0016008401d8fdd0266044c2d78f8320ee000401e803f961a04bc5d99285186900f60048c05177a3abc5b4403b807a108c89186c7007500f67ee85af10da011c077810e8043001c88f800b000216bc83b803f007a00940a6802121ee066c06b80090916125c5f7860917b500862d78423000200fc01e814d24b60114379802106be0004012837e809300245124045800200fc01e814d084616bc2b086cb015a01144cc836107a21c1c384866f193a0e8a022c5af084615842a186c71fba496c83b804726c61c7c25686970aa100fe00384230b5e3f749d1870f26e60ea4050403d81de))) (q (q (ReplayFast.packedGroup 6 0xd02018c469014900ae23680a4805310fc052400b8b42002a012c4a90015008e257800a8043152c005401b8a9a002a00cc5a70015003627a80f08013101c01a40078b5e068a002c13b04162c4c8cd8e56800300040034003958200060008005004a000c00c84b9008a040c41b87730f5200240068b59172a006c54380371576046c0f3833b227a06cc12682a88037000400c8009000a2d640018045004a2e540068103106e1dcc3428b0b004200dc55d400d800a01fa004c00501de0a3c0018019008a040c42087d3107e205c3b180a9004a00240008381000a006c005800d15a60d9c01f400d8462000c00c8045020620dc3d4833b02260004193881f00461b1c1e68b3b06ce003493a4023800608c400c8045020620dc3d481930675006e00180ef000a0d6200cc0051431000600280030002011450c4001804a000c00c8001014a040c42087d3000a03bc1d88b9501ce016c00d889105422d6a00dc00515a600943428883043500660818061106d0016077801b000a0174012801b0012088a002c0250012008c00c800480474cbc4934019805600a414283a9004a000c03480090de2475c0cd859f003230145f78aa709160ecc2b9400580520a141d48005004a000c00d80bf001208f411b80ef0aaa2f3c01191d703361b6c00c8049154e122c01e402b875222dc001400580360014021884e8053006c4274005800a040c41b87a9003603bc03885e68037006c0018001008a01d4043823d046e02a41a385af01de0974134826d04d600a492e908b076e06a44b9402980060114054801b0002029403a808704d609b470885af004a03bc51a80cd051a03b4014807a8037000c2d7802b008a000403a801b012216f401c8367006100e60018045068e00040528819117e099c138884b0f0e11da018c0030b5e00ac0298031008a02a4000802500fa03943028b1300ad006e015805300060114081883d0f9202a400080a50b5e03bc01c80870c56105c23d8437003626cc1398e448037000c00087ef003500e600185af00560114000807500ce00e41b3801a807302942de89b28037000c2d7802b003600c4022800100ea029401280811626082c47491db026900ae0298003008a040c41e87c901520d1c00080a50526142401c8417261211f40158e451c5e099c138802f1c6638dc10a81c301f500ae0018001014a0114054805300ea00e420b8509020620f43e4847d0b5e12e414983c500560194999805e80570a4c25c80030002029402280a900a600e420b8509020620f43e4808708fa208c39f8785005616bc018804d09920eec005883f102e20dc3dd802501de2c4c1058eb90bda08d410b805880cb000c02280530062000403a8087007203a43b085af01521b842918065014601ac208866080d723ac27681de80cb014c001801b008a000401c808701d216bc018804d09920eec00580a9004a1b8415a89730fba009c07f810100ca19844758dc3013100e600180390089014e001801b006201140008075014a16bc01280ef001e00440298429013e0fcc15284df09ba15a42de86cb00d613d403780d10f96099c1388b130e5e148c27685ff11be17e202fd25b133a4cdc20e89c68063000c022808904b24cd404284290842248c379803101520004052802501de022c043808d0aba04dc845810902020d6c1d9909d011e0b04984805e811f0094174827107de23ac51d405f84b20d6c30e82b904ea0b7402f83c9117e212c23b88e909c2025c140408d800601140008075266a021421484211246022412c808701161bcc0188103106e1eec2d7802501de17cc4b98a4f0a8627144d2827104ee0b04984808d06b60ecc84e91a1143a41bc518408d814a0094106934902be073447486031625022e0018045010a10a437980310002022a044c003010a10a43798031008a0004044808b86ce01f2044c087000600040228075085202a425c82930dc21984052802501de03ac708930900f639141e281df211623aa043c00306ce0112042c6f3266a00c40018045010a0ad40438003008a000403a80a50b5e1b8495085690c721b2c949866100d5021e0018045010a0ad499a86f3000201d4308801b24e61f1404f82710581021600180450b5e03bc88e85690c1a0d9c08240838a7e002a03fc0ef051d01c605f83f509c901665d38c2921ca064457e404580020012021c595000900fe5ca8abb21fa1ef48fb81ef01b60b1c4a69385039216dc03f4037a36a04c431c4031905602fa016c001143100860f3811b074d001e0168043079a00c4681803f19b6008453980ef17662c3408d800718ca079c022808b16ba00dc7564043806200840778058807f00840778bb30062022401f808b001500fe0188d03005a008453980ef17662c3408d800718ca079c01f869b008a0c9c1e6818d128e2d72018c02101de010c5d9402d8042001c1bf402196ea0084568800b0e1e2c340168083006230d2016c02113b600b4756403180622b02010c0071a060084097807100020294586800718ca344c28993b30bda0bc440a8b5d0cfa1f9c0348d1119b6204425481151a1a1fac24f819e80e32c340778bb3197a04946898ac10cfa34449c3811519b6218461a40218016001c68180ef17662c340978021197a04940388cdb0d760c92038cd13000e01c44da4021811a002c0108cdb00d2) (ReplayFast.packedGroup 5 0xc00c80010a5e0504009800a800300f4133826d00ba00641398011000e000c02c80ef007610a40048077215600b401e826704da017400c80ef002209cc0018059007610a408480770226007c0208039008e04e400980c1000219ac0178057005500660038039003e011c00180190ad2158c00984290d8e1b2c05a80c1015e030c29787dd045e000435288770506025202ec0030072011c01e8011027209cc02c801f01de01840398019002601746124061800e00e400f80470006158401d808306e2004a02dcf110bd63c52025c02b1dad0116022805b00961ca2018cf0f1bea00c4788402b9bc600ac7684033871a0122017c03b01de39ac00890570006007c02182711c163bf479f8f131d2e3bbc79a82c509d60354017803304fe295c0a587888067004474b816d00823b5a009c03300250016019800480bf00cc0c74001806624c4000405d904e000202dc0330fe501663a7800080af00cc5894053a5be0002028c03306b9012e01989f68093416c00040478e1a0002022c0331899010e6d38000808300cc105401d800e020c00e8018807f001c001910b081900f690f8000805300043a780291da100e61b48000806f197c000403386f20002013c00106f2009a00ac00106f20054013c685031d00860038e472422158a00ac00106f203bc105801515761a14000837904160da40018021150229ec0a48e7f0e1a04e2010c00101de0da40018021168a2e9c6798b22804300041b4800301de2d1c59288b11635005600083790276395c50382f1188e01b47c6811c800f000437886ed0002197c0034013a2c200dc805834080230df4000400f8cb60002003c79f000e003c2a085ab0b5e000c2938010800f156c00380010abe16ac2d7800306f20df410580130cbe09cc0108c2480274cac000400f8002000c2b0856525421bc4077800f06fa145437680118002197c139865b08ba00ea007ccf500021bc400783ab04e21bb2007c00104da1bb2003c001000600541f986f1000e19642138565008200ca003c00107e616ac3788013001e00440038015000600e42b28041004e4a4422e403987e6014402583ab0de209c43768000804f013c011c527007500862d7842f202e058407783510045002e041800b0ed64a8200fc01f0001006e010800b0036009a01bc063068100b6012800a8007000c01b401da37a1582001c37d000644343788599243a196c01c4003800600741be8717005a1c3496f84c0805b0df400e80ef0006425c0a886f12521007600e802c807346b4888800301f1008e023851480070da403c800280430084011800a806f01a40014019810600642b1403589f2)) (q (ReplayFast.packedGroup 3 0x14bc01a80488013001c009801101de23d400b85430012015426e4017808e001c000804d01de004c0088b91001e0fcc08480770ec2006c019800f003e000c077801300222e4400c8047000e000402683f3021201dc2b087610036198c25c8041007e00e4010826d04e209cc00e804b002e4c24012c0411c6a2d1c02d82ed01fa1cec3ca91311d89007600f801100ad006e000801b0e0602ea00dc001008e22745df8706803303bc0098011172223d40078007010600741f980772156009400d4013803e002e00180110072008413980412342001c0008047009a2aea000c0530086017401e826d04ce001c01c801f008e) (q (ReplayFast.packedGroup 2 0x183c01140018032004400f8041001e00fc13980070002011c0268009000625bc025802700a1000e02380070002013400180ef0972006400980111722007c020800f007e00e4010826d04e209cc01d80310a5e0034965806f006a198c00b838d002a01140128eb8802b010471a801500be00a45af40178076) (ReplayFast.packedGroup 1 0x3bc00f800100220012000c043006e007c00080ef002202e40054001801e00fc13980ef0022004c00f80190006000408090ab256e013c297803a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29848 : (runProg 6 (evenMask 217) (s29848,get4 s29848 0) p29848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h50 h54 h64 h78 h84 h92 h108 h114 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29848 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,(R Z4747 u78 78),Z802,Z802⟩,⟨(R u1 Z1672 1),(R (R Z5515 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2504,Z6861,Z2504,Z2504⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z4928 u78 78),Z1054,Z1054⟩,⟨Z1847,(R Z5714 u120 120),Z1847,Z1847⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7200,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4292 u50 50) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),(R Z5038 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z5840 u50 50) u114 114) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3247 127),(R (R Z7628 u44 44) u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4544 u120 120),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1447,Z5344,Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z6370,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1743,(R Z5556 u120 120),Z1743,Z1743⟩,⟨Z2620,Z6926,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u78 78),(R Z4082 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u54 Z1089 54),(R Z4952 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1899,(R Z5750 u120 120),Z1899,Z1899⟩,⟨(R u127 Z2868 127),Z7298,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z455,Z4343,Z455,Z455⟩,⟨(R u121 Z1268 121),Z5211,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2069,Z5970,Z2069,Z2069⟩,⟨Z3323,(R (R Z7792 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u78 78),Z4608,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1498 u125 125),(R (R Z5391 u50 50) u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),(R (R Z6518 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z4836,Z907,Z907⟩,⟨Z1779,(R (R Z5602 u50 50) u114 114),Z1779,Z1779⟩,⟨(R Z2660 u123 123),(R (R Z7027 u44 44) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4114 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u118 118),(R Z4979 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u54 Z1934 54),(R Z5783 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2951 121),(R (R Z7419 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4399 u50 50) u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1326 92),Z5273,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2117 121),Z6102,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R (R Z7837 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1583 127),Z5435,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2425 u63 63),Z6702,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4881,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1817,(R (R Z5639 u50 50) u114 114),Z1817,Z1817⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z7124 u44 44) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4254,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R (R Z5817 u50 50) u114 114),Z1977,Z1977⟩,⟨Z3071,(R (R Z7497 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z543,Z4462,Z543,Z543⟩,⟨(R u92 Z1423 92),Z5308,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2183 u108 108),Z6202,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3434⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),Z5479,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,Z6786,Z2454,Z2454⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u78 78),Z4771,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1695 65),Z5532,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),(R (R Z6870 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4059 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R Z4933 u78 78),Z1064,Z1064⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨Z2825,Z7225,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R (R (R Z5043 u50 50) u78 78) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,(R (R Z5853 u50 50) u114 114),Z2030,Z2030⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z7683 u44 44) u108 108),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4566 u50 50) u114 114),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5357 u50 50) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6394,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R u65 Z853 65),(R Z4810 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1756,(R (R Z5566 u50 50) u114 114),Z1756,Z1756⟩,⟨Z2633,Z6939,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z317 7),(R Z4091 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,(R (R Z4963 u78 78) u120 120),Z1104,Z1104⟩,⟨Z1905,Z5761,Z1905,Z1905⟩,⟨Z2885,(R (R Z7328 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z461,Z4350,Z461,Z461⟩,⟨(R u121 Z1276 121),(R Z5219 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z5994,Z2078,Z2078⟩,⟨Z3333,(R (R Z7808 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z663,Z4623,Z663,Z663⟩,⟨(R u126 Z1535 126),(R Z5400 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),Z6606,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u20 20),Z4860,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,Z5615,Z1792,Z1792⟩,⟨(R Z2665 u123 123),Z7051,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z4986 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z5791,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z7442,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z503,(R Z4412 u120 120),Z503,Z503⟩,⟨Z1358,(R Z5282 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,(R (R Z7845 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4678 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R (R Z5448 u50 50) u114 114),Z1590,Z1590⟩,⟨(R u127 Z2430 127),Z6719,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3613⟩⟩,⟨⟨⟨Z156,Z4002,Z156,Z156⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4886 u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1822,Z5661,Z1822,Z1822⟩,⟨(R Z2745 u61 61),Z7156,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4260,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R Z5019 u78 78),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z5821,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7532,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4482,Z547,Z547⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5321 u50 50) u114 114),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2188 u108 108),(R (R Z6278 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3443⟩,⟨⟨Z771,(R Z4724 u120 120),Z771,Z771⟩,⟨(R u92 Z1638 92),Z5484,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6802 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z810 u78 78),Z4780,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1703 65),Z5543,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),(R (R Z6879 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z247,(R Z4066 u78 78),Z247,Z247⟩,⟨Z1075,(R Z4939 u78 78),Z1075,Z1075⟩,⟨(R Z1868 u108 108),Z5736,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2838,Z7270,Z2838,Z2838⟩⟩,⟨⟨Z436,Z4322,Z436,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5051 u78 78) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,(R (R Z5858 u50 50) u114 114),Z2044,Z2044⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7714 u44 44) u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z609,Z4575,Z609,Z609⟩,⟨Z1481,Z5374,Z1481,Z1481⟩,⟨Z2323,(R (R Z6434 u44 44) u108 108),Z2323,Z2323⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R (R Z4820 u50 50) u114 114),Z864,Z864⟩,⟨(R Z1762 u114 114),(R (R Z5573 u50 50) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2642,Z6959,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4098 u50 50) u78 78) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,(R Z4969 u78 78),Z1110,Z1110⟩,⟨Z1919,(R (R Z5768 u50 50) u114 114),Z1919,Z1919⟩,⟨(R u54 Z2894 54),(R (R Z7373 u44 44) u108 108),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z481,Z4364,Z481,Z481⟩,⟨Z1282,(R Z5232 u120 120),Z1282,Z1282⟩,⟨(R Z2082 u120 120),Z6018,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3351,(R (R Z7814 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4632,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1547 u78 78),(R (R (R Z5405 u50 50) u114 114) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2396 u78 78),Z6634,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R Z4865 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1797,Z5623,Z1797,Z1797⟩,⟨Z2674,Z7070,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z338 7),Z4220,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z4995 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1961,Z5798,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7470 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,Z4434,Z519,Z519⟩,⟨(R u92 Z1370 92),(R (R Z5292 u50 50) u114 114),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4682 u50 50) u114 114) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1595 127),Z5466,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2437 127),(R (R Z6744 u44 44) u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3618⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4014,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z4891 u50 50) u114 114) u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1830,(R (R Z5687 u50 50) u114 114),Z1830,Z1830⟩,⟨Z2764,Z7173,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4274,Z386,Z386⟩,⟨Z1197,(R Z5025 u78 78),Z1197,Z1197⟩,⟨(R u7 Z1995 7),(R (R Z5826 u50 50) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),(R (R Z7561 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4491 u50 50) u114 114),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5330,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2212 u44 44),Z6306,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3451⟩,⟨⟨Z778,(R Z4737 u78 78),Z778,Z778⟩,⟨Z1646,Z5492,Z1646,Z1646⟩,⟨Z2484,Z6822,Z2484,Z2484⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z821 1),Z4791,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1723,(R Z5548 u120 120),Z1723,Z1723⟩,⟨(R u121 Z2551 121),Z6902,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z285,(R Z4072 u78 78),Z285,Z285⟩,⟨(R u54 Z1080 54),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1885,(R (R Z5741 u50 50) u114 114),Z1885,Z1885⟩,⟨Z2863,Z7285,Z2863,Z2863⟩⟩,⟨⟨Z450,Z4334,Z450,Z450⟩,⟨(R u57 Z1251 57),Z5198,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2057,Z5954,Z2057,Z2057⟩,⟨Z3317,(R (R Z7729 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z644,(R (R Z4597 u50 50) u114 114),Z644,Z644⟩,⟨Z1490,(R (R Z5384 u50 50) u114 114),Z1490,Z1490⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z4829,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1768,(R Z5581 u120 120),Z1768,Z1768⟩,⟨Z2651,(R (R Z7005 u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),(R Z4106 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u118 118),(R Z4974 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1924,(R (R Z5775 u50 50) u114 114),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R (R Z7407 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4383,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),Z6058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,(R (R Z7827 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),(R Z4640 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z5421,Z1558,Z1558⟩,⟨Z2405,(R (R Z6674 u44 44) u108 108),Z2405,Z2405⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3975 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),Z4871,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1813,(R (R Z5632 u50 50) u114 114),Z1813,Z1813⟩,⟨Z2700,Z7080,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4232 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5008 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u118 118),(R (R (R Z5804 u50 50) u114 114) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3022 57),Z7481,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4443,Z535,Z535⟩,⟨Z1384,(R (R Z5299 u50 50) u114 114),Z1384,Z1384⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6174,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨(R u71 Z748 71),(R (R Z4687 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u127 Z2443 127),(R (R Z6760 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4023,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1044,(R Z4921 u78 78),Z1044,Z1044⟩,⟨(R Z1839 u44 44),(R (R (R Z5695 u50 50) u114 114) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7193,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4283,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,(R Z5032 u78 78),Z1206,Z1206⟩,⟨(R u71 Z2012 71),Z5833,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),(R (R Z7608 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z573,(R (R Z4530 u50 50) u114 114),Z573,Z573⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5335,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2236 u108 108) u123 123),Z6350,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3456⟩,⟨⟨Z783,(R Z4743 u78 78),Z783,Z783⟩,⟨Z1659,(R (R Z5497 u50 50) u114 114),Z1659,Z1659⟩,⟨Z2500,(R (R Z6852 u44 44) u108 108),Z2500,Z2500⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z803,(R (R Z4748 u78 78) u120 120),Z803,Z803⟩,⟨(R u65 Z1689 65),(R Z5518 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u108 108),Z6864,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4054 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R Z4929 u78 78),Z1056,Z1056⟩,⟨Z1848,(R (R Z5719 u50 50) u114 114),Z1848,Z1848⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7208,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4294,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1220 84),(R (R Z5039 u78 78) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),(R (R Z5841 u50 50) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3257 127),(R (R Z7639 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z583,Z4554,Z583,Z583⟩,⟨Z1461,Z5345,Z1461,Z1461⟩,⟨Z2295,Z6374,Z2295,Z2295⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4801,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R (R Z5560 u50 50) u114 114),Z1749,Z1749⟩,⟨Z2623,(R (R Z6928 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R Z295 u78 78),(R Z4083 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u54 Z1092 54),(R Z4954 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1900,(R (R Z5755 u50 50) u114 114),Z1900,Z1900⟩,⟨(R u127 Z2869 127),Z7301,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z456,(R (R Z4346 u50 50) u114 114),Z456,Z456⟩,⟨(R u121 Z1270 121),Z5215,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨Z3325,Z7798,Z3325,Z3325⟩⟩,⟨⟨Z653,(R Z4610 u120 120),Z653,Z653⟩,⟨(R Z1499 u125 125),(R Z5394 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R (R Z6586 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u114 114),(R (R Z4843 u50 50) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1782,Z5608,Z1782,Z1782⟩,⟨(R Z2661 u123 123),(R (R Z7031 u44 44) u108 108),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4116 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z4981 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u54 Z1936 54),Z5784,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2952 121),Z7421,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,Z4408,Z493,Z493⟩,⟨(R u92 Z1328 92),Z5275,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,(R (R Z7838 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4674 u50 50) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1586 127),(R (R Z5437 u50 50) u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2426 u63 63),Z6714,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1003 84),(R (R Z4883 u50 50) u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1818,(R (R (R Z5640 u50 50) u114 114) u120 120),Z1818,Z1818⟩,⟨Z2719,(R (R Z7141 u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4255,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5016 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7505,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z544,Z4464,Z544,Z544⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5310 u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2185 u108 108),(R (R Z6218 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3437⟩,⟨⟨Z761,(R Z4710 u120 120),Z761,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R (R Z6789 u44 44) u108 108),Z2463,Z2463⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z807 u78 78),Z4774,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z5536 u50 50) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2522 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4062 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R Z4935 u78 78),Z1067,Z1067⟩,⟨Z1857,Z5728,Z1857,Z1857⟩,⟨Z2826,(R (R Z7244 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4314,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R (R (R Z5044 u50 50) u78 78) u114 114) u120 120),Z1235,Z1235⟩,⟨Z2035,(R (R (R Z5854 u50 50) u114 114) u120 120),Z2035,Z2035⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7698,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4567 u50 50) u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5367 u50 50) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6406,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4813,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u114 114),Z5568,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2634,(R (R Z6942 u44 44) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z318 71),(R Z4092 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z4964 u78 78),Z1105,Z1105⟩,⟨Z1909,(R (R Z5762 u50 50) u114 114),Z1909,Z1909⟩,⟨Z2888,(R (R Z7339 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z463,(R Z4358 u120 120),Z463,Z463⟩,⟨(R u121 Z1277 121),Z5224,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),Z5998,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3337,Z7810,Z3337,Z3337⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4627 u50 50) u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1539 126),Z5401,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2386 126),(R (R Z6614 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),Z4861,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1793,Z5617,Z1793,Z1793⟩,⟨Z2666,Z7053,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),Z4196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z4987 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,Z5792,Z1952,Z1952⟩,⟨(R u121 Z2963 121),Z7459,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z512,Z4414,Z512,Z512⟩,⟨(R Z1363 u28 28),Z5285,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R (R Z7849 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4679 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,(R (R Z5458 u50 50) u114 114),Z1591,Z1591⟩,⟨Z2431,Z6724,Z2431,Z2431⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4006,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4887,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1824,(R (R Z5666 u50 50) u114 114),Z1824,Z1824⟩,⟨Z2757,(R (R Z7163 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),Z4262,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R Z5022 u78 78),Z1184,Z1184⟩,⟨(R u7 Z1990 7),(R (R Z5823 u50 50) u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u92 Z3115 92),(R (R Z7542 u44 44) u108 108),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z548,Z4486,Z548,Z548⟩,⟨(R u92 Z1430 92),Z5322,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,Z3445⟩,⟨⟨Z774,(R Z4734 u78 78),Z774,Z774⟩,⟨(R u92 Z1639 92),(R Z5485 u120 120),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6806,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z4782,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5544,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z268,(R Z4067 u78 78),Z268,Z268⟩,⟨Z1076,(R Z4940 u78 78),Z1076,Z1076⟩,⟨(R Z1869 u108 108),(R (R Z5738 u50 50) u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2848,(R (R Z7274 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨Z440,Z4326,Z440,Z440⟩,⟨(R u57 Z1245 57),(R (R Z5054 u78 78) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2047,(R (R (R Z5860 u50 50) u114 114) u120 120),Z2047,Z2047⟩,⟨(R u126 Z3302 126),(R (R Z7723 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z620,Z4582,Z620,Z620⟩,⟨Z1484,(R (R Z5376 u50 50) u114 114),Z1484,Z1484⟩,⟨Z2325,Z6438,Z2325,Z2325⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),Z4822,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1763 u114 114),(R (R (R Z5574 u50 50) u114 114) u120 120),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2645,(R (R Z6967 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4099 u50 50) u78 78) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R Z4971 u78 78),Z1114,Z1114⟩,⟨Z1920,Z5770,Z1920,Z1920⟩,⟨Z2897,(R (R Z7379 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z482,Z4370,Z482,Z482⟩,⟨Z1288,Z5239,Z1288,Z1288⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨Z3352,(R (R Z7819 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4634,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,(R (R Z5406 u50 50) u114 114),Z1553,Z1553⟩,⟨Z2401,(R (R Z6638 u44 44) u108 108),Z2401,Z2401⟩,Z3574⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,⟨(R u84 Z947 84),Z4866,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1799,(R (R Z5626 u50 50) u114 114),Z1799,Z1799⟩,⟨Z2683,Z7073,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z339 7),Z4224,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z4996 u50 50) u78 78) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,Z5800,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7472,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z522,Z4435,Z522,Z522⟩,⟨(R u92 Z1372 92),Z5294,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6154 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4683 u50 50) u114 114) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1597 127),(R (R Z5467 u50 50) u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2438,Z6746,Z2438,Z2438⟩,Z3619⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4018,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z4892 u50 50) u114 114),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1831,Z5691,Z1831,Z1831⟩,⟨(R (R Z2766 u118 118) u125 125),Z7179,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4275,Z387,Z387⟩,⟨Z1198,(R (R Z5026 u78 78) u120 120),Z1198,Z1198⟩,⟨(R u7 Z1996 7),Z5828,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R (R Z7562 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4492 u50 50) u114 114),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5332,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2213 u44 44),Z6314,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3452⟩,⟨⟨Z779,(R Z4738 u78 78),Z779,Z779⟩,⟨(R u92 Z1649 92),(R (R Z5494 u50 50) u114 114),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2488,(R (R Z6825 u44 44) u108 108),Z2488,Z2488⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4792,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u50 50),Z5549,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2556 u114 114),Z6910,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z286,(R Z4074 u78 78),Z286,Z286⟩,⟨Z1082,(R Z4947 u78 78),Z1082,Z1082⟩,⟨Z1893,(R Z5744 u120 120),Z1893,Z1893⟩,⟨Z2864,(R (R Z7287 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z452,Z4339,Z452,Z452⟩,⟨(R u57 Z1253 57),(R (R Z5202 u50 50) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2058,Z5958,Z2058,Z2058⟩,⟨Z3318,(R (R Z7772 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4598 u50 50) u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1495 u125 125),Z5385,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),(R (R Z6478 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z4832 u50 50) u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,Z5582,Z1770,Z1770⟩,⟨Z2652,(R (R Z7012 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),(R Z4107 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1125 u118 118),(R Z4975 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u54 Z1927 54),(R (R (R Z5776 u50 50) u114 114) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2946 57),Z7408,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z489 u78 78),Z4391,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5252 u50 50) u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6074,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,(R (R Z7828 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4650 u50 50) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,Z5424,Z1559,Z1559⟩,⟨Z2408,(R (R Z6690 u44 44) u108 108),Z2408,Z2408⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4872,Z969,Z969⟩,⟨Z1814,Z5634,Z1814,Z1814⟩,⟨(R u84 Z2701 84),(R (R Z7091 u44 44) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z344 7),Z4236,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R (R Z5009 u78 78) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u118 118),(R (R Z5805 u50 50) u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3032 57),(R (R Z7483 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z538,(R (R Z4446 u50 50) u114 114),Z538,Z538⟩,⟨(R Z1393 u123 123),(R (R (R Z5300 u50 50) u114 114) u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2167,Z6178,Z2167,Z2167⟩,Z3428⟩,⟨⟨(R u71 Z749 71),(R (R Z4688 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R Z5475 u50 50) u114 114),Z1614,Z1614⟩,⟨(R u127 Z2444 127),Z6762,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4026 u50 50) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1046,(R Z4922 u78 78),Z1046,Z1046⟩,⟨(R Z1842 u44 44),(R (R Z5696 u50 50) u114 114),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2771 u125 125),Z7194,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4289 u50 50) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),(R Z5034 u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R Z5835 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7614 u44 44) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z574,(R (R Z4531 u50 50) u114 114),Z574,Z574⟩,⟨(R u92 Z1439 92),(R Z5337 u120 120),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6354,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3458⟩,⟨⟨Z791,(R Z4744 u78 78),Z791,Z791⟩,⟨(R u1 Z1663 1),(R Z5500 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),Z6856,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,(R Z4749 u78 78),Z804,Z804⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4056 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R Z4930 u78 78),Z1058,Z1058⟩,⟨Z1850,(R Z5722 u120 120),Z1850,Z1850⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z7211 u44 44) u108 108),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4302 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z5040 u78 78),Z1222,Z1222⟩,⟨(R u71 Z2022 71),(R Z5847 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7663 u44 44) u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u92 Z584 92),Z4555,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5346 u50 50) u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2308,(R (R Z6386 u44 44) u108 108),Z2308,Z2308⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z4807 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,Z5562,Z1751,Z1751⟩,⟨Z2629,Z6933,Z2629,Z2629⟩⟩,⟨⟨Z296,(R Z4086 u78 78),Z296,Z296⟩,⟨(R u54 Z1095 54),(R Z4958 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1902,(R Z5758 u120 120),Z1902,Z1902⟩,⟨(R Z2874 u120 120),(R (R Z7303 u44 44) u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4347 u50 50) u114 114),Z459,Z459⟩,⟨(R u121 Z1271 121),(R (R Z5216 u50 50) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2074,Z5978,Z2074,Z2074⟩,⟨Z3326,(R (R Z7799 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z654,(R Z4612 u120 120),Z654,Z654⟩,⟨(R u126 Z1530 126),Z5395,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),Z6594,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R Z4853 u50 50) u114 114),Z917,Z917⟩,⟨Z1787,Z5609,Z1787,Z1787⟩,⟨(R Z2663 u123 123),(R (R Z7032 u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4190,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z4982 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,(R Z5786 u120 120),Z1937,Z1937⟩,⟨(R u121 Z2953 121),(R (R Z7430 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z496,(R Z4409 u120 120),Z496,Z496⟩,⟨Z1339,Z5278,Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R (R Z7843 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4675 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),Z5439,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2428,Z6716,Z2428,Z2428⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3998,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4884,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1819,(R (R Z5641 u50 50) u114 114),Z1819,Z1819⟩,⟨(R u54 Z2726 54),(R (R Z7148 u44 44) u108 108),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4258,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R Z5017 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z5819,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7508 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z545,Z4474,Z545,Z545⟩,⟨(R u92 Z1426 92),Z5313,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2186 u108 108),Z6242,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3439⟩,⟨⟨Z764,(R Z4712 u120 120),Z764,Z764⟩,⟨(R u92 Z1633 92),(R (R Z5482 u50 50) u114 114),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6791,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z808 u78 78),Z4777,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5539 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2524 57),Z6876,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4063 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z4937 u78 78),Z1070,Z1070⟩,⟨(R Z1865 u108 108),Z5730,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2831,(R (R Z7261 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),Z4315,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,(R (R Z5855 u50 50) u114 114),Z2041,Z2041⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7701 u44 44) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z599,(R (R Z4568 u50 50) u114 114),Z599,Z599⟩,⟨Z1475,(R Z5370 u120 120),Z1475,Z1475⟩,⟨(R (R Z2319 u46 46) u61 61),Z6414,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4814,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z5570,Z1760,Z1760⟩,⟨Z2635,Z6943,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z319 71),(R Z4095 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R Z4966 u78 78),Z1107,Z1107⟩,⟨Z1911,(R Z5765 u120 120),Z1911,Z1911⟩,⟨(R u54 Z2890 54),(R (R Z7349 u44 44) u108 108),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z470,(R Z4360 u120 120),Z470,Z470⟩,⟨(R u121 Z1279 121),(R (R Z5229 u50 50) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z6002,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3339,(R (R Z7812 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4628 u50 50) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R (R Z5403 u50 50) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),Z6622,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3907,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z4862 u50 50) u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1794,(R (R Z5619 u50 50) u114 114),Z1794,Z1794⟩,⟨Z2671,Z7059,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z336 7),Z4204,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R (R Z4988 u78 78) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R Z5793 u120 120),Z1954,Z1954⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7464 u44 44) u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z514,Z4422,Z514,Z514⟩,⟨(R Z1364 u28 28),(R (R Z5286 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R (R Z7851 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4680 u50 50) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1592 127),(R Z5461 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2433 127),Z6725,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3615⟩⟩,⟨⟨⟨Z163,Z4010,Z163,Z163⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z4889 u50 50) u114 114),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1825,(R (R Z5674 u50 50) u114 114),Z1825,Z1825⟩,⟨Z2758,(R (R Z7167 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),Z4263,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1191,(R (R (R Z5023 u50 50) u78 78) u114 114),Z1191,Z1191⟩,⟨(R u7 Z1992 7),(R (R Z5824 u50 50) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7548 u44 44) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z551,(R (R Z4489 u50 50) u114 114),Z551,Z551⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5327,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2207,Z6294,Z2207,Z2207⟩,Z3446⟩,⟨⟨Z775,(R Z4735 u78 78),Z775,Z775⟩,⟨(R u92 Z1643 92),Z5486,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6811,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4785,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R (R Z5545 u50 50) u114 114),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6892,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z269,(R Z4068 u78 78),Z269,Z269⟩,⟨Z1077,(R Z4943 u78 78),Z1077,Z1077⟩,⟨(R Z1870 u108 108),(R (R Z5739 u50 50) u114 114),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2850 u63 63),(R (R Z7279 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z443,Z4330,Z443,Z443⟩,⟨(R u57 Z1248 57),Z5193,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2048,(R Z5863 u120 120),Z2048,Z2048⟩,⟨(R u126 Z3303 126),(R (R Z7727 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z621,Z4594,Z621,Z621⟩,⟨Z1485,(R Z5379 u120 120),Z1485,Z1485⟩,⟨Z2332,Z6442,Z2332,Z2332⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4823 u120 120),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R Z1764 u114 114),(R (R Z5575 u50 50) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2646,(R (R Z6978 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4100 u50 50) u78 78) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,(R Z4972 u78 78),Z1116,Z1116⟩,⟨Z1921,Z5772,Z1921,Z1921⟩,⟨(R u57 Z2940 57),(R (R Z7393 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z486,Z4371,Z486,Z486⟩,⟨Z1296,Z5240,Z1296,Z1296⟩,⟨(R u57 Z2086 57),Z6046,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,(R (R Z7823 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4636,Z705,Z705⟩,⟨Z1554,(R Z5415 u120 120),Z1554,Z1554⟩,⟨Z2402,Z6646,Z2402,Z2402⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3967,Z88,Z88⟩,⟨(R u84 Z948 84),Z4869,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,Z5628,Z1805,Z1805⟩,⟨(R (R Z2689 u20 20) u50 50),Z7076,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4230 u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z4997 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1965,(R (R Z5802 u50 50) u114 114),Z1965,Z1965⟩,⟨(R u57 Z3020 57),Z7477,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z523,Z4439,Z523,Z523⟩,⟨(R u92 Z1373 92),Z5296,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6162,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4684 u50 50) u114 114) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1598 127),Z5469,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2439 127),Z6749,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4019,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1019 84),(R Z4898 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R (R Z5693 u50 50) u114 114),Z1834,Z1834⟩,⟨(R (R Z2767 u118 118) u125 125),Z7181,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4278,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R Z5027 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5829 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3205 126),(R (R Z7584 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4506,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1436 92),Z5333,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2226,(R (R Z6334 u44 44) u108 108),Z2226,Z2226⟩,Z3454⟩,⟨⟨Z780,(R Z4739 u78 78),Z780,Z780⟩,⟨(R u92 Z1651 92),(R (R Z5495 u50 50) u114 114),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2489,(R (R Z6835 u44 44) u108 108),Z2489,Z2489⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z825 1),(R (R Z4793 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1739,(R (R Z5553 u50 50) u114 114),Z1739,Z1739⟩,⟨Z2613,(R (R Z6913 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨Z289,(R Z4076 u78 78),Z289,Z289⟩,⟨(R u54 Z1086 54),(R (R Z4949 u78 78) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1894,(R Z5747 u120 120),Z1894,Z1894⟩,⟨(R u127 Z2865 127),(R (R Z7288 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z453,Z4340,Z453,Z453⟩,⟨(R u57 Z1254 57),(R Z5205 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2061,Z5962,Z2061,Z2061⟩,⟨Z3319,(R (R Z7778 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4600 u50 50) u114 114),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1496 u125 125),Z5388,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),Z6486,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z4834,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,(R Z5584 u120 120),Z1771,Z1771⟩,⟨Z2655,(R (R Z7018 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4110 u78 78) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u118 118),(R (R Z4976 u78 78) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u54 Z1930 54),(R (R Z5777 u50 50) u114 114),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2947 57),Z7415,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z490,Z4396,Z490,Z490⟩,⟨(R u92 Z1317 92),(R (R Z5262 u50 50) u114 114),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2112 121),(R (R Z6086 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3373,(R (R Z7829 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4663 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1577 u63 63),(R (R Z5425 u50 50) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2412,(R (R Z6694 u44 44) u108 108),Z2412,Z2412⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4874,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨(R u84 Z2702 84),(R (R Z7103 u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z361 71),Z4246,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5013 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u118 118),(R Z5808 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),(R (R Z7484 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,(R (R Z4447 u50 50) u114 114),Z540,Z540⟩,⟨(R u92 Z1421 92),(R (R Z5301 u50 50) u114 114),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,Z3430⟩,⟨⟨(R u71 Z751 71),(R Z4698 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5476,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2446 127),Z6772,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3639⟩⟩,⟨⟨⟨Z189,Z4030,Z189,Z189⟩,⟨Z1051,(R Z4924 u78 78),Z1051,Z1051⟩,⟨(R Z1844 u44 44),(R Z5705 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7195,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4290 u50 50) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,(R (R (R Z5036 u50 50) u78 78) u114 114),Z1210,Z1210⟩,⟨(R u71 Z2016 71),(R (R Z5838 u50 50) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3245 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4532 u50 50) u114 114),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5338,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6358,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3471⟩,⟨⟨Z794,(R (R (R Z4745 u50 50) u78 78) u114 114),Z794,Z794⟩,⟨(R u1 Z1666 1),(R Z5503 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u108 108),Z6858,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3737,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z805 u78 78),Z4768,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z5526 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6867,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R (R (R Z4931 u50 50) u78 78) u114 114),Z1062,Z1062⟩,⟨Z1851,(R (R Z5726 u50 50) u114 114),Z1851,Z1851⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7223 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4303 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),(R Z5850 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7669 u44 44) u108 108),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u92 Z586 92),Z4559,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5350,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z6390,Z2310,Z2310⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4809,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,Z5564,Z1753,Z1753⟩,⟨Z2632,Z6937,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),(R Z4087 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R (R (R Z4960 u50 50) u78 78) u114 114),Z1103,Z1103⟩,⟨Z1903,Z5759,Z1903,Z1903⟩,⟨(R u54 Z2882 54),Z7313,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z460,(R (R Z4348 u50 50) u114 114),Z460,Z460⟩,⟨(R u121 Z1274 121),Z5218,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),Z5986,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3327,Z7801,Z3327,Z3327⟩⟩,⟨⟨Z657,Z4614,Z657,Z657⟩,⟨(R u126 Z1533 126),(R (R Z5397 u50 50) u114 114),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2380 126),Z6602,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z935,Z4857,Z935,Z935⟩,⟨Z1788,(R (R Z5611 u50 50) u114 114),Z1788,Z1788⟩,⟨(R Z2664 u123 123),(R (R Z7049 u44 44) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z333 71),Z4191,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1940 54),(R (R Z5790 u50 50) u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2961 121),(R (R Z7440 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,(R Z4410 u120 120),Z499,Z499⟩,⟨Z1341,(R (R Z5279 u50 50) u114 114),Z1341,Z1341⟩,⟨(R u121 Z2123 121),Z6122,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R (R Z7844 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4676 u50 50) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),(R Z5440 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,Z3611⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,⟨(R u92 (R u84 Z1005 84) 92),Z4885,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1821,(R (R Z5657 u50 50) u114 114),Z1821,Z1821⟩,⟨Z2735,(R (R Z7154 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4259,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,(R (R Z5018 u78 78) u120 120),Z1177,Z1177⟩,⟨(R u7 Z1986 7),(R Z5820 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7518 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4478,Z546,Z546⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5314,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2187,Z6262,Z2187,Z2187⟩,Z3441⟩,⟨⟨Z770,(R Z4722 u120 120),Z770,Z770⟩,⟨(R u92 Z1637 92),Z5483,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6794,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z809,(R (R Z4778 u50 50) u114 114),Z809,Z809⟩,⟨(R u65 Z1701 65),Z5540,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2530 u50 50),(R (R Z6878 u44 44) u108 108),(R Z2530 u50 50),(R Z2530 u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z4938 u78 78),Z1072,Z1072⟩,⟨(R Z1866 u108 108),(R (R Z5732 u50 50) u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2837,(R (R Z7268 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z431 65),Z4318,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5048 u78 78) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R (R (R Z5857 u50 50) u114 114) u120 120),Z2042,Z2042⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7708 u44 44) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z603,Z4570,Z603,Z603⟩,⟨Z1476,Z5371,Z1476,Z1476⟩,⟨(R (R Z2320 u46 46) u61 61),Z6418,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z4816,Z859,Z859⟩,⟨(R Z1761 u114 114),(R (R Z5572 u50 50) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2637,(R (R Z6955 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4097 u50 50) u78 78) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z4968 u78 78),Z1108,Z1108⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨(R u54 Z2891 54),(R (R Z7366 u44 44) u108 108),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z476,Z4362,Z476,Z476⟩,⟨(R u121 Z1280 121),Z5231,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),(R (R Z6014 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3341,(R (R Z7813 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4630,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R (R Z5404 u50 50) u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),Z6626,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z4864,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1796,Z5621,Z1796,Z1796⟩,⟨Z2672,(R (R Z7064 u44 44) u108 108),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z337 7),Z4218,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z4989 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R (R Z5796 u50 50) u114 114),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7466,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z515,Z4431,Z515,Z515⟩,⟨(R Z1365 u28 28),Z5290,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2131,Z6142,Z2131,Z2131⟩,Z3390⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4681 u50 50) u114 114) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1594 127),Z5465,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2435 127),(R (R Z6727 u44 44) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3616⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4011,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z4890 u50 50) u114 114),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1828,(R (R Z5681 u50 50) u114 114),Z1828,Z1828⟩,⟨Z2761,(R (R Z7168 u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z4266,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,(R Z5024 u78 78),Z1196,Z1196⟩,⟨(R u7 Z1993 7),(R (R (R Z5825 u50 50) u114 114) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R (R Z7557 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,(R (R Z4490 u50 50) u114 114),Z557,Z557⟩,⟨(R u92 Z1432 92),Z5328,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2210 u44 44),Z6298,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3447⟩,⟨⟨Z777,(R Z4736 u78 78),Z777,Z777⟩,⟨(R u92 Z1644 92),(R (R Z5488 u50 50) u114 114),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2482,(R (R Z6814 u44 44) u108 108),Z2482,Z2482⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4786,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5547,Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z270,(R Z4071 u78 78),Z270,Z270⟩,⟨Z1079,(R Z4944 u78 78),Z1079,Z1079⟩,⟨Z1871,(R (R (R Z5740 u50 50) u114 114) u120 120),Z1871,Z1871⟩,⟨(R u127 Z2862 127),(R (R Z7283 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z447,Z4331,Z447,Z447⟩,⟨(R u57 Z1250 57),Z5197,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2053,(R Z5869 u120 120),Z2053,Z2053⟩,⟨(R u126 Z3306 126),(R (R Z7728 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z625,Z4595,Z625,Z625⟩,⟨Z1487,Z5380,Z1487,Z1487⟩,⟨Z2334,Z6450,Z2334,Z2334⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z4828,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1765,(R Z5578 u120 120),Z1765,Z1765⟩,⟨Z2649,(R (R Z6988 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z325 71),(R Z4102 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R (R Z4973 u50 50) u78 78) u114 114),Z1119,Z1119⟩,⟨Z1923,(R (R Z5774 u50 50) u114 114),Z1923,Z1923⟩,⟨(R u57 Z2941 57),Z7405,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4372,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5241 u50 50) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z6054,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,Z7825,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),(R Z4639 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,Z5418,Z1555,Z1555⟩,⟨Z2403,(R (R Z6658 u44 44) u108 108),Z2403,Z2403⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3974 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z4870 u50 50) u114 114),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨(R (R Z2692 u20 20) u50 50),(R (R Z7078 u44 44) u108 108),(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4231 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5006 u50 50) u78 78) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u118 118),(R (R Z5803 u50 50) u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7479 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4440,Z529,Z529⟩,⟨Z1379,(R (R Z5298 u50 50) u114 114),Z1379,Z1379⟩,⟨(R (R Z2161 u46 46) u58 58),Z6166,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u71 Z746 71),(R (R Z4686 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,(R Z5470 u120 120),Z1600,Z1600⟩,⟨(R u127 Z2441 127),Z6757,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4022,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,(R Z4901 u120 120),Z1023,Z1023⟩,⟨Z1837,(R (R Z5694 u50 50) u114 114),Z1837,Z1837⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7184 u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4279,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R (R (R Z5030 u50 50) u78 78) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5832 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3206 126),(R (R Z7601 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4523,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5334 u50 50) u114 114),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2233,Z6338,Z2233,Z2233⟩,Z3455⟩,⟨⟨Z782,(R Z4742 u78 78),Z782,Z782⟩,⟨Z1656,(R (R (R Z5496 u50 50) u114 114) u120 120),Z1656,Z1656⟩,⟨Z2495,Z6849,Z2495,Z2495⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4796 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,Z5555,Z1740,Z1740⟩,⟨Z2619,Z6923,Z2619,Z2619⟩⟩,⟨⟨Z292,(R Z4079 u78 78),Z292,Z292⟩,⟨Z1088,(R Z4950 u78 78),Z1088,Z1088⟩,⟨Z1898,Z5748,Z1898,Z1898⟩,⟨(R u127 Z2866 127),Z7293,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z454,Z4342,Z454,Z454⟩,⟨(R u121 Z1265 121),Z5206,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,Z5966,Z2067,Z2067⟩,⟨Z3322,(R (R Z7787 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z649 u78 78),Z4602,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1497 u125 125),Z5390,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),Z6506,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z4835 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,(R (R Z5592 u50 50) u114 114),Z1773,Z1773⟩,⟨Z2658,(R (R Z7023 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4111 u78 78) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u118 118),(R Z4977 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1931,(R Z5780 u120 120),Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7417,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4398 u50 50) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1322,(R (R Z5271 u50 50) u114 114),Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z6094,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3375,(R (R Z7833 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),(R Z5428 u120 120),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,(R (R Z6698 u44 44) u108 108),Z2423,Z2423⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3990,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z4877 u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1816,(R (R Z5638 u50 50) u114 114),Z1816,Z1816⟩,⟨(R u84 Z2712 84),(R (R Z7114 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z362 71),Z4248,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5014 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u118 118),(R Z5811 u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3034 57),(R (R Z7485 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z541,(R (R Z4448 u50 50) u114 114),Z541,Z541⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5304 u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2180,Z6190,Z2180,Z2180⟩,Z3433⟩,⟨⟨Z754,(R Z4700 u120 120),Z754,Z754⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5478 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2449,(R (R Z6775 u44 44) u108 108),Z2449,Z2449⟩,Z3642⟩⟩,⟨⟨⟨Z194,(R Z4038 u120 120),Z194,Z194⟩,⟨Z1053,(R Z4927 u78 78),Z1053,Z1053⟩,⟨Z1845,(R (R Z5711 u50 50) u114 114),Z1845,Z1845⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7198 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4291 u50 50) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),(R Z5037 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),(R (R Z5839 u50 50) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3246 127),(R (R Z7627 u44 44) u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u92 Z578 92),(R Z4542 u120 120),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1443 92),Z5342,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6366,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3472⟩,⟨⟨Z801,(R Z4746 u78 78),Z801,Z801⟩,⟨(R u1 Z1669 1),Z5511,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2503 u108 108),(R (R Z6859 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29848 ok29848)
