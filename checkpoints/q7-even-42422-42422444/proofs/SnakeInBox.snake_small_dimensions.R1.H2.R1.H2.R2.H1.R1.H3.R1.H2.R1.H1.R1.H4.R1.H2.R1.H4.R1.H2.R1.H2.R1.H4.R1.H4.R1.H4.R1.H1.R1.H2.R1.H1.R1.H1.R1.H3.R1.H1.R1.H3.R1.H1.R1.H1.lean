import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s40288 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8264979113515059462196) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1130512371275055172) (lf 1663051) (lf 1663051)) (lf 16712016103)) (node (node (lf 253969) (lf 116558433779736) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 8855301948771138011194) (lf 3288719399) (lf 3288719399)) (node (lf 132505178579089) (lf 6051207673089068548108) (lf 132505178579089) (lf 132505178579089)) (lf 2023651)) (node (node (lf 117110136283269) (lf 8855473069064303984668) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 9150593983432754987092) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 8781650068370359042084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 1279055281468424212) (lf 136353133035596) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4228309039) (lf 1130500273559961622) (lf 4228309039) (lf 4228309039)) (lf 1585320401457315920) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 1324114369164140578) (lf 136351522422836) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12249124496039062568972) (lf 1130534362850115672) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 925805)) (node (node (lf 3288473613) (lf 116558702215196) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 9150620990736868098106) (lf 12819226791) (lf 12819226791)) (node (lf 963886882651390098) (lf 7674521155976508391444) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147479)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 1130484879457419272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441764505) (lf 8781695110963702595632) (lf 119311441764505) (lf 119311441764505)) (lf 3227927)) (node (node (lf 6375596059) (lf 7822230229749414133804) (lf 6375596059) (lf 6375596059)) (node (lf 4362592305) (lf 1130517866014703642) (lf 4362592305) (lf 4362592305)) (lf 1859747) (lf 3375445))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833058) (lf 7896044233139708969014) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1695823) (lf 8781325793804024987656) (lf 1695823) (lf 1695823)) (lf 131957436235982)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 8486511185782886891584) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217476) (lf 8191327227616722354196) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147497)) (node (node (lf 5972893719) (lf 123157516910646) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 666609718516678668) (lf 34638710399003) (lf 34638710399003)) (node (lf 5570650139) (lf 8781623067663315697738) (lf 5570650139) (lf 5570650139)) (lf 3309863)) (node (node (lf 15100797085) (lf 8486340038001930223660) (lf 15100797085) (lf 15100797085)) (node (lf 15235342531) (lf 1130511269750145062) (lf 15235342531) (lf 15235342531)) (lf 61029808365607) (lf 3539291))) (node (node (node (lf 24740152582149) (lf 7822230218754297856024) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 136351656640566) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8781695088973470040072) (lf 14966972619) (lf 14966972619)) (lf 132506789224625)) (node (node (lf 46732801155093) (lf 8855274910680699322396) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 131956428636256) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 7674755344256643710998) (lf 122610110881991) (lf 122610110881991)) (lf 7986733119)) (node (node (lf 1269787) (lf 123158187999296) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 1130485979774369812) (lf 4094124085) (lf 4094124085)) (lf 6510338135) (lf 3178809)) (node (node (lf 1008911880251736216) (lf 8486421102795223040044) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1630279) (lf 1130507971886301232) (lf 1630279) (lf 1630279)) (lf 135805726941351) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 1315075282931302404) (lf 105565196386356) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 614467) (lf 1130517868967493702) (lf 614467) (lf 614467)) (lf 7449976931)) (node (node (lf 647199) (lf 131951596797976) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 7453160222693544607756) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056403)) (node (node (lf 7822230218758660702340) (lf 100067101294636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 8486511197877514797142) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 8191327237512327004198) (lf 48934106603545) (lf 48934106603545)) (lf 3178765)) (node (node (lf 14832345243) (lf 136353669906516) (lf 14832345243) (lf 14832345243)) (node (lf 106115691405471) (lf 1130517865746268182) (lf 106115691405471) (lf 106115691405471)) (lf 15101321437) (lf 3211591))) (node (node (node (lf 2483134469) (lf 6715317487938654404632) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 8486457135990288580660) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 6272523563778688778248) (lf 114912724082829) (lf 114912724082829)) (lf 7584194605)) (node (node (lf 5436219409) (lf 136349911810076) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 7969849205141493235732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974903)) (node (node (lf 118209782145171) (lf 116560312827956) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623157) (lf 1130494775062216712) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 8560262132181328658494) (lf 136904298930389) (lf 136904298930389)) (lf 3195163)) (node (node (lf 1302683) (lf 9150395803058917769260) (lf 1302683) (lf 1302683)) (node (lf 12953567408) (lf 1130534358689366042) (lf 12953567408) (lf 12953567408)) (lf 15638225061) (lf 3539285))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 105565330604086) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449747535) (lf 6494019600652427411464) (lf 7449747535) (lf 7449747535)) (lf 1080995317645164718)) (node (node (lf 10403094675) (lf 8486313007608072929308) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 116561923440716) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573102740) (lf 6493992586751244533782) (lf 990910679573102740) (lf 990910679573102740)) (lf 136905708339416)) (node (node (lf 5972893705) (lf 105565599039546) (lf 5972893705) (lf 5972893705)) (node (lf 11584834534455804051498) (lf 1130493675819008012) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 190221015138330) (lf 8781695128555888640080) (lf 190221015138330) (lf 190221015138330)) (lf 3244331)) (node (node (lf 10537345169) (lf 7822284272944942678060) (lf 10537345169) (lf 10537345169)) (node (lf 1613893) (lf 1130522264866586662) (lf 1613893) (lf 1613893)) (lf 128108608643271) (lf 3440993))) (node (node (node (lf 9887797121270329483268) (lf 9150395792063801491480) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 90673421238059478307602444) (lf 9150503894947532996662) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845519) (lf 6124985642184786214924) (lf 16040845519) (lf 16040845519)) (lf 1085498367650955440)) (node (node (lf 117108257235091) (lf 116558702215196) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 136355548954736) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 8781623039076013375510) (lf 122609976631495) (lf 122609976631495)) (lf 210014640521278)) (node (node (lf 3959644179) (lf 1671244) (lf 3959644179) (lf 3959644179)) (node (lf 4362575917) (lf 1130496974890811412) (lf 4362575917) (lf 4362575917)) (lf 778319) (lf 3359035)) (node (node (lf 1335331) (lf 8855392013067104190508) (lf 1335331) (lf 1335331)) (node (lf 1468229559387742274) (lf 1130517867491098672) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 9076870068535266394278) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 8486367063997741006900) (lf 99517413499013) (lf 99517413499013)) (node (lf 13826097355) (lf 1130522267282505802) (lf 13826097355) (lf 13826097355)) (lf 7449894987)) (node (node (lf 1433745) (lf 9150539907251877609496) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8265060181606887161914) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7969786150348663422988) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 30238650343447) (lf 112161729380396) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 9150621011627589025888) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 8191327239711350259754) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 10537312397) (lf 136354475212896) (lf 10537312397) (lf 10537312397)) (node (lf 864796144299327662) (lf 1130493676758532122) (lf 864796144299327662) (lf 864796144299327662)) (lf 15101305049) (lf 3342663))) (node (node (node (lf 4630814725) (lf 9150287705672744402968) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 8855446060660679245876) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301381) (lf 7674476113383164837896) (lf 121510062301381) (lf 121510062301381)) (lf 925807)) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 8486421113790339317824) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 8560172037099036901396) (lf 119311307530389) (lf 119311307530389)) (lf 16712130791)) (node (node (lf 963870386017198226) (lf 131953475846196) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362510361) (lf 1130511267736879112) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454570708) (lf 7674755370644922777670) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490077)) (node (node (lf 10671579287) (lf 7527091331768779194412) (lf 10671579287) (lf 10671579287)) (node (lf 5570617411) (lf 1130507971080994852) (lf 5570617411) (lf 5570617411)) (lf 15571108004) (lf 3490135))) (node (node (node (lf 145137145552900) (lf 94568200896536) (lf 145137145552900) (lf 145137145552900)) (node (lf 102266125508770) (lf 8265006136212335362102) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 8781541966586139164680) (lf 6375989319) (lf 6375989319)) (lf 62129856913457)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 6494019608349008805910) (lf 48934106488855) (lf 48934106488855)) (lf 16712007896)) (node (node (lf 10268893321) (lf 123157785346106) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 1130507969470382092) (lf 105015911276699) (lf 105015911276699)) (lf 14832804045) (lf 3457325)) (node (node (lf 15100780689) (lf 112161729380396) (lf 15100780689) (lf 15100780689)) (node (lf 117111747289283) (lf 1130507971483648042) (lf 117111747289283) (lf 117111747289283)) (lf 131407277777063) (lf 3457383))) (node (node (node (lf 112710479093893) (lf 8264961083723387158552) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8265105215404137693238) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771788) (lf 7231790286609372577804) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 958547)) (node (node (lf 99516339658901) (lf 136349911810076) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557072917) (lf 9150593979034708475980) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 8191327230915257237530) (lf 122609976533143) (lf 122609976533143)) (lf 3252619)) (node (node (lf 837756402579759250) (lf 1884262) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094009373) (lf 1130514567077117972) (lf 4094009373) (lf 4094009373)) (lf 123160269340878) (lf 3506491)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 1130534360165761072) (lf 127007486173379) (lf 127007486173379)) (lf 9076870067985174806694) (lf 3391859)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 117659824472116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 1130525566220091472) (lf 44535388921925) (lf 44535388921925)) (lf 1630363545496207402)) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 9150539925943575281722) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 8781587004781436207116) (lf 14295916739) (lf 14295916739)) (lf 958517)) (node (node (lf 10256777044238889312274) (lf 126455380754476) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 855784546461073558) (lf 138000521404464) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12691792317210438565912) (lf 8191327243009885143088) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3326223)) (node (node (lf 990878240020267148) (lf 6862999537914772619308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 860289795624386718) (lf 1130507970409906202) (lf 860289795624386718) (lf 860289795624386718)) (lf 1859683) (lf 3178833))) (node (node (node (lf 13221568645) (lf 102264782405656) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 9150666023434607001652) (lf 3154485291) (lf 3154485291)) (node (lf 936861435992506508) (lf 7969660047360073564168) (lf 936861435992506508) (lf 936861435992506508)) (lf 909391)) (node (node (lf 1450129) (lf 8855211860285916020764) (lf 1450129) (lf 1450129)) (node (lf 132503030849709) (lf 8486457142587358347328) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 8560199058696801173524) (lf 121510599237829) (lf 121510599237829)) (lf 16577781943)) (node (node (lf 13745439023113) (lf 1490998) (lf 13745439023113) (lf 13745439023113)) (node (lf 1405158271735988248) (lf 1130522262853320712) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1117015867454570648) (lf 8781695123058330501190) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162407)) (node (node (lf 14966579351) (lf 102266124582956) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1130534359360454692) (lf 14161584323) (lf 14161584323)) (lf 1892455) (lf 3391835))) (node (node (node (lf 9664798852) (lf 6715425574329711493144) (lf 9664798852) (lf 9664798852)) (node (lf 33538393350187) (lf 112162400469046) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 8191327221019652587528) (lf 14027448519) (lf 14027448519)) (lf 13577312605488510992432)) (node (node (lf 7748434236364146507923) (lf 7822257242551085383708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 8191210135125922136086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 208914994790460)) (node (node (lf 14563877013) (lf 1572928) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998013082) (lf 1130517865075179532) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1826911) (lf 3244337)) (node (node (lf 15101075609) (lf 131952938975276) (lf 15101075609) (lf 15101075609)) (node (lf 117111747289221) (lf 1130517867088445482) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526599) (lf 3359083))) (node (node (node (lf 918820095555379332) (lf 7822284261949826400280) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95119165653132) (lf 7822284280641524072506) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396716473473078771728) (lf 7969660049559096819724) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811091)) (node (node (lf 117110136316053) (lf 9150539909450900865052) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148162708) (lf 8265105231896812109908) (lf 12148162708) (lf 12148162708)) (node (lf 8191327264458147414166) (lf 7969786163542802956324) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3482023)) (node (node (lf 102265185853586) (lf 117661435084876) (lf 102265185853586) (lf 102265185853586)) (node (lf 4362592311) (lf 1130488178931875862) (lf 4362592311) (lf 4362592311)) (lf 1008928926440472734) (lf 3277119)) (node (node (lf 11476983971) (lf 7822239241346715402292) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250626) (lf 1130522266477199422) (lf 126457663250626) (lf 126457663250626)) (lf 197920146923622) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8486340042399976734772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996995) (lf 1130517868833275972) (lf 5167996995) (lf 5167996995)) (lf 136905372803303)) (node (node (lf 385041) (lf 117657945423896) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 9150449853951027707962) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353681) (lf 6272568601973985820684) (lf 132506252353681) (lf 132506252353681)) (lf 2023635)) (node (node (lf 6641530511650192507012) (lf 9150620974244193681436) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228309015) (lf 8855473099850629562452) (lf 4228309015) (lf 4228309015)) (node (lf 1777753) (lf 7453340380972290916390) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 1279055281468375052) (lf 117661971955796) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 96111964126363120197550110) (lf 1130507970141470742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 193520556818520) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 1324114369164197927) (lf 7822338320538517733428) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12249124497688531337228) (lf 1130534363252768862) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 893005)) (node (node (lf 5435957261) (lf 117658213859356) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 112163071557696) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 7969669061156398088212) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 1130485978969063432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 7969885257028256448574) (lf 136904298930391) (lf 136904298930391)) (lf 3277079)) (node (node (lf 4228112407) (lf 8264952087519248678956) (lf 4228112407) (lf 4228112407)) (node (lf 4362575921) (lf 1130522264061280282) (lf 4362575921) (lf 4362575921)) (lf 15504007363) (lf 3391829))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664867) (lf 8486340043499488362550) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 8781343808202534502408) (lf 5436465227) (lf 5436465227)) (lf 131957436235950)) (node (node (lf 1812111379) (lf 7527082315773431414812) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 9150593972437638709312) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573217428) (lf 8560262109091584475156) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121032793)) (node (node (lf 1677893641) (lf 126456051843126) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 1130484879725854732) (lf 34638576115755) (lf 34638576115755)) (node (lf 190221820510282) (lf 8191327260602071187536) (lf 190221820510282) (lf 190221820510282)) (lf 3326247)) (node (node (lf 12953313433) (lf 8855274919476792344620) (lf 12953313433) (lf 12953313433)) (node (lf 14161633475) (lf 1130512369261789222) (lf 14161633475) (lf 14161633475)) (lf 65428391780391) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 7896017195049270280216) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 7822338321638029361206) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714443) (lf 5534689831825006821388) (lf 16040714443) (lf 16040714443)) (lf 132507124957392)) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 136354475212896) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 7969930271034297679894) (lf 122610110881943) (lf 122610110881943)) (lf 7449862207)) (node (node (lf 1946378259) (lf 126456722931776) (lf 1946378259) (lf 1946378259)) (node (lf 4094124077) (lf 1130488178797658132) (lf 4094124077) (lf 4094124077)) (lf 53332690001951) (lf 3227961)) (node (node (lf 1008911880251736208) (lf 8855355984270085161004) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630687883331) (lf 1130511270421233712) (lf 56630687883331) (lf 56630687883331)) (lf 131407143297191) (lf 3539307)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 1315079680977813508) (lf 7527136372163099492404) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 113813212455107) (lf 1130525565549002822) (lf 113813212455107) (lf 113813212455107)) (lf 7449976907)) (node (node (lf 647215) (lf 136349643374616) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 7674521151578461880332) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 102266124582956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841255) (lf 8855446079352376918102) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 8560262118987189125158) (lf 66526963769431) (lf 66526963769431)) (lf 3195149)) (node (node (lf 86322065875085) (lf 126458199326806) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 1130522263792844822) (lf 106115691372719) (lf 106115691372719)) (lf 123710025179345) (lf 3227975))) (node (node (node (lf 4630618117) (lf 85772107743256) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8855392017465150701620) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849541) (lf 6493884492663606050824) (lf 121509793849541) (lf 121509793849541)) (lf 7315497005)) (node (node (lf 9731940489) (lf 6641602571436743295004) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 136352327729216) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544308436063486509076) (lf 7453367392674450538516) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7986798679)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362526745) (lf 1130496974085505032) (lf 4362526745) (lf 4362526745)) (node (lf 123709622493337) (lf 8191327254005001420868) (lf 123709622493337) (lf 123709622493337)) (lf 3244315)) (node (node (lf 1302679) (lf 6863008545114027376684) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 1130494776941264932) (lf 1597507) (lf 1597507)) (lf 15235326117) (lf 3359063))) (node (node (node (lf 1188963496839159812) (lf 136349643374616) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 837765199746654370) (lf 7527136373262611120182) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 7969849198544423469064) (lf 5302214727) (lf 5302214727)) (lf 131407076245678)) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 117661435084876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 7453232285785140805654) (lf 1761367) (lf 1761367)) (lf 16712122600)) (node (node (lf 10268893333) (lf 1523770) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455804051482) (lf 1130494775330652172) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305045) (lf 8560289168072744091736) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 12953297049) (lf 8486367059599694495788) (lf 12953297049) (lf 12953297049)) (node (lf 11953868503918561476612) (lf 1130525563401519142) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 128108608643239) (lf 3490145))) (node (node (node (lf 95118293082253) (lf 6863008534118911098904) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 8265096208204882935862) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 6272559594774731063308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132506722107568)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 8486457149184428113996) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 8781650060673777647638) (lf 122609976631447) (lf 122609976631447)) (lf 3187075)) (node (node (lf 10404224882845128286226) (lf 1736788) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362575901) (lf 1130500273425743892) (lf 4362575901) (lf 4362575901)) (lf 778271) (lf 3391803)) (node (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 1468229559387799623) (lf 1130522265537675312) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 8781695141208057757862) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 9150449850652492824628) (lf 12148121765) (lf 12148121765)) (node (lf 13691871426) (lf 1130525565817438282) (lf 13691871426) (lf 13691871426)) (lf 7449698347)) (node (node (lf 1695889) (lf 8265105198911463276568) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 8486421110491804434490) (lf 11879702699) (lf 11879702699)) (node (lf 696403) (lf 8560081960708442816524) (lf 696403) (lf 696403)) (lf 1126035161941164210)) (node (node (lf 47832447000599) (lf 116559775957036) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 9150666050922397696102) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 8560262121186212380714) (lf 53332287332377) (lf 53332287332377)) (lf 3244303)) (node (node (lf 14832345237) (lf 131956831289446) (lf 14832345237) (lf 14832345237)) (node (lf 864796144299327646) (lf 1130494776270176282) (lf 864796144299327646) (lf 864796144299327646)) (lf 15101305041) (lf 3375437))) (node (node (node (lf 9463472261) (lf 94568200896536) (lf 9463472261) (lf 9463472261)) (node (lf 126456052433063) (lf 9150593965840568942644) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724033677) (lf 8781280757807751200776) (lf 114912724033677) (lf 114912724033677)) (lf 7584211023)) (node (node (lf 1187977) (lf 7527046286976412385308) (lf 1187977) (lf 1187977)) (node (lf 11216124835161333678096) (lf 8855355995265201438784) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 121510330785989) (lf 8560181044298291658772) (lf 121510330785989) (lf 121510330785989)) (lf 16712130775)) (node (node (lf 963870386419859607) (lf 136351522422836) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120705077) (lf 1130512367248523272) (lf 8120705077) (lf 8120705077)) (node (lf 1008925627905638552) (lf 8191264204709729747014) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3522845)) (node (node (lf 12819095707) (lf 7822239236948668891180) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 1130512369127571492) (lf 6644359235) (lf 6644359235)) (lf 127558517031076) (lf 3277145))) (node (node (node (lf 145137145610249) (lf 7527046284777389129752) (lf 145137145610249) (lf 145137145610249)) (node (lf 102266259726498) (lf 8486367065097252634678) (lf 102266259726498) (lf 102266259726498)) (node (lf 7449731143) (lf 7674755336560062316552) (lf 7449731143) (lf 7449731143)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 8855256896282189807644) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 123159530176596) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 7305766419586253045782) (lf 52232641470535) (lf 52232641470535)) (lf 2056379)) (node (node (lf 14563877015) (lf 126456320278586) (lf 14563877015) (lf 14563877015)) (node (lf 105015911211163) (lf 1130511268005314572) (lf 105015911211163) (lf 105015911211163)) (lf 14832803997) (lf 3522861)) (node (node (lf 15101075613) (lf 116559775957036) (lf 15101075613) (lf 15101075613)) (node (lf 13758931139) (lf 1130511270018580522) (lf 13758931139) (lf 13758931139)) (lf 135805324288199) (lf 3228009))) (node (node (node (lf 112711552835717) (lf 9150404799263056248856) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 9150548930943806783542) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502292496) (lf 7305577262904345001996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974947)) (node (node (lf 117108525703317) (lf 8265096193911231774748) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 8855473095452583051340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 8560262112390119358490) (lf 135804653068439) (lf 135804653068439)) (lf 3260675)) (node (node (lf 86871888846994) (lf 1966192) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564735) (lf 1130517865612050452) (lf 1564735) (lf 1564735)) (lf 1008928926440472734) (lf 3522875)) (node (node (lf 11476967587) (lf 8855473077860397006892) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1130512370872401982) (lf 127008023044291) (lf 127008023044291)) (lf 1908841) (lf 3424627)))) (node (node (node (node (lf 106663500726404) (lf 3383707) (lf 106663500726404) (lf 106663500726404)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130531063778312272) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545496010794)) (node (node (lf 113261375897744) (lf 102265050841116) (lf 113261375897744) (lf 113261375897744)) (node (lf 11745452199) (lf 8486511182484352008250) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 8191327223218675843084) (lf 14295916691) (lf 14295916691)) (lf 2023543)) (node (node (lf 10256777044239291973655) (lf 131952938975276) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1107989974220161190) (lf 138002266234954) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900407449987498008) (lf 8560262124484747264048) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3178773)) (node (node (lf 1302559) (lf 7084360466799689891884) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1130511268944838682) (lf 1581121) (lf 1581121)) (lf 843875) (lf 3211601))) (node (node (node (lf 10000375941) (lf 105563317338136) (lf 10000375941) (lf 10000375941)) (node (lf 3959791659) (lf 7084387493895012302902) (lf 3959791659) (lf 3959791659)) (node (lf 990906280989769868) (lf 8559955857719852957704) (lf 990906280989769868) (lf 990906280989769868)) (lf 7449927759)) (node (node (lf 1712273) (lf 9150359765465805717532) (lf 1712273) (lf 1712273)) (node (lf 132504104607919) (lf 9150539929242110165056) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237781) (lf 7969930269934786052116) (lf 121510599237781) (lf 121510599237781)) (lf 16577650871)) (node (node (lf 1677910037) (lf 112162400469046) (lf 1677910037) (lf 1677910037)) (node (lf 1405189058732671000) (lf 1130525561388253192) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 1117015867454554264) (lf 8191291228506517274698) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3211559)) (node (node (lf 14966841503) (lf 7527109346167288709164) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1130496976098770982) (lf 15235326147) (lf 15235326147)) (lf 61029942616135) (lf 3440987))) (node (node (node (lf 10201669764) (lf 6862999526919656341528) (lf 10201669764) (lf 10201669764)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8560262102494514708488) (lf 14966989007) (lf 14966989007)) (lf 132507192074449)) (node (node (lf 1220629) (lf 7896044218846057807900) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 131955757547606) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 8781505945485701529622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056413)) (node (node (lf 119307280490633) (lf 112163071557696) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 1130522263121756172) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6510338135) (lf 3309873)) (node (node (lf 15101075601) (lf 136350985551916) (lf 15101075601) (lf 15101075601)) (node (lf 13758931077) (lf 1130522265135022122) (lf 13758931077) (lf 13758931077)) (lf 131407143526567) (lf 3391851))) (node (node (node (lf 918828891648401540) (lf 7896071238244798824472) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96768634421388) (lf 7896071256936496496698) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178595533) (lf 8191020978444014092300) (lf 132505178595533) (lf 132505178595533)) (lf 679987)) (node (node (lf 99516339626117) (lf 8265105201110486532124) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517749035156) (lf 8855401042256591503444) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571222) (lf 7969849213937586257956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3514795)) (node (node (lf 1286173) (lf 123158993305676) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 1130493676490096662) (lf 4362592287) (lf 4362592287)) (lf 122609909481630) (lf 3309887)) (node (node (lf 12013854883) (lf 102266661453876) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121538) (lf 1130525565012131902) (lf 126458200121538) (lf 126458200121538)) (lf 1621361844068098150) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8855274923874838855732) (lf 1351717) (lf 1351717)) (node (lf 630859) (lf 1130534361507938372) (lf 630859) (lf 630859)) (lf 16712081641)) (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898670284) (lf 6493929530858903093260) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2023603)) (node (node (lf 7822122132367603810436) (lf 9150666010240467468316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691307031) (lf 9150621005030519259220) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348821) (lf 7969849215037097885734) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (node (lf 106115691405495) (lf 1130512368188047382) (lf 106115691405495) (lf 106115691405495)) (lf 193520556769360) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 8486421107193269551156) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 114912724082885) (lf 5460866824533992112136) (lf 114912724082885) (lf 114912724082885)) (lf 892973)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (node (lf 12544308436063486623812) (lf 7969759133148945661972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 974951)) (node (node (lf 118209782161559) (lf 1474612) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362526773) (lf 1130488177992351752) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509721) (lf 8191246185913173721150) (lf 123709622509721) (lf 123709622509721)) (lf 3293463)) (node (node (lf 6375596055) (lf 8486313016404165951532) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047702576) (lf 1130525562596212762) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15504007331) (lf 3424597))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 8855274924974350483510) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 6272631650169745866760) (lf 5436465223) (lf 5436465223)) (lf 1080995317645164718)) (node (node (lf 1812127763) (lf 7822230220953321111580) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8855473088855513284672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 972894631594852500) (lf 7010456384819777716246) (lf 972894631594852500) (lf 972894631594852500)) (lf 13872496543863466164312)) (node (node (lf 48929945329673) (lf 131953610063926) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115739) (lf 1130485979237498892) (lf 34638576115739) (lf 34638576115739)) (node (lf 190221820510234) (lf 8560262142076933308496) (lf 190221820510234) (lf 190221820510234)) (lf 3162411)) (node (node (lf 15100797081) (lf 105564659515436) (lf 15100797081) (lf 15100797081)) (node (lf 15235375299) (lf 1130514568285077542) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 3375457))) (node (node (node (lf 9887652997286160605188) (lf 8264952076524132401176) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 90673421238059478307651620) (lf 7896125297933001785398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972615) (lf 5682263784414951669772) (lf 14966972615) (lf 14966972615)) (lf 132507124957360)) (node (node (lf 83417800140907063963435012) (lf 7822284264148849655836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 131956831289446) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 8191327228716233981974) (lf 135804250415303) (lf 135804250415303)) (lf 210014640652382)) (node (node (lf 3959660571) (lf 131954281152576) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1130493676355878932) (lf 4094124061) (lf 4094124061)) (lf 6510338079) (lf 3277113)) (node (node (lf 1008911880251703440) (lf 9150503889449974857772) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1468220762757849154) (lf 1130512369932877872) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 135805189808295) (lf 3285391)))) (node (node (node (node (lf 1161964990027153412) (lf 3391869) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 11611185315) (lf 7822284277342989189172) (lf 11611185315) (lf 11611185315)) (node (lf 113263389532354) (lf 1130534361642156102) (lf 113263389532354) (lf 113263389532354)) (lf 7449976875)) (node (node (lf 1216014783430770704) (lf 8855355973274968883224) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 4228243495) (lf 131953878499386) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 7969732107153134878732) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 105564659515436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841239) (lf 9150593984532266614870) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 7969786166841337839658) (lf 53332287348761) (lf 53332287348761)) (lf 3244301)) (node (node (lf 121506572230805) (lf 136353804124246) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691372703) (lf 1130525562327777302) (lf 106115691372703) (lf 106115691372703)) (lf 15101321433) (lf 3260743))) (node (node (node (lf 2483200005) (lf 7526974227183351070744) (lf 2483200005) (lf 2483200005)) (node (lf 100067236438178) (lf 9150539922645040398388) (lf 100067236438178) (lf 100067236438178)) (node (lf 112713566560397) (lf 7231754255613330292744) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 1187981) (lf 6862963500321660567580) (lf 1187981) (lf 1187981)) (node (lf 11216124835161333678124) (lf 7822338327135587500096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 121510599237843) (lf 7674728321559367811092) (lf 121510599237843) (lf 121510599237843)) (lf 7986798647)) (node (node (lf 819742003801809042) (lf 123157382692916) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120705079) (lf 1130500272620437512) (lf 8120705079) (lf 8120705079)) (node (lf 136903762026649) (lf 8560262135479863541828) (lf 136903762026649) (lf 136903762026649)) (lf 3293467)) (node (node (lf 1564831) (lf 7084369473998944649260) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 1130496975964553252) (lf 4765294659) (lf 4765294659)) (lf 15637979301) (lf 3408215))) (node (node (node (lf 1188963496839159812) (lf 6641602569237720039448) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 95669055742114) (lf 7822284278442500816950) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (lf 1974385)) (node (node (lf 14161191059) (lf 9150395794262824747036) (lf 14161191059) (lf 14161191059)) (node (lf 1080969475564880016) (lf 123158993305676) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775721031) (lf 7969741119849947774998) (lf 52232775721031) (lf 52232775721031)) (lf 16712122584)) (node (node (lf 84122774184073) (lf 112162668904506) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584825526706189451290) (lf 1130496974353940492) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 8781650096957661364312) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 15100780697) (lf 8855301941074556616748) (lf 15100780697) (lf 15100780697)) (node (lf 1459208065340948484) (lf 1130534359494672422) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 135805726957799) (lf 3514795))) (node (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 8486457137089800208438) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 6493920523659648335884) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 8855392030659290234956) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 7010510430214329516058) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 102815008792731) (lf 1753174) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 1130507970007253012) (lf 4094074925) (lf 4094074925)) (lf 123710025162959) (lf 3440955)) (node (node (lf 2885984291) (lf 8265105209906579554348) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511682) (lf 1130525564072607792) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9076843046387410583718) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 112162266251316) (lf 11611185285) (lf 11611185285)) (node (lf 13826089154) (lf 1130534361910591562) (lf 13826089154) (lf 13826089154)) (lf 6644391979)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8265096210403906191418) (lf 11879702695) (lf 11879702695)) (node (lf 712787) (lf 7969849200743446724620) (lf 712787) (lf 712787)) (lf 991349)) (node (node (lf 10256632915856673923090) (lf 117659287601196) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 135802505322647) (lf 137999045009434) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 8781650071668893925418) (lf 66526426865689) (lf 66526426865689)) (lf 3260687)) (node (node (lf 14832345229) (lf 136354877866086) (lf 14832345229) (lf 14832345229)) (node (lf 864796144299262110) (lf 1130496975293464602) (lf 864796144299262110) (lf 864796144299262110)) (lf 15101272273) (lf 3391821))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 8855473082258443518004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 121509793800333) (lf 5534689829625983565832) (lf 121509793800333) (lf 121509793800333)) (lf 7584211047)) (node (node (lf 11879456905) (lf 7822194192156302082076) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333661712) (lf 7896161332227578953792) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510330785941) (lf 7674755343157132083220) (lf 121510330785941) (lf 121510330785941)) (lf 16712130743)) (node (node (lf 963870386419851410) (lf 102266795671606) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8120606745) (lf 1130514566271811592) (lf 8120606745) (lf 8120606745)) (node (lf 9150593986187843240088) (lf 8191327255104513048646) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3178789)) (node (node (lf 14966579355) (lf 8855256905078282829868) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1130514568150859812) (lf 13356277955) (lf 13356277955)) (lf 15168209060) (lf 3342681))) (node (node (node (lf 83572548509828) (lf 7822194189957278826520) (lf 83572548509828) (lf 83572548509828)) (node (lf 1417261) (lf 8855301946572114755638) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7969930263337716285448) (lf 7449862223) (lf 7449862223)) (lf 62129454063665)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 7453340372176197894166) (lf 65427317907527) (lf 65427317907527)) (lf 958525)) (node (node (lf 119307280507017) (lf 131953878499386) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078634) (lf 1130512367516958732) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 14832738461) (lf 3178801)) (node (node (lf 12953264273) (lf 117659287601196) (lf 12953264273) (lf 12953264273)) (node (lf 14295802051) (lf 1130512369530224682) (lf 14295802051) (lf 14295802051)) (lf 135805324288167) (lf 3309929))) (node (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470564) (lf 8855446061760190873654) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396716465226540220432) (lf 7453151215494289850380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974931)) (node (node (lf 99516071190661) (lf 8486457122796149047324) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 9150621000632472748108) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 8781650062872800903194) (lf 135804116066455) (lf 135804116066455)) (lf 3318163)) (node (node (lf 102265185861787) (lf 2031736) (lf 102265185861787) (lf 102265185861787)) (node (lf 35738356244511) (lf 1130525562193559572) (lf 35738356244511) (lf 35738356244511)) (lf 123160269340830) (lf 3211583)) (node (node (lf 12013838499) (lf 6863008549512073887796) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 1130514569895690302) (lf 127008023109831) (lf 127008023109831)) (lf 66528037642343) (lf 3473779)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 1324087980348203042) (lf 126455917625396) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 42336231399437) (lf 1130534362313244752) (lf 42336231399437) (lf 42336231399437)) (lf 1630362445313294378)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 9150593969139103825978) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 8560262104693537964044) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 10256777044239291965458) (lf 136350985551916) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107989974220161174) (lf 138003608412254) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509781) (lf 8781623053369664536624) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 2080595991) (lf 98967589650476) (lf 2080595991) (lf 2080595991)) (node (lf 4362592317) (lf 1130512368456482842) (lf 4362592317) (lf 4362592317)) (lf 1892579) (lf 3244369))) (node (node (node (lf 11074117765) (lf 1245208) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488291) (lf 102266795671606) (lf 32438747488291) (lf 32438747488291)) (node (lf 990904631520952460) (lf 7674521149379438624776) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192058063)) (node (node (lf 14027202705) (lf 6862999529118679597084) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 8265105220901695832128) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 8560226080294565445652) (lf 119311307415701) (lf 119311307415701)) (lf 1117028512710705334)) (node (node (lf 1677910025) (lf 116560447045686) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1130531058946473992) (lf 1531963) (lf 1531963)) (node (lf 6376022091) (lf 8191327257303536304202) (lf 6376022091) (lf 6376022091)) (lf 3227943)) (node (node (lf 10671595673) (lf 7822257251347178405932) (lf 10671595673) (lf 10671595673)) (node (lf 13624729795) (lf 1130500274633703462) (lf 13624729795) (lf 13624729795)) (lf 61029942616103) (lf 3473755))) (node (node (node (lf 10201727113) (lf 98966247473176) (lf 10201727113) (lf 10201727113)) (node (lf 24741897609229) (lf 117659958689846) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 8781623031379431981064) (lf 16040730831) (lf 16040730831)) (lf 132507192074417)) (node (node (lf 29139004497941) (lf 8264979100320919928860) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170915) (lf 136353804124246) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 7453367393773962166294) (lf 119311441748167) (lf 119311441748167)) (lf 2048220)) (node (node (lf 14563877001) (lf 116561118134336) (lf 14563877001) (lf 14563877001)) (node (lf 9224227823600260169882) (lf 1130525561656688652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 794719) (lf 3326257)) (node (node (lf 864778000343957648) (lf 7822338316140471222316) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 14295801989) (lf 1130525563669954602) (lf 14295801989) (lf 14295801989)) (lf 127008828350631) (lf 3441003))) (node (node (node (lf 918828892453732493) (lf 9150449835259330035736) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 8265006138411358617658) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8559955859918876213260) (lf 132506252353743) (lf 132506252353743)) (lf 13651122103079349665842)) (node (node (lf 117108525670533) (lf 8486511165991677591580) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148048020) (lf 9150548947436481200212) (lf 12148048020) (lf 12148048020)) (node (lf 9076770979996205891734) (lf 7969930278730879074340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178761)) (node (node (lf 15944730714125) (lf 126457528238156) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 1130494776001740822) (lf 4228341815) (lf 4228341815)) (lf 1843297) (lf 3350935)) (node (node (lf 15235080355) (lf 7527109350565335220276) (lf 15235080355) (lf 15235080355)) (node (lf 126458200178887) (lf 1130531062570352702) (lf 126458200178887) (lf 126458200178887)) (lf 197920146980969) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 10773132750418740527108) (lf 9150422829054728552500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 647243) (lf 1130514570432561222) (lf 647243) (lf 647243)) (lf 136355549880550)) (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 7231799293808627335180) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056419)) (node (node (lf 7822230220957885309074) (lf 98967589650476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638307680295) (lf 9150666041026793046100) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882133) (lf 8191210143922015158310) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 10537361549) (lf 131955623329876) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405487) (lf 1130514567211335702) (lf 106115691405487) (lf 106115691405487)) (lf 123710025212121) (lf 3162439))) (node (node (node (lf 1409392645) (lf 6346382606463792283672) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360931) (lf 8265096207105371308084) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301387) (lf 6051162634893771505672) (lf 121510062301387) (lf 121510062301387)) (lf 7584194637)) (node (node (lf 5435957257) (lf 131951865233436) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 117660629778496) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 7969786154746709934100) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 974935)) (node (node (lf 100615985488019) (lf 112162266251316) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421721) (lf 1130493675550572552) (lf 3691421721) (lf 3691421721)) (node (lf 136903762043033) (lf 8191327250706466537534) (lf 136903762043033) (lf 136903762043033)) (lf 3326231)) (node (node (lf 6375858207) (lf 8855247897879028072492) (lf 6375858207) (lf 6375858207)) (node (lf 12953575601) (lf 1130531060154433562) (lf 12953575601) (lf 12953575601)) (lf 15638225093) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 126454038577176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 9150422830154240180278) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 6493992579054663139336) (lf 6376005711) (lf 6376005711)) (lf 131957436039342)) (node (node (lf 10134659219) (lf 8264952078723155656732) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880044) (lf 9150620994035402981440) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990909030104334484) (lf 6272631657866327261206) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775456473)) (node (node (lf 5972893717) (lf 136351656640566) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 1130488178260787212) (lf 34638576050203) (lf 34638576050203)) (node (lf 190221820444698) (lf 8781623070961850581072) (lf 190221820444698) (lf 190221820444698)) (lf 3195179)) (node (node (lf 15101075615) (lf 7527136367765052981292) (lf 15101075615) (lf 15101075615)) (node (lf 8338874188302428700867) (lf 1130517866820010022) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563847118798886) (lf 3408225))) (node (node (node (lf 9887797112474236461060) (lf 8855247886883911794712) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 90673421238057828838834188) (lf 8486421108292781178934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714439) (lf 6051198665889813790732) (lf 16040714439) (lf 16040714439)) (lf 132507124760752)) (node (node (lf 99516071190675) (lf 9150449837458353291292) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 8560262110191096102934) (lf 119311441649815) (lf 119311441649815)) (lf 210014640652350)) (node (node (lf 3959676955) (lf 136352327729216) (lf 3959676955) (lf 3959676955)) (node (lf 4362575925) (lf 1130494775867523092) (lf 4362575925) (lf 4362575925)) (lf 778327) (lf 3309881)) (node (node (lf 1008911880117485712) (lf 8486457131592242069548) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1468229558850871362) (lf 1130514568956166192) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 9076870068535266394310) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 7896071253637961613364) (lf 12148056227) (lf 12148056227)) (node (lf 113263389532354) (lf 1130517869235929162) (lf 113263389532354) (lf 113263389532354)) (lf 7315480619)) (node (node (lf 1302673) (lf 8855392002071987912728) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7969759128750899150860) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 1237015) (lf 1409068) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 8855473106447699329120) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 7969849217236121141290) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084410014100092207262) (lf 1130534358420930582) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101321425) (lf 3293511))) (node (node (node (lf 4630683653) (lf 8855139800492854706200) (lf 4630683653) (lf 4630683653)) (node (lf 126455515504802) (lf 8265105214304626065460) (lf 126455515504802) (lf 126455515504802)) (node (lf 121509793849485) (lf 7453115184498247565320) (lf 121509793849485) (lf 121509793849485)) (lf 7584211047)) (node (node (lf 11879456909) (lf 7084324429206577840156) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 8265060184905422045248) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530437) (lf 7969876226739257507860) (lf 119311307530437) (lf 119311307530437)) (lf 7986667575)) (node (node (lf 963857191877664914) (lf 126455917625396) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120623129) (lf 1130507969201946632) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930329) (lf 8781695121958818873412) (lf 136904298930329) (lf 136904298930329)) (lf 3440925)) (node (node (lf 1826975) (lf 100067101294636) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 1130500274499485732) (lf 5033746499) (lf 5033746499)) (lf 15571108036) (lf 3424599))) (node (node (node (lf 145136608681988) (lf 6715389545532692463640) (lf 145136608681988) (lf 145136608681988)) (node (lf 102266259734699) (lf 7896071254737473241142) (lf 102266259734699) (lf 102266259734699)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (lf 62129856913489)) (node (node (lf 10403111059) (lf 6863008536317934354460) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564863632) (lf 136353133035596) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 8781397859094644441110) (lf 52232775720983) (lf 52232775720983)) (lf 136905708339416)) (node (node (lf 119307280507029) (lf 117660227125306) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276715) (lf 1130500272888872972) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101304989) (lf 8781695132953935151192) (lf 15101304989) (lf 15101304989)) (lf 3375405)) (node (node (lf 12953297041) (lf 9150449846254446313516) (lf 12953297041) (lf 12953297041)) (node (lf 1459212463387459588) (lf 1130500274902138922) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 131407277777095) (lf 3408231))) (node (node (node (lf 95118293049477) (lf 7527091320773662916632) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 7010429357724455305228) (lf 62128917192781) (lf 62128917192781)) (lf 958563)) (node (node (lf 117110136283283) (lf 131951865233436) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074901) (lf 9150539935839179931724) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068487) (lf 8191210137324945391642) (lf 135804653068487) (lf 135804653068487)) (lf 3227907)) (node (node (lf 102814874558611) (lf 1835104) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 1130512368053829652) (lf 4094074909) (lf 4094074909)) (lf 123710025162911) (lf 3473723)) (node (node (lf 2886000675) (lf 9150548925446248644652) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 1130531061630828592) (lf 118211393151171) (lf 118211393151171)) (lf 9076870068535266164902) (lf 3359091)))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 116560312827956) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 999913474338046032) (lf 1679437) (lf 1679437)) (lf 1630363545496207434)) (node (node (lf 1695903) (lf 98966515908636) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8486457139288823463994) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 7969930265536739541004) (lf 14430150867) (lf 14430150867)) (lf 958549)) (node (node (lf 10256777031044749778962) (lf 123156845821996) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 135801968320663) (lf 138000118751274) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 7969930285327948841008) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144030826654) (lf 1130500273828397082) (lf 864796144030826654) (lf 864796144030826654)) (lf 1013431976714764496) (lf 3457357))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9150620987438333214772) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 7674512142180183867400) (lf 990906280989769924) (lf 990906280989769924)) (lf 909415)) (node (node (lf 14026940553) (lf 8486276978811053899804) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 8265096213702441074752) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 7969903248337021779988) (lf 117112149942421) (lf 117112149942421)) (lf 16577781975)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (node (lf 8120705049) (lf 1130517864806744072) (lf 8120705049) (lf 8120705049)) (node (lf 1117012018962530456) (lf 8560262136579375169606) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3195173)) (node (node (lf 12819095703) (lf 7084387488397454164012) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1130525563267301412) (lf 13624713411) (lf 13624713411)) (lf 15570862244) (lf 3359067))) (node (node (node (lf 83572548509828) (lf 8855211858086892765208) (lf 83572548509828) (lf 83572548509828)) (node (lf 26941055131685) (lf 9150449851752004452406) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8781587002582412951560) (lf 14027448523) (lf 14027448523)) (lf 13577312605488510992464)) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 7969849206241004863510) (lf 52232641372183) (lf 52232641372183)) (lf 892989)) (node (node (lf 10268876937) (lf 136351925076026) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078618) (lf 1130514566540247052) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1008927826794610844) (lf 3211569)) (node (node (lf 15100747921) (lf 123156845821996) (lf 15100747921) (lf 15100747921)) (node (lf 14295867589) (lf 1130514568553513002) (lf 14295867589) (lf 14295867589)) (lf 128108608413863) (lf 3342697))) (node (node (node (lf 774704907479523460) (lf 105563317338136) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768634470540) (lf 105565599039546) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901350691461298487312) (lf 7674512144379207122956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 974899)) (node (node (lf 117108257235077) (lf 8855392004271011168284) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148162724) (lf 9150666036628746534988) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061571270) (lf 7969759141945038684196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935)) (node (node (lf 102265051635858) (lf 116561923440716) (lf 102265051635858) (lf 102265051635858)) (node (lf 4362592315) (lf 1130534358286712852) (lf 4362592315) (lf 4362592315)) (lf 123160269275294) (lf 3244351)) (node (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 117661570228418) (lf 1130517868430622782) (lf 117661570228418) (lf 117661570228418)) (lf 197919610052710) (lf 3506547)))) (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 1324114368627269666) (lf 131953475846196) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 44535388872717) (lf 1130525566756962392) (lf 44535388872717) (lf 44535388872717)) (lf 1630363544824922154)) (node (node (lf 1140957193) (lf 1277980) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8855473085556978401338) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8781695091172493295628) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107986125593821334) (lf 1130480481410842632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043093) (lf 8781650074967428808752) (lf 136903762043093) (lf 136903762043093)) (lf 3162391)) (node (node (lf 4228112411) (lf 7527082324569524437036) (lf 4228112411) (lf 4228112411)) (node (lf 35738356260913) (lf 1130514567479771162) (lf 35738356260913) (lf 35738356260913)) (lf 1859779) (lf 3342673))) (node (node (node (lf 13221601413) (lf 112160387203096) (lf 13221601413) (lf 13221601413)) (node (lf 3959808043) (lf 7527109351664846848054) (lf 3959808043) (lf 3959808043)) (node (lf 990906280989720716) (lf 7969669054559328321544) (lf 990906280989720716) (lf 990906280989720716)) (lf 132507192058031)) (node (node (lf 1204243) (lf 7084360458003596869660) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 9150548936441364922432) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 8781587009179482718228) (lf 121510330671253) (lf 121510330671253)) (lf 2039929)) (node (node (lf 48929945346057) (lf 117659958689846) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638710399019) (lf 1130534357481406472) (lf 34638710399019) (lf 34638710399019)) (node (lf 6375956507) (lf 8560262138778398425162) (lf 6375956507) (lf 6375956507)) (lf 3260711)) (node (node (lf 12953313437) (lf 8264979109117012951084) (lf 12953313437) (lf 12953313437)) (node (lf 14161600707) (lf 1130507971215212582) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 3490139))) (node (node (node (lf 1155085) (lf 7527082313574408159256) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 8781650052977196253192) (lf 13893198023) (lf 13893198023)) (lf 132507191877809)) (node (node (lf 46731190542357) (lf 8486340029205837201436) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 126458870415456) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 7674728322658879438870) (lf 119311441748119) (lf 119311441748119)) (lf 7986864191)) (node (node (lf 972861642219094152) (lf 117660629778496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575931) (lf 1130534357749841932) (lf 4362575931) (lf 4362575931)) (lf 6510338079) (lf 3522869)) (node (node (lf 1008893188419813520) (lf 8265060173910305767468) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 954875284410613892) (lf 1130534359763107882) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805726941383) (lf 3457387))) (node (node (node (lf 918828892453707908) (lf 112160387203096) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 8486367067296275890234) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 8781316788803793485836) (lf 132506252353741) (lf 132506252353741)) (lf 2056439)) (node (node (lf 117110136348821) (lf 9150593952646429409308) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 8855446078252865290324) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 8560262117887677497380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211529)) (node (node (lf 33537051025429) (lf 131955086458956) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341791) (lf 1130496975025029142) (lf 4228341791) (lf 4228341791)) (lf 53332690018385) (lf 3522881)) (node (node (lf 12013887651) (lf 7822257255745224917044) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575865442498) (lf 1130534361105285182) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16175145191) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p40288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a341388bf104de2f7c13f8e650dd61c7c39c8e55179a0c445c78e2d1d53067408a4e659d5e3ac47518e8d04e22fc47548b3f014a09bc5ef827f04aa1b4c345867f0dfa1d5475582ab07363992757ceb105fe3a8c746827117e23aa459f826f17be09fc74c82550da63ad41ca82a1179a395439c86eb1d5d3ad67518eb317523ac417f8e8d04e22fc47548b3f014a09bc5ef827f1d3209541cd838b1d5e026c37584410e72394472a819d179a0c445c74eb3830e3a22757c0a50dfa1d54155839b03ba06447574eb19d463a341388bf11d522cfc052826f17be09fc12a86d307220e641cd82a1179a07bc15587550eb21bac37887390e0208741828b8f1d5604b40638eaf96ee3ab6010814300953aae09b814b009600845bb4ea99d4600f474c80589d4f0aac6e7821c9d4b201c39c4ea39d1a3a867488e8e9d3f20243944e8f8da609dc13d829d1d1d3a6674686d3011e02441ca82bd015a09dc13d8e8f83e6094a746ce7517be243c7488bf104b62d7c0568e7517be3a445f8890f04b62d7c12b8bb9007a01dc0c88b77030e2ea4746803d026e050c02b8b3e9d1b243c73a8bdf1d222fc412d8b5f04ae2ee401e807703222ddc03d827f035a030c7478e99171e067474681150e421bc4389808d1b32391c60a8e9d98463a6e2218e6e9d333a3c4878e7517be3a445f8825b16be095c5dc803d00ee01ec13f81ad1b32305429f8c231b0a307474c84cb1d3613c46064e9b88860ebc1f287870dd61bf40298059167d3a660d686d30af615c404c81d30729366620b8dd3085a10a46068c05183a11141d68e95184611842bb857b0afa132c6cc4e97900e1e1a74ac4450342023438787130dd61bc43cc878b08e6156c1f24e9390121c42747ce91121e39d47478bde9d2306b43698297074e0e52747cbf104ae096c0528bb916be2cfc01e80589d1b06b436982ff060a0e641508bcc9cd739ac38b4e8b80660162744c6d302e93a1e0d98e269d0b031c0964e83822a3a0610e8e7f8e461f9439f4e7d814a39ee08a804b1cf31c7c73bc8070df939d63698e5a9ce7054402b4e7188521042716c0bf018a38b2737cd851839081e178802d040d39b639281ef1cd70874734c6f50e81399e6e985009ccb0e54731c2a1063d398640e87db901e1f6a72fc741011a1bd438b4e5d8da6394a72dc29d049d39666c28c229caf021c72ac1ef0439394e06781789ca30aac727c08d0eaa3936403870e9c9702a415587550dd61c3c0468443088a3912724c03b00ed391e228844d1c8b30346e98c149c871a2433f88330ace157448a89170a4a13ea71bce3700b1390604883989c7f0a8471ec1f1045938ee1508e3983e208ba3f5c6590df31be43f54e378d0e00dc01c85b49c6b1a743738d619ac21b12719c0131c63006410c4e2f8072361a716ce27175138ae05580589c5314fc6114e278da605e2712c4650af50e4e344867f07f20fec23284fa87230e4c04a83909c471b4c152864b1c43025c1ca4e1f8aa2130270ec51f0d9907f60fd81fd0d251bee37d88049c37049418f4e1982ca060270bc69d0dd138560788e1385b20be2708c2e30035383e35a86cc9c07380c2c14e0d9b82006a705c6b30a4e1b32704c6a90dd1381e0788e0585b60be2701c7a3101e1f1a700c4970a42154c07984c29bff0b6c6fec0f905f11fce3f9867c8e5f1cbc3d2c8010f4937ee22d8df98176026a301c6031bef1ac43654df58f7e1f343b847b790361eda6f9c7b710361fea364c6030d9137c605c82c49bdf19f43dd88010fe51eae40d87aa9bdb0b0c15d809a9bd7080414f824c9bd3044c26d4de7853a092a6f2c29b0499378e2a883d7086d1f262c0848d8ffe20043e44485890a024c2464de1801e005c1ef4ddf83ea07cc1ad4ddd86ae0d6c6edc1f31bb30a741264dd789e213a406c4dd5816a0152206c3bd0819374e22f83bd082937460a580c70205373e39c88070ea90d6e369835a9b9b024c04b81de9b970fe435b83f69b9302cc0ab80569b8f1e342e9c7e50e45172622f83f90b92174c3494dc585b60bda6e1c1af0aed37060fa81f70d2513e635b84f908be0fe26dfc45f07ed36f623084149b5302ec6d44dbb816606ac0a881dc9b7311a404d4db7819a12826dac6810d1a13ea6d9c6b10d9d36c622184769b5f005c1dc83bb02160bd43494dad816606ac0a881de9b5702cc6d4c15d00ad369e6c28d8e9b4b056429d4da382963686063810483cf153421f41e183ce023c0f04d9f8b1e116c2454d9d812a078a6cdc0b500b136661f284731b2f1e1c6cac8070f31364e14c8648881b117c20644ff89fe1a0c27c4d918b261b726c7cb350a7e2cea6c6c1af03be162436e4d8b89f613e435b8d889b030edc6c04d8988b215d61da83f88ae315d404b85709b0f02dc02c4d85835e163c22d85769b0702dc02b4d81884a115c2064d7f88b20fda6bec49d093e1a4417b8d7b842e083c00d4d798aaa1b726bbc4050c4635d62a18d738db21edc6b8c81b101535be14f824e9adb07e41254d6b84ca1d4636c87510fda204a6b4c6891acf153436e4d658d221a0c0d881b30639358e2f18d549ac31fec6afc81b1031357606b81729ab7356c57f85071615356e285851115f5356624c849b0035355e312891b042624c26aac1f9053608d26a9c55b092a150a6a8c9410a1624fa362c6950d89) (ReplayFast.packedGroup 6 0x3ca6010804a9e4f1b4c345867f035a0c7c1cc4f25978a17146034ed59daa01a2791c8090e153c8672782ae9e3f0bfc72a4d7197262e7c2e28dd317391fbe33e86d91ae21fba78ecf190dd13c6e34a8e171e331b646b888189e2f30247718c189e2b2d547718b5c9023204436c4f13807a01da75cceb90e793b8e2328ee29e231c3c40387089e1f00cc03b49018da62a7c0b289009e1b39cc785c6db006600d40cc46eb803e1bd4027821f0dfa002c375878707cd39c622b8e709d97113c2298c068def1e4404686f70e311bd639c87410dd61bd437e878f1d953c263788f078e260232782cebd050a1b4c5ca8bd517b22cac2298653153e059c781c08d0e1e1c4c37586f10dfa1e2c765cecb009d3c0604683e70e263bfe3fc878a9dfb09bc1274efb8aee13da77cc7410f861e3a77bc2850da63bdc2248653153e08ec15787550dd61c3c39c808d1de2059c5c94ef7978e302477884530e821bd43c783e707d60ebc2658c0f1deb11842bd4ef383d2094a778c1ef043d3bbe1d783ec9ddb04f408a4eeb826e015a774c3af09ae0fb2773c01504a53b9614e82529dc713c42bd4ec7889e114c75bcbe71ba62f926e4c13d1d552f8e01a8dc896cb374c605456b97c63a3c73a82a11c5a1b4c345856b179e2d3414280a1035a0e541cc82ff06222dfc7718ee51d6e3b1c7138e89030a2d94007801505f2098410c8bac9d6f3b6c0468b2b0e2602cc3788eb70e420452772c44908aa2f646c28bdc9dc702fc0628e8717293ade09b813b00aa00d45b44857973a374c5cf456b9d6e38b41458be31d1e0a8436981ad072a0e6417f83110ad62d1442b825716923b8c3338b590ca608ec4aa4ee39b0a2d7422a81a51db62c7c76fc0371b0d3b6e052813d011a1c3c38986eb0de21bf43908ec38096000408a485787360a2c42b8ec316b202ec04d861308ae2d5a768c03700b13b0e05484491da10ac6158808c90af06740d28b4716ba3a240c28d8503962d0c3338b590276194c42b456b87360a2c12d80a11d863b6c318856b12362e346fd86669db718e47284ec384b60a2c0508b65073618c431c891b1d86199c6fd8ecc96cb0e6c3458e271d120614007801502f6072c17c82191db62d9409d88329db70284014806505563b5638588090ead3ade716828b17c63a3c15086d30d162d3c0d6839507320bfc1888b811daa2fb476f845504ba3b6c5d78b9703e2389c7448185001e3ada76acb81051636143338be90146112476a8b971d92031404687130de21c8408e8115099605042b8858d17d53b56744818503962dac09d8ed49dbf2e041458bed08aa3b6c5cb8e89030a2dac09d8e429db706940628edb1dbd3b8601a80549dbf069408a8137027604f45b58b2d1dbb00d402d4edb8e421bc4389808d0a7e02740518be717d23b6622b809a97c706b45f14e7d9cfa023276bc7f90e412b1631b8ac49dab18c44244ed38e423ae63fc87129cfb1c54732c5d302292f8e15080ad1cfa00f47328e2d0da60e541cc809b07360c447598eb904aa2f8a768c08d0ca60ac638b82b11d831bd43ad4be397c63b1c76684611d9e06747604ecf8c262e7a766cec5174a06945bc4ec5833a06845c64be385fe3b145cb8bcf170203145f18dd30c262f9a765c00507cd2f8e0f886870cfe08bc2f38059165a04f408a871f0dd61bf42d68be3004a0142762c4411d86029402c8b251d7a115c6d34ec3850a3942760c613170d3af605480a5166d3ae60f8803d0d163afc75bc2f904313a361e985ae9cfb0a847328e2d0da61a2c13a8e8d035a0e541cc839b05fe0c4417b80ad01363acc75f8e7d1d6e241c178868b0d1203645b58b6116c60a140ce8441018a394405480a51d7a1a243438b2116e600cc22b845900f6006c21983c69d6f3b1475c4e7d84ea3afc1cd8ecb1d8639f4333847b00f63b045bd8b91018a3ada760c257172a2dfc7608b689d973b1476382571d932e5c0ce8b809d8f2e540ce8b7e9d8b2dec0ce8b909cfb09d475f868b05ee0e6c7618e7d1d713b0e5cb8baf17022dac760c0c51d793afe0c88e489d7b0bc409d8339022a3aee75a87609cfb095c5ca8b7f018a3aec03b801d007600cc5b48e7d16553aee0c881cb16d20bc409d863110cd3ae613a868b0d122ebc5bd8b91175a031475b807b00ee064406c801b0816184c5da4eb7803a00ec0198b65164e39f609d8e7c9d6b201c38f4eab809639360468e4d0df93a3600882a11cca09d471686d30d163a34188822905ee3aac7578bad16fe02b403b8eb5012e0e540c881cb16d20bc409d88349d6b0a84758c1ad01353abe369823b0c6e254a755c63712313a3615086d3035a0e62732c6d31d5538b63698e8d1cca38b41508e9104ea3aae0fc82529d4716e41f64e2d9cca2ee45e681eb1d1a09543698e2d0102021c0cd8e9117e209d414e8399072a3a6617f839b1d4d3a0e6e782aa9c5b38b47488bf09c5b39945dc8bcd03d63a6474682550da61a2c344867f054e0a0413a829d04a6004400a8e8717523a0c73b80a9014a307459f81ad1b0a36a41cc809b063e116471684f7025d3a0e14e8e990882391c04d81bb184539de14086d3011a3944389839b0de20e4439e82ff043939960d68e649cb339dc39c4e4b9c96394460e8e471cb138b609b8151171e38b4182819d1d05399675781371d463acc5d48eb105fe)) (q (ReplayFast.packedGroup 6 0x28f40d78b8d1faa2df453d819b012e02541438f7b171e192c32385b9043e1d043e18717011a405e05280a71702197c5c44f7b947a2df414381af171a3f540d48b791ef6405629f8b86a0133c9c5c14f7b94f6025c6e98415170a0eac2e283e70f1e39b63e18741043d29ee04a86d303d207bc1298b7e947b1a2c33f810f14f640247bd837306120c8c80a90172036027c0d78309051a066c04a8a3d17da2d7409e8fbd1f4e39b45ee4a3d818a0c241468097012a1b4c51e8347203e088c10e85b903d2192c12990218dc62f7a80fc19b203b1d043e187250ace047280dc309051a066c80cc13d1cf5405e53d90091ef60c24087868b0cfe0dcc1919015051a029480b9019035e308c14686d320362f741a38934a037066c04b80950da6094c127801904aa1054728844f182540661468309014a405c0d4819b012a28f437190189fb73f6c04650198da6392c7e28255049d405e04b80950c96191c2dc864d202340441115015851a06a404b80951cce3bcc3a087390f86201c38b87550dc62ea4323864d202a2e5c05282b2a02b025c04a86470352066c32f8ba1014e4036223808c9ef706a48068b9914f6043c345867f064602540d78f7b201540466e782b2a013043c0d48095201206bc8088f271731404604a810f2012402c53d868b0cfe40341918f7b860a3dea3f8c80f0fe219f27bdcf7b018a066c808821d0e821f0c392811d09ae2fcc809cdd30a7e2fd2808c097012a1b6c3698281050e0a3c5f08bd117fe094c7de864700322d4432f841517ee10ec5fa900f883624ea806c10f012a3c9a805cf2717f5402653d810f0d1619fc1b9830906461b4c803c3771269401612a8240a00719841664e67835e2e9251ec6d3147929ee08781a9012e0254345867f0da61a245c98f27035e0c8c5df8bcb14f614fc5e28dd3082a2f0c280801909ae094c5dd834706f2290253dc1af179602540d48b93012e1b4c53d8bbb04a6006420a853f178929ee0d78bcb012a043c7938bbf03522e4c33f86d30d120d1c801853f0ace2f147338a7aa00706a45c98095021e3c9c5df83470d1619fc19186d303860c0c09e886aa0030d1c1c14fff8e021d62726ce4d00a53dee04a86d303d207bc7bd4ffd899615f42b84ffb8046012a7fcc5b90c953fde3258bf09feb0a2413f8be09fe7025c04a844b089e302c6118ff18bc6192a7b3c01f00422d2c7b38b669fdf0a445ef4fed86062fd27f5c097176a374c20a8bb307563fa626b83e49d47025c04a8bf51ba610545f980190756135c75182349fcf0c0c5e84fe586062ffa7f1c5b9045d3f861cd82cc9fbf025c04a85d10c9539ee76187c30e82087400380031cf53b0e38287251d853f7622a8e469d733ae41114fdb8e2a1f943bc4fd9873609541624fd79f7a2d127eac44d08a22e1c6e98b849fa72f841848b809ee31b4c14b8f709fa303140ce8347061205ac7d38ed70e553a4e006808d1d261bb27e7c71704821d363e1874c9f9b19743214fcb8532192a7e2cfc517513ebe0f98fae9f931e2c1f24fc78372138c0974fc5868e2f7a7e1c41517cd1cb60cf872c9f831df43c84fbf8cba0b327dec6d304da093a396c38302d61dec3e1872c9f773c440464fb983e608627dbc71101193ed604684791b2a1c3a7d9c2990cc51c7638e80e49f6302bc1624faf8da609ac1284fab813e3eaa7d6c08f05893eae032804d1f531c043864fa7818a04527d2c34704813e8e31e86870cfe3e8a0a2c145027e2d827d1c5e708b2198a7d0c6d31f3f09ec13c8f9d8526094a7cdc6d31f291dae407876a9f3318043654f13815e09c47894f979d222e5a7cac1f90536094a7c9c68b05f13e4614a822c9f1f1b643fe880f10193e36280815309ed3b860478ee09f17197c32346fb8df61e9a7c4c2951c793e1e24685829d0f06b4748868b1eaa3a1c75982f9002a003c74782188f73203c3dc4f859dae1d223ffc8010ffd3e0e38b808c9f032e6472e8b829eff2de47aa8b608f631ec43e688228f47203c3d14f7d81e20be27bdc25317a13bce3698e55043a3bcc5ca4f79856619343204f77836e0c7a7bac6a70ac21ba27b9cbf5089e2ffa7b7c6d31edd3dc60d983989edf09441278015012a389a7b6c1e904a13dae012804e9cbb06c472e4f678da63d9a7b4c6d3003e00845a88b6d1ecf03240c581769d7f02b475f480b90161b627b2c2a508ba196c32348199036206470b471d8e3a202437f4ecf9d9e2e527b1c15100b5363e6c78b249ec33614234866b0c8d3d7e0a88f5d806e015a7adc45d01353d6623485769eaf0ebc0064f3988a2113479c4f5581923a1a79fc08f1c913996321864b0c9a1104158463b9cca1c5439f808d0c7608923a2c8070e893cae79f8f2b16993d4e01b805a9ea3162c27e4e2b806638aa757cbd71ba62f52378c285011a1c4c378873d03de3bc473b85b91d5d3d3e14e86d3049e094c12a81e91ced3d362088429082e007c0334f4b9caa088c2e28bd49e93023475c8e549e8f1fe439e4f4596fe2da45958f43827204527a0c0a501422c7a79fc26104b62eb2380c7f90e013cf659a8dd316653cee3098bc49e732f146e98bc29e6f0234769811c9e6b132c26b857b17953cce054808c8ed3206c3b44f31817616540f24f2f814a028475e8e71163d3cb604b83988853374c2088b5508523022795c2571691) (q (ReplayFast.packedGroup 6 0x1b8c6095005a02a2e327f9cc230a7e39127efcc0d0dc6302a5f7c717012a025c1c081ad1fd6066c5f781af1fbe023438788070f32191c7f8864d0cbe302c604853f08ea411c6034feb9fd60a241458bf31fe22ffa7f5cf9b17a22f547f88fee9f873fbc7e14fe19fce3e9a7efc097012a3f7c7ee8c0b1fe640ba7efc6471fe2197c605844718113f665f9901317f53b1e7578b538a7e2f721c0cb5307021c5c7cd81ad1d8d3f0e5e8828b17fd3b1e5e88bff1d8e3cfe3098bf49d8f1c5c7cd8ec703362d4c1c08bff17a20a2c0468097012a3f7a5a9cec707022fbc38b8f9b03360dcc7f7808d0e2220243948747209206ac0d78b531e7e05ac7fb8007018603141208b6104aa412c75f8b7b04ba2d1279fc7171f3606a47e2834720592d4e0bd87171f363b1c0cd83811fde023482481af03563f8438987f90f161c4440487470e522fbc0b28ff716a63cfc7ec8fc3200a09541208feb03da2dea802c097011e1b6c03b807d002600fc20a84369fb33c4c7e1d0350dc62d7a79fc05f02fa40d43718b7696a70254047819b0e2e3e6c5f78ec707023fbc0469049035606bc7fb8fd91fc21c4c3fc878b0e2220243a38373012e1b6c8258fc32076401481f8feb04aa3cfc5a98fe508753fae12081ed17722edc3098fea9f87025438b8bef06e63e6c0d5904b011e017c13c8fc3038e0b127e1c71717de0dcc7cd81ab2096017c13c87171f363b1c0cd83811fde023438a87e50ef21c4c3fc878b17de023c04a90370b720fac2b38fc29fef3fdc5ef504b8d1619fc18e8f88a0933b1c1c08717012e02548198fdf9fbe1052823c4170821411609c804ca087105c23950418272045a802cb7f168a2dec79f81ed200940fe04b808f082201e45ab903d8a7e2d7281dc7171f360e047f78ec717de066c0478095008600ec5a68fd916a53f961db84149fc31c5c7cd83811fc240b45ef4fe187023f9481987171f363b1c0cd8fef011a1c444048747068e3f84120825520753f861c08fe520660d1c38b8f9b1d8e066c7f7808d0e2a1f943bc83e117de023c04a81e91f363fbc343867f045e08b42f382ff0cc23f841c1503b87023f9481983470e2e3e6c763819b1fde023438a87e50ef20f845f7808f012a1a1c33f82c9206e19842f350398b7240de11982c505fe0e6c1c14fd9811a1c543f287790e261fe43c5871110121d1c1d683e70b7208bc11981e905fe09047ec8382a06b2e345ba8b5d018a05f40b550338e2e3e6c0d490319d9e2ea2816c1af1fef1b8c5ee4fef85123fba7f2cec707021c5c7cd819b012e025420a8ff717be0a447f24ff79d8e1c5c0cd809505123f960468fdf8e261fe43c583ab00323f8c1f34ec78702114c22881af18450e065f78717012e025434386471fbe197c1c0844b088a303c20a8ea3876e16ba1c0cea3012e025432585b903521c5c7cd8ec707020fac1f384d707560ebc20a81ab170d0e060cd878b0f1a1fe43f287130e4602341448b9503562dfc06284d707020472763c09703361c5c7cd80950c9616e47518ec717de191c32f864d035e2f7460c828908f202342be87191f823f0e1f583e709960ebc2b890329d8f1e743cf87f90efa1e2c38c83e7011a0eac1d78289082a2f5a751c1a91d4606b45cc4ea3812e025432585b903363a8c0d681ab1706031426b83eb0f1a1f94391813d022d3a8e0d781ad17f5391e380879c97df391c5f781ad17c12fbe38b8e47012e02545f78ec717e23fc45f28451035e2fb25f7c7171f36391c5e78097012a2fbc5f28dd317ce3fc4733c61317e12fbe38b8f9b1c8e2f3c144819b011a1c4c3fc878b012e399c5f78ea307ce0eac1d78fc29d47025c04a85b90b763fda733ce470e2e3f7c5f881af0dc62fb2723c7170336025c04a8e470c96191c7ef85b90bc61934335846d1d460a0c0d78e671e0606a438b8f9b0506066c04b8b9d18162f54790853f04b610a46034e678cd611b438b8f9b0352025c3698e67173a302c5ea844d068e301c2148e711fc9399e33587171f3606a436984510896399c5ee8c13068e39c45ae8fe584ee096c4dc4ea3835e391c38b8097012a192c2f185b91f36066c0d581ad1706408c5f98bfb09ae114437b83ea9c8f06a438b8f9b0ad6408c751902d0e2e3e6c2b590231c8e3f9422790309fcb06bc0d587170ad63e6c811902d1c8e06a40cd808d0e2a1f943bc86e31cce2f745c6834706060e0a723c1a90e2e3e6c0cd8fc5035606bc5c78c231c8e023438a87e50ef23f941c1502d83521c5c2b58f9b20460e848165033812e304c6e9841518160eac1f3503188aa114c0d78b64a05f374c609502d9f363a8e0d78b9917fe2f445fd81ab17060314309819b1fae023438987f90f162fd47518dd305fe2fcc815c4d71e6d3b2e7658c0d08963052814c25717a1409e387808ca04b39c45fa50239fea0a0c5e8471783561c5a80fcb95203707bc72f4857889a114442b500997de173c5f24fd7889a11445fa8dd317e53f567ea828f05222efa7eacbcd051a2ffa5b2cb6518253dee29f8be694f7094c0f4821e947b17141f34717835e28f40cd80950da62df45c68a7b1faa1c5c5bf825300323dec5c7828f2012397c052809f1fae2e02804c0970b7217141fc8b849ef728f40d78b8d012e02545be8fd514f6066c32586470b72405c72f828d2011397e72f821e8e2f) (ReplayFast.packedGroup 6 0x2940539073a0b239c45f4507182d240fc20a83b71fba0684046870f100e1bf4371906d9ed63012810c1692041366681f8169202e36647cd9020a02f0e0404e80a5013e029c80b809b08ae2fa47de8b589b3305a41b98fd5207e3f740d0808d0e1e201c38486e31b3141ae00f8068a0cf2d2c5aa85c51e0536661c086d317be093c1298255003207cc2098bb9082e3664011806916bd40fe29f81691fba068460a906720da2f5c8358bf505420a5c81f9074a0d714fc0b4906aa0db419c0b4853f20e540fe052903ea0cf05a429f8c1520ce2f5c1458fdd034241b404680a517ce3a44838506d82d214fc60a906720da2f5a833c53f20ce029404f8be71f7a2d5a83acbc50de22f9a839cc15053a41c63718bf4a0db1c4c3fc873d20da41ac5fa906f9d2215aa836c28b07021b4c5e286e317ea3c7e78f8398a0d71b8c60a506986022f12833c1690a7e30547ee81a107021b4c7cd8253178a00540f481f3051e2ed404680230e1e1c4c40387f90dfa1cf4025821d026e0bfc0968399200a0c245fa506588c641443235063888a029c323864b0c9a16e423a8d9707cd4186052844b1e05417e1598dcf1ca94176221905b875e0f9a0b4c6d302d2252a780c4511e014166052809f169d415e3c583e6a0ab14fc0d090171d5e027c00f84511fbd413e0128fdf9fbe0232809c08d0e1e201c805c79908e93f5e1c08e7788ba37e23adc6d3049e094c04d81f3209d1bbe1f2804d099604dc097423d83d2002c0f783e71fc62f120b4c16702d208f473b875b054a1bbc5fd475b971a0e0436986ef17f60e641ca82ff0736402c7488f9b17da2f74052813d04fe3b0c76d87c308821d6c3238f658c9a0aca73bc16502ce404c73b846d1eca09f414c82a5053e40945e88fd717c2027c00f825b1f7601927b2ce7708ba0e043238f6520a341542084f659cee117432585b90c8e197c809853f047a059c5fa8be7014a3c9c7cd8ff117ae301c13f84511e0539de80986db1cee118c2088415082e0eac1db843f00be3d9413e82a5204a3a547ec4f65a0b639da7a4c257121d39de809853f047a059c1c086d3200a2fd460782a50732111c17f8f271d223e6c5f38bd704fe3b6a11ec16902ce0e04369823d0dde2fec1528399072a0bfc188839b17963d2422e86470c96193432f85b91cee2fb27a4c381054a1b4c1cc82ff0db630640538f4920ae304a7a4cc1908863d947a48bdc9ecb30642218f4f1eaf3a445f646ef87021b4c1a38bdd1f360a7c127904d04a62f2c60981e903e60a345db80230dde306422e90508ddf029c2218e5f011a16e4388864b1012119c3768f57181508f61c086d30a7e404c11e8fd9054a0e641ca82ff06220e6c377845d1eca191c3258dd30c9a197c2dc8bc517ce39de052828120211bbe809823d1fb20a941c0853f02ce1b6c3778e7720af118c208841501360edc056843e9cef303c22390588ddf08f4809853f02ce39dc7638447209a303a11ed0130a7e05a40b2816707020f84228905720ba11b422e8f65204a2fd404f801f0822105420b83ab00ce1c3438587f910121bbc388800d047a02327b2c45d0d0e19fc36982a51eca0e6432583110bd941760b3853f20260f8422890570db641642318411082a105c1d583b7087e017c82e827d054a3a54812505d82ce14fc228905920b7118c20886db082a0edc21f838120a541661c086d317ea303c15280a707320bfc1888bc51e930a1c7a44e6b9cd6023282bc3811cee11748198bd717a21044152864720ab120404d4e7787021b6c73b84630822413420a8bd1076e0a9421f9053815a026a73bc6d317ae2fd4607829d1f36093c0538253178a09540f48e77207f3a445f350138a7e059c1c086d3068e404c7638f9b053e093c12981e903e64134603903f08b24146323809b0cbe413e058827aa09b1b4c825c29f04a60064824c463082940fe6038c0f178a119c0538447051a192c81dc5b91cbd404e1a3853f02ca059c1c083e108a2404c23680bb08ba40cc5eb90170822027c00f809b082e019c13e8fbaa027114429f83810db63fcc2318411082a105c00c83ab076e10fc80980ad1d2a026c14f8bd89fe71b4c5eb8c0f1f360a7c0538ff2a0671174343867f1f360a7c323864b0cb617b274ac0a71d29404e369827d0506026c12980af179d3fce1298bc503e60a345da808d00463f7e38987178e02013a1c0c095012e06a41c080a5013e029c38b8b97168e2e847388f8b20653dee3238ff117ca197c60447178702027c05380971fbe10a40d781ad014a1c5c04a8fd91ef63fcc8098fdf035e025404b87170702029404f80a71ef63fcc7cd86131d8d3dee3238ff11ef63022816cc2309ae2e3a7efcfdf035e06b41c080a7013e409481d902d205d40ee81a86e3206f2d747388c18a06b2d7c7388c1ca05f404c60a502d8e2e3e6c1c0809f014e06bc80b8fdf0a7e184c611502597f62fdc5a8853f2049405e5ee8b4d17b214fc7388bd69fbf1c5c7cd8381014a029c04b80950c8e2fbc0d781ad013e3dec5fb83471fbd3dee32f8b4f17da39c47bd4fdf83560e0404b80950c8e405c34481af0cfe0f8428080a70da6306426b8a8897df2f3c32f8bd887031c5c0d48097012a0e045f78b9d1ba63fc481947198e3202325f7c3810e2e3e6c0d681af1fb23b1c5f78fdf1ba63fcc80ac6132027)))) (q (q (ReplayFast.packedGroup 6 0x1cd638788070e6a2ecc011820897570a440cf808d0e261fe439e878b0e1e201c37e838107c228f45e28f25043e088c005800305fe0c241f6804b170e0e7e265839e947b023438987f90f160e041d78a3d175602645dac57b09960f925d5c70f100e1bf4369825303e62eac5aac023009d28f61d7808d0e261fe43c583810da617141f684cb0af6026412981e91cbd100e046816907021b4c1498faf0b86093c129825503d228f45a48403180d2d2623285c088071c4440486ed0e1e201c3848bb316aa008c2014a3d811a1c4440486ed0e1e201c3848b4900463c045e28b4b075e28f25a4c71110121bb438788070e122ed45a483af003e28f651e806496bb0a440cf808d0e261fe43c5838117ae2eec5ae8bd51dc611945db8b7e96bb0e041d785c507da41742658bd908b615ea53dc16914f6305474d8bdf1f362f341b98fd5033e0e04046870f0e26201c3fc86fd0f162d746068ee308ca2e3c5dbc57b018a0c242658f3696bb0ebc1c086d307ca013c265801f004615ec5af8bb901323bf253dc19f070211a42bb857d14f63e6c1518ff10c8e2f547f9864d176e1e1c3c588070ff21e643898479011a0a0c5f74a7b870211a42bd819f16ba3f6453d8ff31dc613843ad8bbb17b62dfc80bc13f1ff30c2473d4ff39fe6301c5ea8443206630227f9c3e1089611145eb9033181d3f66141828d177929ee1c08b5d08d2067c04687130ff21e2c39e8bb71f7a2f5453d829f1ff13ef6234857b0996067c771875b17760c1c5bf475b853e191c32585cf0eb619aa53dc6d317862f5414f8a7a976f0e04234857b09962edc7abc3af07c92ede1f08bd720663fca5aec46912030a642e0c0b901350c1e062826386123cda0b4c6870cfe1b4c0b489011846098c6e98c0b060e2edc5ae8bfb0b82059c748856b179617c4784c5c512a5170661185c10516114c0f78f018b8a397a5aecbb7033e2d725dbc09f014e40da5aecc230516374c60584530c6e3c0a1cfc13702650c1e0b489011846098c6e98c0b08a62f747cd8bcb051e17145ae839f17f6067c1834b5d92022f7413180a5202e0a4c5f643079ba63c0c605426382d224046118c1304c6029404f8bed16ba0c1c2e1c2931f79098e0b489011846304c1318bfb073e0c1a2e0d06f17950e7e1c086d31f360a7473a8bcb04a60e641ca8255051e07a417f839b043a1ce4403875505563d5a131c1691202308c1318f9b060d098e0b489011846098c183c61317b9098e4808bcb02d2308c227819f052202342a08f0117da18c4148808d0e261fe439e870f100e1d5458e86d305663c841cf825504a207a40f98e5f043a2edc2e185c1060e098c3f74f018e222024376870f100e1c2448086d305263ef4127825316ba09540f4801f080741ac0328403147b058c006490182d240fc4808a3d1e023c2404f80a720de4092784c90102d240fc51e8f0117fe0a2c7ee81a1011a1c3c38988070ff21c243cc878b208e15ac5f08fd91b322fdc7849024a08f05a47ee81a1120240fc51e8f01208e2ffa821d0430c5e4142823c28b011a1c3c40387990e261fe43c58295208d414623c84750ab6105c1f283ab0825411e1c08e9520e23dae7488bf69e030684780829520ea3c0414a8f6a9e03415c1448f011ed71b8c7b5504387ce0fac1d5855b2086104a7b5cfdd0512023438987f90f161c3c40387990e12374c6068bf11b3240d460e8f0984b6115c823906a9e031b8c1c08e951fba023438987f90f161c3c40387991ba630346cc8c1c9783024c1664a3da07e05a47849051147a029404f80a7204a0a5c8394a3d82d240fc4808f0920a22ffc04c8415076e0eac13e8dd31fba0684046870f0e26201c3fc86fd0f1628f414b90771e0217147b58bc0947b05a45ff8fd9147a2efa828c099082a0eac13e8dd31fba0684828808d20af027c05386e32069414637187130ff21e2c7ee8c0d0ace0f92784d03f1e124144052809f014e40947489072a0a324040b48f0917fe0a2c81f8dd31fba0684046870f0e26201c3fc879920ce41dc39e878b1b32414422b8415075618dc82b507797fe2fcc5e186f117c9419e0b48fdd034224047848bff0516023438987f90e7a1e2c38788070f3240fc6e983811d2a41c483350558b8a4152838cdd31b324082833d051181141567488bbea0a30a2c1c086d3178e2fdc0f785c507320bfc11250219d222fca784c169207e24040d083470dc63c227a5c45720a13c26784809f014e40d2784cbcd03de0a247ee808d0e1e1c44389880710121fe437e87990e8e1e2c1208f0917e241b412d83b716be10b42094f099ba630347ee83811b32307474ac457017a026a6ccc5670aba0f9423983ab082e104a480c1691b3224047cd906f17a124060b48d9917fe3f740d08e95120209f414e82931fb22efc5f085c5014a3c0a480ce9502d236645ff903f202e24047ea8285051e3a445de49018da6094c00c8413082e105422b824f04aa19fc6e986870be23f740d0808d0e1e201c384879920d6419c7de80750cce1574318890108ee2f1c2e28c0897ff38b45ff4e959b3240fc6e981691fba06845ef8bbb17a20a3c74a90171e123d2a74ac16917be2eec1478ec7207e02642088415082e0eac74a90549e971cf414783810da60e6417f8f4a8f07201c3c183cc9b3340fc6cc809904fa4084149907120eb) (q (ReplayFast.packedGroup 6 0x2fd2201c16908d2058c20184291f3615ac5e8442982d211a422d84030cce058c5ff846108ca110404c81610d0e19fc36985f10852093c12a8a3d02ce18dc549c6d30c622a7a51eca7b147a2f9c3298f2094f70a141478bbc885301245e78bbb0b8a3c12201c16308063e6c53d440382c605a42348bff08c2119422d809907021a1c33f85f108062a4c2148c0302c63a445a844298db6017c20d843b08512a4e3698bd71e4a2fd41278631072a0afc54f44298da618dc549440382c605a4220816702ca10a411e84031807170c53dce9117a1100e0b1816908d22ffc2308441169a100c5a5442982c605a42348bff08c211045eb8bc508070a3c201423d803e0ebc20d80670e1a1c2c3fc88090f161e6c53d416382d20e040b1809d014a027c0538c11180608f47378efd085236147378c0f176e35d2737c45b08ca302211ec16902c6027c0538e9b014a30446018347013a0e04343867f0da60f8411e8efd0e6a39bc81a85f11ce23c245e34efd852a026a11ec16908c208f274dcd8516b139be1f087351b0a303c6bac613183930466c28be8980736145e4cb590b862f6239ac6870cfe2f2211ec163014e027c052816908b62ecc6078be916b2170c3098bd882c708f40b18734980311b42248e4516bb0a8c601473582d2118420a83b71ba630041d58411082e009402783938dfe20243c283cc82c7058c0b48381047a11842bb839308a6111439a8b5d05462c6c602d06518073bf43234b5d88c210541db8d8505122f1c6018025009e1bf440387391d351cd6737816882c705a41c0823d08c215dc2be857b099610541db83ab0822105c6e983930512067c046870f0e26201c3fc87090f321e2c39083e5180200940b1873516362f94239842904b601a258dc415076e104414a8e95013602bc0f34163847a05a42308415076e374c1c085770822105c1d5857b09960e4c144819f011a1c3c40387990e261fe43c583e51802009438888090dda1c242be81ef001a058c2398f4c847b0e4c0cf8169070208f4220857b163630146038ee309c22e1c608813f1aea3b5460a844916b93b561518ff09aeb2e1c1448ff917893016203823c976f1a1c33f82990c8e192c5a48bb69637112c2228b5c847b0e4c144819f02d20e0404687130ff21c8411e8b1b0c26301c7718465170e15ec06284cb09c2045c09f8c10963708f41c98289033e023438987f90e421c3c403879902d20e043bc857b09962c6c6ba8735180a0c1c6038ee3170d35d61c085770afa0a8c3258d75184317447b04b1b87021de42bd84cb181a2c6c27080c5022e04fc6104d75852a0a9c7bd86470c9a11e2602c16907021de42bb857d0af6132c1c98289033e023438987f90e421c3c40387990ab21cd40f78405060e2c6c81d86410c9a36c46c28bb59e2e2e2258dcc0d1dc62e3a183c19f060d1de62328469181908f61c98289033e023438987f90f161c44404834702d215641c08bb50c262c6c11e857b09960f943a387290012002c1d8816b04820dc43068d74847b0e4c144819f011a1c444048747176a184c58d8ed50e261fe43c5870f100e1e641a381690ab2026422d8c0f047a090412a877917ce18dc12c865307ce11d41d88d768ef3024c04c819f011a1c543f287790e261fe43c5871110121ca438788070f321bf4602903907cd30160498099000a0024026816b026e05ec164864d180a373276acbb507c20e4c144819f0c262f145edcf2520352ed60b48bdb1daa2ed460a84690546191c7eb8efd8c9617443354ed587260a240cf808d0e261fe439e8bb5178a3a6e1808e5497b70e4c144819f011a1c3c403879902d20e045ed8295176a305423486471fae15dc3268c0f180b15f423c4bdb87c205a4343867f176a30542348bc98532191c3258bb78cba17b25dac3930512067c04687130ff21e2c38788070f3205a42048bb5080a29ea5dac381176a2ece22d8469183929ee1f28ffd08e50e4e0cf81690da60e4c2008dd308c2104420a841700320edc53d8bb3209a094c128829304aa2f247228be51802112401284291daa2eda5e4c453088a301481a906d004a3ea40344bb388023abc2228d8517b129ee1c084610af6132c20a83b7075600646e983730da629ec7cd904d04a63f54149808d0e1e1c4c40387f90dfa1e2c83683e517662f0a53dc38108c215dc2be84150756104420b84011d5e2eac3c3878b100e1fe43cc871308e602345ec827d20ca3fba1c9c16914f60e4c224844f16bb3614607439394f60a440cf8169070202343878713100e1fe43cc878b0e420e4c7cd8bd716ba2f54771846516fe15ec06284cb09c2045c09f8bda96bb0ebc5ae8bab87022ed25aec3af1f36116c5ec905d07ca132c2b8857d0c6a11e21c9ca7b0522067c0b48b5d08062eac0b4819f0522023438987f90e420e4c39ac38117863b8c2328b7d0af6031426584e1022e04fc5e443938522023438987f90e421c3c403875506e60e043698735013215ec2658bb31dc6138474d839304a2095431882ae87271c4c3fc873d003207a410f85b907253a6e7e98beb17022fbe09f811a97671c4c3fc873d0e1e201c3aa86fd05220e043698be5176e0954128801503d207cc10e8bb305fe0c247fd8b85177304dc0964bb785220abc3298d8518111cd61c086d3049e094c12a81e903e609ec39a846520a5) (ReplayFast.packedGroup 6 0x40ce5d4902b8dc62e92805c4d720813f5e345867f063a08d2757c28d17752c6e5db8bb505320e0458d85c102c63e045cc86d3070205e40648b6d02723da4220846308d2119c5fa8bfb20162fca58dcbb7176a2c6c14c83810b812ed60b18381013e029c5ac8eb317412c6e0b184691f16119c231844116360a245db829907021b4c04687130ff21c845da8fd71d5e2e847388e5d02f22e2405f80c9204b135c8208b729faf058c1c086d3173a39740bc8b85002a02fc0648b6f0272045417f8f909d5f058c1c086d31fae2e7c6098e5d02f22e1c05f80c909ae41045b84bb596360a240b184691f161104046871110121bb42338463176e0a647578bc9178e2ed46074eaf82c60e043698b9d1786301c0bc81ef081202fc064800d00422dba5e4c16308d23e2c231844107021b4c7eb8b9f18262f1472e8179170e02fc184902a96372edc14c838117923abc7cd8bd916364044810c0b91df940460b18b951cba2dfc369838102f203245b481390042118c23484671fd62f747fe900b8812135c026900987ca3fc674b86fc976f11745db4ee782c60e043698b991dce2f42757cbc90532058c1c08ff10e6a192c32383e10b7210a47578bd91776110c1468b491f161e427f8cbc90532058c231846908ce3fc47fe8feb1f160a345da4bc9813e029c5e44bb588820a640b1808d0e261fe43c58fd7174239c45da8e5d1dd22e227fec16307021b4c5ce8ee717a93fc60b183810da62e4c7738bba9fd7058c1c086d3173e2f5c773cee702f13f5e2028f7a9f17068c0d38b8d1cba2e927bdcf79011a16e43878643100e19348054f798dee41727b9c2a51eb53db6220904d0eb63fca79dcf3b17993dae12882551e413d3604687130ff21cf438788070eaa395481d83791ef13cfe0cf8e9b18213c5e12a8f6c9e132fb426b8b809d4f02643698253049e07a412a8ea696371104222844908862a7c72285771daa2c6c6034eb99d72307422c8c0c9d932f6422c8bd49d7311742338c089ce311a422e8c189837184430587ee9823067c0d08bfa97f33ae40464be5850e39525dbc2991f152ed62dc85bf0c86197460d4bab8526026a54fc44708862d9253dc30104491e46046870f100e1bf402780031cbd10a6369824f08070b0404d41698172077a0b1c16902c6100c05280a71d363a44608440382d2100c2148be514f60a845d5856a88531e4421481690ab22a7c5db8be51b0a0e045e38be918122ed46e9819d181e113c3788f4f17b12f963c8816902c639c25dbca9f0c5a10a40b18bf31e12374c7b94a9f8f2210a40b4840302c62ffc7388a7b1b0a2f1c5f4828117f129ee0b481631d361e46214840302c61e4453d8bff08922a7c2b58be1050a2eda54fc791052a3a440b1840308521e4453d8bff08923fac5db4a7b88da0a8c76a86470c962fcc2e88e910cd51e46236842902d20e0420185770afa15ec26581630da61e445ff84491e123a443338a7b153e3b8c5f286531d92059c4aa4ec98ca611247da4be582c22ef47648b81018a0c1479b4a9f88da199c343867f153e2f92784cfd5176d35d60468ed3022d1e462368429080605a43c88d7504fa191c325866b0be6173c8048281178535d60b4816308061e44236842917f22fcc5db8dd308862fd25fcc3810da60a941ca83990c8e192c1cd82ff0c9a19ac2dc85f30b9e40248088bc2976f10a40b48381080615ec0b18bf31dc613845c18bf9033a04fc726479187022eda214c1690806058c2148d750f223c242b58e9a9e1305a4610c2a31757308432547919aea10a4201816302d21e445ff8453175629ec3c587f90e2602340b38d850cfe0f8434385f1178e199c2e28a928f23100c2148d7502d20e042bd84cb02c61e441528e9a8f230f8478b83810d0e19fc36986470c9619342dc85ed0cb62fdc5f48f09072a0fa41cd87909e2f1a1c33f827d0c8e192c2f6865b178e0a045f447918f220acc3be875c9e130eac1d78415181d3c16046870f0e26201c3fc86fd0f160f9477bc005009d3a6e6c28bf69aeb10a40b48381080615dc2be857b0996058c2228d751d362ffc2b58be10ca611e43ce87f90f1618dc1f54e9b85463a6a6bac1690702100c2bb857d0af6132c0b18ef717fe18dc6ba4ef7888a3a6c13e82a5053e2f445df81ef1cde0f941d583af082a2fd2737c7870f1e201c3e187990e8211e410f864d0b721902214c16902c610a47384a3d86220e62214ce6f070205a420185771636058c214840302d20e042bd84cb0aee15f42228a3c9d371114323864b0c9a16e46014e6f82c605a47378e719b0a3daa5d5c45307c20e042bd84cb17560eac1d784151e4a0faa5d5c453175539be0b183e108061cd45ff9055080605a41c0857b099615dc2be816307c21cd45ff8d7588a618c4601c3eb1b2e11e251ec3af07ca1e1c4038799080a11ca201c16302d21a1c33f845b08ca11a45ff840317e639bc51e8be50cce15ac54fc6530be2264e31b8992947b058c0b484652042100e0b1816908d22ffc232845b0d0e19fc2018bf7147a199c2b58bc70be217143188992947b058c0b4845b1ed6100e0b1816908d22ffc2308403147a2a7c2b58f3e953f05a4234845b147a199c0b18bff0806118423281610d0e19fc2f8861307022f9c7928ef6947b058c0b484610852058c0b4846917fe184c20144299d22))) (q (ReplayFast.packedGroup 6 0x7bc2dc903b1de211343a08b8d16ea1f0c18481391d8537e67ec83810c96191c04d80bb0cd6173c5e18ffd16df2e148118b6e90af2da48118b7e8eb73f640b18381172e2e745c980a50eb615ec27884e116f22e8c0d190168eb7058c1c08b9d0eb62e540f78b97014a3e2c5d288571e9914f629e87ee976b2c6c3758381176a2f265ae82a31bf12ed658d83e1176a39747fe86eb1fae1b4c1c0817901923f645e4829f1ef640d65e29033970e2dc4811c309027239ea7fec163070219fc3448f8b1feb15ec76785769faf0e0475990589ef70ebc2258fd90da60e040bc80c9017e3974046870f0e221c4c40388090ff21bf437687210e7a39947bd8f3596fa2d9c79a90409ef71b4c1c08179019202fc72e81ef001a00845b083091ca93996369838102f2032472e8e6497930f84343867f0c96191c2ff85ec976b2c6c3758163172e2e7c1418bb516ba0a8c32585b920c236147c54bb5875e112c3758163172e0a0c0528b93176a0a7c5ca81ef17920e042bb857d0af6132c0b183e51cde3de66c28ba09793058c5c98bb5053e2e540f7844b050602947c5808d1cbe1c3c38985b9100e1fe432087550e7a1934159837904392ed61d783e102c61a1c33f864b0c8e17b432d8ba1080a418a58dc6eb02c60e043698099088211742348467176a3e2c58d8e5d02f2005406482531dce2f245c2904716dd3b2617f822c97931bac369809907022c6c0bc801504a63b9c0648e5d02c611a47c5845d17923f5c2dc8ec89dcf3fd48118bce9d934154607906117d139b65da8e6596d2419c5bf4bc98da60e043758b1b02f2032472e816308d23e2c22e8bb508823f64046870f100e1bf45e48b73976a2e248338b7297931bac7ec845d176a02645e44b1b82c611a47c5845d176a119c220809301322e5c5cf8ba1173a0a0c7bd8f79082e106420d85b917362d1c01f807b04aa0e8473246eb82c60e043698b1b0dd62e647c08bff02f23da400b80c916da04e4736828b0c262fd420a844108ae11845da8bfb034a3aaa736c6eb1dce0a4c5e846eb87021bac81086eb02c60e043698e6d1d92374c20a8b9d002e05e2764ce6d16363f5437583810da63b2472e81790b82005c05f80c905263ff42bd84cb181a40d43098bc5180e2e1c5b881ef061204e48198118a06b39745eb8b7f03463c02606cb8f17be2f3460681a3061207bc82b90338e461f9439f8225202b16e41fc4ffd8526058c7c58e9516ca3c06369838102f2032405f8e5d089e184c5dd8b6916fe04e418481150e461f9438a808d013e3acc5a64e9582c63e2c369838102f2032405f8e5d1846415c7ee87230fca1c5474a808c9d93058c1c08b9d175230241498b49205539b658d86eb02c60e04764857b099639b42008411082a105c00b83ab076e389c5cd8ba91ae2009422983ed0f071e0c3c34e6d8dd60e04764857b099615dc1f08b1b1faa19fc3448e6d1cba3b3e2c684fc9cdb0f84765816317522e4c5cf8c090b8a0ebc7d783ed17221e3c0f58e6c9d932c6c375816307023b2420a80171c4e40ca764cb1b07c23f5437583811d9640d42e082931fee405475cc6d3070205e405f8e5d02c63e2c5c7902d179a0c2479b8e95813e410a604c16320611bae3758c0901322c6c7cd8e951cba1b4c1c08179002a1a2c33f90389d2b058c1c08ba117523a547674c0982c61bac5d98f8b01322c6c1c086d31faa3c0475c8ffd1cba05e400a80bf0192094c764861320ca374c74a8c08a0cb3b4c5da8459180d3ff65d0845917392ece04c816307021b4c22d8bb308c22e8460781790c2600541298bd89e032c6c375809907023c0474a8f11983a1b8c60c4f0182c63e2c58d8fd501320e043698f011cba05e400a80bf0192094c769809f1fee410c3098eb316ad3c06220809902c61b4c5d48b931d9e170c1298b4703d2027c78046eb9636058c1c086d30dd63ff47c590651f363fbc7888e5d02f203247cd8fef02c63e2c05384411fee023438788070dfa41bc3098b658dc62d92837c0a7171e41b65bb906780424112832c1630dd63ff47c58b1b1faa41927fec09907021de45a484611ffa184c6035065814e110404c83810da63c4472e8179002a02fc06482531da6374c5e18b8516de0c2409c8e7c9da71104769808d0e261fe439090570c262f145c38f4316e1415e5c78b771e862f32769c44100922eec5bf8309011a3b4c7a24f11814e110404c81630da62e745d48dd31d9e2e7c7d785c3049e2e445a38255011a008c20d8f1100d1415605384411ef241465c38b71208f008409c8eaa8dd71a2c33f8b1b0dd6397431d86d3070240fe0bc801520730c747c8463b8da602641c08179002a094c06480bf1cba40e4230863b1fd7068c5c78b871e77184c5bf463b9fde029c220863b206e023438987f90e423cec2e28b8f16ee3d0e1848f428c77029c22080991ef230545e28feb170e18ec5b850399cba0f843698099070205e400a8253019202fc00b80a708da11040b18f8b08d6104c20b9039207d410e7598b5ea07f058c7c58fef18462f745e58b8d16ea18ee0f78309027218ea81ccfef014e02343878713100e1fe43cc878b08e6410c2ad8b8f04c62f3281bcbdf0b8a2eea375c16317521bac7cd8ecf08c240aa375c16317520a440538441172617143758ecf08c240d2375c1630b861bac5a3503582c6) (q (ReplayFast.packedGroup 6 0x2e7c5c986eb089a110c7bc8ba48dd7058c0a283810da602347a7871318122e543fc82a50e7a3c7a31dce91028b058c1c086d30dd605145cc8be11f0239740bc8fd7002a005c05f80c90c762fd46e9841508262fcc04c844108c6115c230841704a63f0c5ff8bfb034a2dba31dc163028a3e045cc86d3070205e40648b6d027202fc00a86eb1fae18ec5df8f9b17a23b9c3098bff05461bfc37781a517f61ce62348c208ddf1bbc04646ff8882112c76a8bf28ddf1c4c3fc87211d92045231dc163028a3e045cc86d3070205e40648b6d02723a240bd86eb1fae3da479486ff10121c2c31d81a517f63a6c7598b510836019a31dc6eb028a2f840b18f8117321b4c1c0817901922db409c8fd71e521bf4403871f0e1e0a0405f808d022e110422684cb0af62fea0a2c6eb02c60e040a28dd30c763e6c77387090dde02040448f8b08c215ec2bb841508223ff426583ab082e39745cb8b9d1752163c1f28ba10f0e36545b346ef9ba610040b183810da61bbc7228b9d02f2005c20a846116c91bbe1c086d30dde1ce40bc8fd7002e02fc06484150826110422b8461082e1d6c4468b6f811a1c3c38988070ff21e643908b671712409460c4b678ca611d2446cb8f208e2dda3adcbed0dc62fc239cc16307022e5c5bc8ba9014a114c046870f0e26201c3fc87990f161ce420a83ab07ca132c26b857b17491bbe0b183811cba2e5c5d480a508a602343878713100e1fe437e87990f161ce420a801707560edc5cd80250ddd1ce60b18ba908a62e5c052845708c22e846cc8ba48e13118c1518c048c7705146e98163070218ec04080891f1611842bd84151ffa132c1d583b71cba2e6c5ce80252012013a31dc6eb1fb205146e9840102c60e04369863b1d6e2e745e180a51cba05e40648b6e8c771bac0a28fd9047a0e04369870902f2005c20a863b08ae118478847099fb208f4200816317522e5c5c98d7108a602943c8423d9ba6058c1c08463209a105400b83b71c4e2e6c5cb8b9d17262e5401280a5009e1bf4403870f0e72023477884450b7216fc5d086410cb62e9a0a2c75b028a3e6c6048e5d1fd61d6c0a28f9b18121b4c1c08179019202fc00b80150dd63f5c72e8fef047a1c246038b8716e204e4446808d088230047ee8c0f1b0a304a446c7130ff21c8408b811509960bfc44647098eb605147cd8c090da60e040bc80c9017e005c00a86eb1fae39747f7823d0e122d9c04647099f362f6c02487130ff21c84384861317aa2da47a2813905fe045c265888d845a02641fb47098e1e201c37e906c828b08f43ad86eb02c60e0436d86d31faa2dcc72e8e8902f2032438481a31f162e045c78b85170e11942bd85771b0a3acc27081cd0cce2e2421d8b451716194c20d814511191c26375875b047a3f545b986d3070205e40648fd71cba40d43ad8fd50dd608f45b98e5d1fae1b4c1c08179002a02fc0648b8d17661c245b3c44d089e3a72384cf6f0da60e040bc80c9017e3f5c72e808d0e1e1c4c40387f90dfa1c8482b8bc90e123d9c5be904516cd1c2604687130ff21cf438788070eaa1c2412a82af0c5e397c1118405000607ac184806916f609bc5a24bc997022dac7a18bbc97671b4c1c08179019202fc00b8e5d1e0230325b9c16307022ea46048b97173e2e745c9844f16e6068c7c58ee316f12dce05281630da6023438987f90e7a2dcc5bc830917f2087431781e91ed52dce0b183811dc640aa11ec75b0dd62dcc7cd8c091cba3f5c7f58c090da60e040bc80c91cba3fbc1f08ecb179241441c08e5d07c219fc3448ff51fde023438788070dfa3974369838102f20324744817b08b62ecc736823d0c26410a5e4cc090da60e040bc80c9017e39741f08ecb1792023438987f90e422f6c6fc8613205a41045bb4df996d2402c5ee4bdb9e762e3a5e4cb8716e2304c09c84d71ae92ed65f38e67179d2dce1f0875b0dd6058c7ea8b731cba2ed47c58ffd0c762eca5dac6eb0eb63f545b986d3070205e406480bf002a19fc72e8fd707c21a245c68ff50eb63f543758b731cba3f5c369838102f2005405f80c9171a0f84765808d0e261fe43908f350eb61bac7ea8b731cba1b4c1c08179017e3f5c1f08ecb176a2f247b782551d7218c47904bc99fa62e047848f36976b2dcc72e8fd70da60e040bc8015017e03245c683e11d963dec7fb8bdb1d292e36369809904a63b4a5b9c3e10cfe1a1c2f88ecb02c62ea45c985c516e63e2c6c2866706fe2a4a5b9c5c502c62e5c0528b1b86022fe242bc6f5043d1d6e375838116362f245da8b1b0dd6058c1c086d30eb6397474481791fae05ec0648df9053e215c0d18f8b1ffa2e045b08b7f0af613840108eb317162d140a2825b1f55215e3758b1b176a1d6c72e83811fae1b4c0bc80c9017e3f645c6857b0996215c5be8b67178a04e408b871f0e46201c3f286fd0e2a2dcc046485796360e043758bb50eb639747eb86d302f2032400b8fd910ae0fe45b7485796360e045c6857b09961bac5da875b1cba3f5c3698179019237e414f80bf1fb216e442b8ef103de1d0481d87c30e0a1c945b98b87061204725b9c4431b0a2dca5c6c6eb16362ed43ad8e5d07023f5c369817901923f645c68f6716fa2d9c5e581391e723aaa5c6c6eb16362ed43ad8e5d07023f5c3698179019237e414f80171fb2215c5b783f92066) (ReplayFast.packedGroup 6 0x1841498253002200a46cd8b2480531b4c030829304a600440a280291b362cba014c1550da601841498253049e09542e18faf033e10a431d853d028a00a459a463b817a183e22c809a8053051459f844f005110a636980610526094c7d785c3049e09540aa819f085214f605a8380868b0d141a086df0fdd10a67658145166a00a4446833f817a08f622d809a82ab1b4c030829304a6170c0a286db0d1619fc3448bb708760cfc2348467047a2e945ce8b99173e2c945c98ba1168e055420d832316f2140418484d714c908f6030833f08ce11a411e8b64867f0a4c2148646847b08f45db806105261b4c12782550b863ebc11b8ff3067e1cd404986d30526094c1c0c01100b10cfe0a280291669055600a868b0cfe1a2418d812d026a055427b4029828a2ca459b8b27163e0a34014841b014601a67dd806880c3018411e9031033e2fd43848bd0847b0cfc5cc81a31f1608f45bc433f833e06746088b83047b3b8c11e40618c760cfc818853d0c1e1c741c08061178a2e1c60a81ef018a0c24371863718260894232857b0e82132c3e18725023901861c083e10dc202d403086f386021e1a204c53f200a0c245e54061868e101c29f8bdb0c2610240628bcd18461de40f7857b09960c1c08e87230e421f943fc86f30e961cac006824102d60074030825502f601dc5af460f8a7a0cfc307871d97ea1c263098bfe8c1f19fc19f86870be214f4818868b0c760c8c36983470c1e2f145c38c151e4a0c24521460f8a7a0cfc818868b0cfe18ec191860f0e3a116c384471d8cfe1a247fa4709868e1b84384871d0f0f0c0c5be471d86122f6a384c0930db61b4c2028a3f1d1610ea370c1450e39183e3c3888c8a7b0cfc818868b0cfe18ec191838117a22f5c5dd8b7f17be0c24227853d07c23b1c232857b09960c1c6c28145165602d45ec80a31d162d3229ecbdf162e1a1c33f86d317aa17c481b8a43068a0d042a086df18350cfe345867f0c760c8c0a282990e122e645cf8b25172a02d44358b9316f20c2430a860f162a19fc3698689047a2e742808ba509ae2904370833f068614f2384c2990c761c245ab846716920a644468b6b816a026a5abc68b0cfe0c8c11e888d16ae2d965fa8b5d8a7e2fea5abc6890cfe08f42808bb70da60d1c8028b57178a301c609830909ae29025abc6890cfe140436d86d3200a14fc5e58c0b0612290420284d1147e307c21d80331b5522360a28d8e8e130a640a28b2b17ae02d4384886b88ce026a384c23d16a518ee31d87090e5a1e1e05a8e368eb73c2c7b1473986022f32396c145166a1c763098b3e8e130a6405c809b028a1a2c33f871d0e122c9238ec469017218ec1c081450d1619fc369871d0a7e2fec5e58b3b068e0544377839b063604b418080bf018e21ac3968b7505f203744fa471d828a1a2c33f8b350e13054418d86f1825a003c7b146ef9e1a36ea31dc1451656054405a805c87030e041448287177d0e067578bd0847309040f78bc502c714fc5e54145828a3a4411c8163028a0e043774239828a058c1c08f9b0de218ec7598e8f0472243c7438f2a8473058c0a2863b0ad60e0437882a11d121b4c1ca8399039e026c234831104722e040d28bec8de305140b183810da60a841cc83111f3608e47668c091d221ce2375c46916b9058e0a283810da61bac0b18e5d02f2005c20a80991e4d058e375863b04720204043814502c60e043698b93172e1bc45ca829d072a0e64129839b05fe006475384148de318ec0b18b9717261bac6e98b9d080208e40448081010e05143788e2d1ae21bd477846f184720204043814507021b4c1528463072a0e64323839b05fe193482f46eb828a0e0436986eb02f2005477286d30dd60e040bc800f002a18ec0a2875b1c5a2ed47598e8f121e3cac10c82eb0de2184c12d8b568de31b4c1c08179017e3a240bd81451eaa397411c808116d239945bf802102721c72375c63b04720204043814502c60e043698b93172e1bac73a829d04a609541ca839903d23a62375c163173e08e40408087028a0e043698c09172a0a941ca839907360bfc82f8e570c9a1d0432386430f86117423385b90f1e2e8482e8b9c847b11a439a4239828a0e0411c86eb047a18ec377c7090ad51bae3758144847b08e41c086d3047a05e400b841501321bba11ec2390c76374c0a2816317262e745cb8281047a38b422985c51e9e407a11cc14504721bae3788e911fad08e60a286eb07021b4c150839906220e547cd8787011622347448f5502f618ec2b58eb3039e026c5b2823904fe404211ccb6b179e2d3c010813904723eaa5b2cb8104fe2dfa446c14502c62e5413f8f968f0f051437583810da60a841ca87871d1205e405f81cf01361104046814507021b4c150839905fe1c3c38988070ff21bf43908eed028a0e0436982a107320c440b18ead1efd1e1e0a286eb07021b4c150839906220bfc7cd8163173e30245bc863b172e3b6c220844b1daa2e72375c1450d1619fc37586f11cba3f5c18f8f708de302940a281631f2d1bae0a283810d1619fc36986eb04fa0e643788e5d063d1bc60a2816317260a047cb46eb8de2051437586391c591bae375875b828a39741528f268de318ec0a286eb0dde0a741528bb51c5a023438788070dfa399430986f117891bbe72e8f2702891bae31d8163172e))))) (q (q (q (ReplayFast.packedGroup 6 0xb60b18347005a00a47cd868b0cfe1b4c0be853d0dbe0c7423b8bb50dc2184c2048b868dc31b4c5c783a1060628ea36fc75b1b7511de151868b0cfe0c7411985d11ec211da204cfed081111de3698477126914f601683a882fb00b40148f9b02fa05146c78da70dd505f60a28b350a7a2cfa0b1c14500523e6c595802d179e1a2c33f83a90742058c0198f6316fe0c747f3893682c700a47cd802d179e0e841d48bd70db62d34050816317be14fc5ee8d850cce2f6421d865308362aca0b1c02d00523e6c1d4814516563b9c0cf868b0cfe0a8c02b8ff3011a1c4c3fc872102c60044785822d1b760c720b1c1451f362cac0598f6300aa2dfc09b8fe0805b00a40b1819f005a1cb4072c0b90d1619fc6cd80111f220c7401ac15100b900b605c80291f360514345867f0da62cac11c8bad006a00cc7b1805516fe04dc0ab80c51fce3e9c17b831d16d21c7c01682f1100e27d438d816501c900d60148f9b169a05145958bd70db61a2c11c8bad05ee366c01a8f0b00722da45e9843d02fa0bc420e88c282c700a40b184290066366a23bc303200910a60b380b9052a3e6c345867f047209e41648d9b00223e44117831d1f460d160d5809a84731a2c33f80371f123d8c18e4167852a17447e64163828a02e46c781af08d23bf20aac11f01b1015e2338ed480531a2c33f802900ae2e645cf8b9702c636140aa8ba90cce0c6c1d4834482ab2e5c6c28ba1028a2c940598b991fb20ea40aa874b03461bbc5bc416380ae00a45cc8ba502c61b8c5d44163974a051459280b3172e2e4c5cc868b0cfe1a240b183a906360e8418085670aba293c52885950dde13ea0b1cba517323e2c7ec8b97174208e40aac7130ff21cf45c98b9906023bcc72a829f1729015e014814502aa2cbc5fa8bbf17c20a040b18b5d035e361474d866702ce1d2c38983a90ff21c8402b813702a22e0c1828fa682cf2ffc5df86870cfe06745c18ee30be22fcc2e281671525058e5df8be1050205145978b5d035e3a6c36f8bb1006e0ea40b1819d1ec62e0a0b1c469035e15dc2be8e9b0152110c0a28b2f01661d2c3878713100e1fe43cc878b02c6015c7908477039a095420d84288dbf11a42bd84cb0aee15f40548443050207ac36f819d17063b8c5f983af1cde0f9236fc1eb0152110c140874b1cbe1c3c2dc88070c82192c3aa864d053e40a4157460b8072360a2e1c29f0c9510a67878b5082c7110c234864d0caa191c3208bfd012a16e42e7857b17e6132c7774155805205140cf8fd902aa10a40d78d8502c62cd45f38c15181e1124054808d0e261fe439083a900ae04dc0a88b8720d23e9a02bc0b303ba3c2c02b416382aa00a42148d850cce1a2c33f83a90b86058c18d8345874218c43698a8106fa29520b1c3a91b0a199c345867f0da62ef458c831b0602058c1bb834480c30ddc03045c39fb2067c3698bf1179a307422180a9011a1c4438988090ff21ca43a3873d0b861ce41d08e4b1e2e08722e1c145167e02cc0cf8bdf1f8a07bc120825504b62d7c7878ebf02f61b7c5bb45418a821fba29ec1450c262caa214c155205e10a40aa80290d1619fc714853d0a7e2f2c58e831b07420c040b1442980520ea21a2c6311489058e2a086d30c22182c1a28a3a82ab00a47ec819f0da6055411b829f049e094c12a81f304f602b42e18f6d013610a422e8be702c6303a2e1c02902aa0a7c369824f04a607cc13d80ad1d1606bc44644298052055414f86d3049e094c0f9827b015a095411b8fd9033e3db404d84690a7a14fc738816381521caa0aac19f02c6025404b864b0b7210a45e28bd7035606bc5c38155182510a60b1808f035e10a4745888c885300a45a987350e3a170a0b1c0290d1619fc369816317ce2f5c1a3831b075241a4204c3a1147508e6054900c82c700a40b18d8508521c7439a874100661c741a380bb1b0a3f640cf853f047220243ba83a1017636140cf90011ce6102211cc7290e8e1b8411c47419b0a223239ac34700523f640cf903d04b6028429f8407179602340f78fce8e3b361429e44299b0a2d4a183c7150119058e0148fd9033e10a41838bc717762ef422180a9068e058c23485770e3a1d0412a872b8742394238ecbbd17762f1c36d86d304ee10ec5a5841b04b626ea183c02908521c742348577060e1cac39a87408e97110c7994741806602cc78781cd00ad1cd60f783471fb2095412087490ff20c0439e8e548e5711a42bd84cb1fb2067c5e78bd901521cd2183c4690af6132c2ac8fd90db61b4c13b843b0e820d1c1838be916b2096c20289ba860f067c221874b169e02a404683070e262d143fc872b1e291d2e221834701661b4c051841b060e26ec12d825d17023d7c5d7474188d215ec2658fd9033e2f3c5a68bd901421cd6221808d1f7a1c4c5ea87f90e570ebc7e4471d9fb2067c2e18b53068e07bc29f8c19088602cc5f680a9011a1c4440487290e8e0904370c2551e1e3afc0bd8b750dbf030c0b545c38db609dc21d8b53068e40f42e1853f1831170e369841b1376096c29ec53f17d910a67ec819f028a2ca459b8b2b165a02a4221834703de023438888090e521d1c120825504b6095c58f8b27007a3afc0568b2100ee030c0bd816a82ab0c24062828d03de407411240618da6101451f4029805206bc014808f1c6e2232014c1450da6) (ReplayFast.packedGroup 6 0x2642444b5b851a067c7354b59899e04725abcb57088e11446984b579a76111469945d98bb2177c3494b538aa61b721dfc3c1077e1a4a5a8c1930db92d3e7e083e4969b153421b456986123a042b44b4b87760f7a5a4c45907f12d1e24b84c0968b0e9c59fc1ad07292cf614b82c49677119c1fc4b3985b20bda59bc0bd20052cd67528b2696671c1c3cc8478966306e40964b2f860a2f92596c1e503ba2cae2a786dc96530a6432e82c8964f0c045f24b25813e007c0254b23858a2c8604c8486963f02e46c88486963b065c36e4b198aa21b72104c73704112c5e1a3819f02d52c561cb82e106b52ace1c4809a953f0a5c0dd833e949f06ec5274a93820a043406582f6950301141ef4a65836e3dca3b4c00f00a90d263b4834894ab11a44d64a51876a0fda186c315061a1a4a527c2a51b71292e182874b1cfe088a40dc81b17c92916182874a94870b541a44067883e019a520c4f107ed28fe22c84868ed31da44054a3b876a13841fb43cf843e1cec3a187851f821df41e783e90a0e17e24fac4d7023926b6152864893570ed41ff48c3899616e41ff488d88ce15d2437c3ad07cd206e39f87650671205e152886a902b0a941cb4813867a0e6c1c7480f816210cc03d480d8176077a404c54d03c50eee1dd83b90d25201e0258e790e95200678c86e48ff31f2c2c047f78176121a3facd9109150c8609786bb06350c6618c868506411fce11187ed9df20f9a3f2c6c3067511de0d384768fbf010c6d747d98502417a27cc4f909f517261de85c88faf113477447d58da637723e9c44507cd0bce34c82f289571a5c25544a98d2e12a2253c697094d129634b84a48fa320043f947af90021eba3bcc80f0ef11e5640787948f9b1fe43e947638ff21d8a3c0c807204d1dfe3c0877e8ee71e043b9475f8f021d7a3a9c7810ea51cce3c087328f971f343e547bf8f9a1efa3d3c7cd0f4d1cc63e687308f871fb43ef47b58fda1f423cbc7ed0f2d1ece40d87d88efb1df43eb479f8efa1ed23ccc77d0f3d1e2e3e187d48ecf1f0c3b347878fca1eca3b2c7e50ec90036404800c8f0b20243c2473790121cda36cc8170db11dee40a86d88ef3203436c477590261b6233ec7f70cf91bb63fa867c801b1bb4006475b868e067c14483828e97031475447478d6638723a0c0bb1b3d0d5e369835686bb1b4c1ae43598da60d621aac6d306a91cf620080608e73111454f4735833e3e2a0a2c1451e791b2635886c88e5b0ef46df472b807236aa394c145167d1c8e0a28b3a8e43051459c471f828a2cda38ec14516691c6e0a28b328e2b05145984713828a2cb2388c14516551c3e0a28b288e1b0514593470b828a2c8a384c14516411bfe0a28b1e8de7051459246f1828a2cba377c14516791bae0d5814b1d091b860ca86dc8dbf06ac0a8812c8c1706ac0a886f08ad3067c1848fa68a7b005c1fc44778ace15a479b44298b2a122a204c58d03c10dfe0d7857a84731f0c3bd417d814a40620b1c28d033e40040b18e5482cf0c1473d41638e7a1fe43bb408d86020c0c66540619d2200a202bc0371ba900a60a2868b0cfe1b4c0148e5d00c20ea418e8057166a2fd45f38b871fda0e8451d808d1f362f5c11d81631c5609da046c68b0cfe00a472e831d00c20ea402b8b8717ce2fd41d082391789019672a823b1d05015e01481610d1619fc72e831d00c2051436981a91d663a240bc817b030a00540468f81165e2f845a88b6d0166028401381671f362f44309825b17fe019415180570dfe1c3404d823517e61fe423485b90f163ba45fd4167811a2efc046802902c23e041828145165e1b4c0d48179001e3acc345867f1cba0c740be84051275058e36989ad06ee26aa046c0291cba01841d481a91d663a240c2868b0cfe0c742038405011a3e6c773837f02ce1b4c0bc800f02fa0c0c0b1437f9f3609dc3698b8116c22d145bf83a1004e028412d89b706fe01a2046c02902c21a2c33f8e5d063a01841d4840702ce1b4c0d48179017e003c7448eb30db61a243798fd902c610ec21e8d851b52182c7c586cd09f604dc0e68429022a1c8c3f28715011a11dc050840916b511de5f68beb099e354453944298cfe1b345c08b8b08130e846a88aaa84730c1449b417d8db6361c21d416783523a240c2817b1d6639740a28b2d16463d0458f8b210506068c013816700ca1c2c40487110e96023459b844d1b0a2cea0b3c14504aa096c7b78b2a80c301840148e5d0d1619fc36981a9207d018601486d3035205e400a80610da63e72030c02903523acc0b08e5d0d1619fc19186db00c23e045fa8bbf16a22f443098bff176e0c145fb843b201d018636981a902f2003c744818501723acc72e8059028a1b6c5948b3516462c8459580610612184c0e5813b167e2edc202843b10dd01860a286db16522cd45918b2b061210143098061167e2edc21d4163880a01860308a4a805b00dc6cd4029805a00a45cb8145164a2e64345867f07521b7c1d08b79063a0c0c49b4029805a00a47cd9031028a2c94345867f016a059c5d3823908522e44019805502ba055c5d186cd05ee2d8c36180e585e224ca016c02d005203947cd8bd117ea0514597868b0cfe0ea436f831d0e122f840a28b2f01663e6c5e882a3045a08cc00881f10ba201545d882751ec204dc12b8e4317f503960a280e5165d)) (q (ReplayFast.packedGroup 6 0xf3601883cc9fdb11842bb4b2d81722cb27f5c317061e07f434983c50035190e0db83968c83190404c86429fcf1a04343868d03fa3ed614a822e99470a0c05486551f691e6e01f80768e6f30e409e8ca28797107c01580a3088a0eb439b8f610f123bfc3c2879d0796144c2394737883e00ac05185090a1a0f2c3cd8472840f081c39b82aa9fc31424286850f16013f6601c80549eab17147aa4fd7892612925e4c49317913da60f58f689fa71cec10f4d839b06161272ac2190b691d36120874d1ca93f3e2508692822f069426b8116801b07bc0064fcd8aa62eba7e4c5af1f8b1a342634fc38b3a16ba7dec63506f2380a778c6850a011d5e1438ef08e6f1cdc3ab4fbb80120fb2629cf490e211cf639e871c9863314c20e8c309f5f16742d84fa98d1a1a0427e45ef8c0e16742da45eb8bde1a042f54fa7892e15445e14f978d3a1b927c7c075087d390e0ce8e429f17002c0018b7a872700941c9804c9f031acc3654f7f892212923fcc7f910453dee35a86ca9ef309ac1624f7384263dc65ea82f69edf16742f6420b83d61e243c787371cd21e2c1058221065217e27b6c01104593dae381878d07ca00140264f698502397a0b3c13d02cd3d9e12982e106ad3d861d683e49ebf07ac7aac28f043d3d3e23987178e2e1e727a6c03900b53d1600980191ab213127a1c5d71c713cf604b809302a6079251ec2a114793cee04980910c953ce61db840e9e6b07f41164f3387420aca795c19d018a0472794c1a51f053c961e286929e3f032c00882dd02053c5e0a5812e9e2b0a1c1124f1181a613b409a4f0f83460472786c33112653c2e1ee80410b693c2623183c5081d3c063e187bc9de71a7c3624eed892e3ba635d86929dcf06b46b84ee38c42157460986790cea3b5630b8ed39cc21b92716ce2d054a190a609c55d0c42304c75c4ecd8d3a1b12211c37108452f6e2d885af008a2f6a211c62b00c61dd43cb84229d971aec27b4ec785be03bc17d4eb98aba150a75bc1830e5e12a2759c03f00fd337e29686cc99b71eac26d4ccf99b60c0466747ef8b361fba645c69705ae0df473d4c8799be322c20c8c8699bf106c20e8cde9a0f33641828d069d5f360c2c14ead8a462f42754c1d902093a9e6af86e69d3b18b43734e9b8d1e0bda74cc54b0a3a2eba74ac23b0c313a2e20285429d13124c2534e878ebe1ea2741c7eb0ee92df62258b7c9d033c643734e7b86c60d2273cc55d0a8939ce00f804d1f5241aa37dc6fb094d2e665cc88109ce32f4c2524e6f853607e41174e6d817239ac0f88f910d720a5416282c9043217fc2ce85af074e0b6436e869305f20c7425981931b4539ae14a8e389ccf00fc03d4e658c4a18dc3bc881d1c050d26312823b069139760ff82010d25395e6a9850b0ab62dc63dc8b709cab09fc7c14e518b1a15e2725c44f075e17141f64e458b8a0faa721c0c51ae938de22687809c530a340d38f069c3b06cc1a981709c071a943734dfb81723ac26fcc0b91bcf06bc04d4ddd88ce0ff26eac293049936fe3308459091136ee149826b03e6092a6d7c0171a663564082481990321fea6d4c41b083231c26d3c6591b3f1be4401413f98f204fc6314d99817602b463b4b79888a2de41f54d95808204226c7c5e30469360e3e5877a9ae30a7404d4d51818203146324d3b808a006a699c5a31a631ae43494d0381260244323406d857a01b413b4cd588a616ec1f34ccd8132024c1c0822e9997194c1594c218362033c09a4c1d89c211941fe4be188be2f8260dc1b306a60a741c74c1986a6379a60ac61906e608dc1aa4c138f7e208c3de87c30c62185c33986e4859f02bc03d42c7859e02441634c11870a0b841aa4c0f903a166c3f84c0d9abe1b92604c67f1655301e29786d0980b19fc36e4c01860633325f9c49117e52ff624885050ac2380c2534bfb8a0a15847ba8bf78b062fd63e5882297e714147ba84a70f4a207a5f8c54b0db92fb62a584c097231ad45c8410d819205c2083c10d001e041a5f5c6310dcd2fa634685ae97cf0a741cb4be1877a0fe25efc0b100f52f7601f842d17b70edc1ef4bd98d9e1a042d84bd78c0a1b425eac68f0b692f4e3d3877a97a31acc3664bcf8aba160a5e6c49117931e8c252461b8c42186a5e3c21305f52f1610982fc97870f5c2634bbf824a2ef635d850097770b645d44bb78d760c725dac4970989099e3a8826697671dd43e1861c97631a342d885af008a0ee41ef4baf892e130a5d6c3d70b692ea635d812506392e9e36986dc8c3718c430d4ba58b3e16ba5d1c7c70b012e8635d81250a4213ea5cfc5a10035151e2ae8546973b124c5cdc7bb17331e942534b97853a0e523cdc7850f352d862d08b60972b1ecc4054b938a2212941e4843f08da1612201c2b9080507060e881c101352e4630286ca971f3e3c3624b8d85b60d525c5c2bf0ccd2e2616a834c970f07cc1264b718f8e160a046cb71011a0c146814b85892615225c1c00f04311bb62e387b50dd92e0601f807896ff104420a83b703cd2df61d78b7b87ce2de67f8804e8ae711940d484e91aba07442b94b77835e37ea3ebc4d70fae371c08e4b75804a2dce052804e806700cc03c4b71811a33525b7c0cf0dbd2db60d880cf02e10456181811496d3035416d817096cb02d45b1c03900b12d862cf801a96bf1b0c2fd4b5d8592) (q (ReplayFast.packedGroup 6 0xdbc36b86d50c3a1f743f087bf0a86427c2b388dd11b635a429188e30d3a1f4417782d30a063b2c4674069a09608dc200806920da24142f9817f118a22f482286311dc61f8446387bf1ace2e141a08bfe82ff1b5c11b840106ca27fc30d86311dc61f6c0bf8a010fd2140c2a6859708da195a100c2452096374c11b840104021a6403489050c3e41a4453461f8d3241a42f98b71151a05945c4876d0ede1dc43ff87c30f7e2e142a48b07091e1254766861f15f6140c5818bb38d6e13da5b8d093151a05945c4876f0ee21f0c3df8b850c3e2c0a291c5230d6613da338c59b0d4a41d2100c245046e1004034820113fe231451581650c422dc433786710c3a3c042a44b7190162ecc3db903884030914034840111821a5c50f862110161edc5c2816513f501a620b82550402024404a809904fa0a74149829f02ea105400b8013078a0edc08580590b6a09bc82a846d084e1b7437987090e461c4c37f8f2f1fba3cfc013806884033e5420b825504a6004400a8019040207cc08584150b6a024c04b847b08c610ac21680590cce0afc36e83950e121c7c3948fd50de21bfc39a8027200524164048253013210541e28ea291e7181440482530526418a404c20103e616c23dec25300321052122c4010da620243de8245120a359c857836f11e52416369890516e2359c1b78ee311d92e6e2498511213e0bbc3dd4b718da6359c7718a1a920b1b4c4828b7106de23ba5b8cd6716e1241651c836f1209091640482370802410434c824520d22b5253ac52509ed09168208699048a20243de8237080242948348a74961f17d47794a75a14e1b4c6e984011ace29d407188ee94eb1a64587849315c2129c3d087a70f6e201484f8ecd0be60ca48068a7495c314445704b0f892641ec58785111736427a852c699046e10048348ae8a0f71a9431b861f214a1f0c1b9907aa14b124c2cd86a50c3e1f743f087d10f7e0b448528b84a08320243de8237080241cc820906914554106200823710121ef483990410da6359c8348b71946214442ae8b71213d430e3ff85f31d99430631a85f51c6942fe18e90bd8362033c0b95041947218848204def8b3637ba85dc0bb091505fe24987dd0fc21e943df817ea1730dbc1b388e6a16b23341b58a12a14f118c32348f3a14e23ca177c7a505de129a855d09f092614445cd417f970a05fc25350a582c20d5a849c6010b3a42aa769c6011f851ef636986dd0a9a202411b8401216642d434c87bd21263b8c47ed0a316061a9430f855d1da51ef685982370d321ef48528ae10c3641a43ee87e10f860dbc3df882111fa2e14701859b0d4a124c0b083730fa20b441ab47bd9dc6427c3de87c30c3e2b9285bc59b176542d611b90af146b286c77190ad146942ce3008df6a1631a9431a86e4a15f28ac7718a26a15b427c780861ea1571ac42f3494592ca0c944a250a98c62264a853cee311ed424e57f909311e542963188637161d428e31886371605424e1b79068a0af144c82b4809869e424c049809710122e9a850c50b15a1427e2498eb89be7124c75c85111be63b3284ec01b05d2426e24f8692a133357c7ba4b098ace2c2284bc0c7063d425624f81291779424e20a83c5076e424436986dd084e4152848c26b0b691f163db87c48b9b11fc5bf434f8da60afc845841507860f145d384270cce19ac830834f0d2617342e1508f885e1b72846c1a902e5422e23d908988c6199a843c2bd04f5421604a81e4a0eb41d430fc59b0c6e187a841c5610b05182630486e4a10307cc2da507f8f4e20147664a4386ee290a83ec6311c6941ee41086e6a0f30f6c83bc2150b6941d63e887dca0e71a5434b8a2ca0e318d470148dd86c20dbc46e506f8ef21ff4766506d91960d94502506b8a2223c2834c61b0c422e52833c8c106d62822832c329066a20da0c0c1810e5e12aa831c29f0cc9418615f83a8a0bf032408550598a22141456e50578a0a220a82ac6670cd60a7c2ff864a953718dc54d48d986c20dbc46c505186c20dbc1b388d6a08f0a7c32350458c36232a821c5111441410651c8b950c353d3e0538f4e9ed7029c7b54f3385063cca665c0a919952de60538b788faf06943eb4569851a15a20bec28102f91f6605287d89c330d9470c4ee38c623b8a786c3371e192d660d28b589c8b114c72240678146019a6dfc0bd1b7d37ee14b8dfa9ca306bc7284115834604527d2c2891f493eae00f8faa9fdb05747f941b5836a3fb27c7c5551f1d3c5e0d58f16947b06dc51e4d8f8546363a81fc3791c1120560dd8814a07b1b4c0bb801702ea025c20a81b300513f9e2e58fe69adb0a6c6b6503b8b8a215a81cc6790a9128ee2328a3aa06f11bc2c050358d0a0d52819c2e1063540c676586eaa05f0a54119502d83e208c2110cf8b044140ae0528856a0531a4418f502785b60d5a812c3ad07d1408e058807c90af3e2c42b501f83d6087280ec469203306ec2bb4f1583de3c5280bc041021540461b783711351403e2a584c2986b051c61a500d8d7216742f3500b92ea17d44b8500986b609ac3ea5005a00a282419a8876a00b0ccc19b885c9c4b13a471240ab8116022410e8e7f023500ce0558032a007028c2248068a0031a4c1dd8ffd8b4a006a6b0c69d1ac21b927fbc3b51afd3fd62e78b3a9bcb07e46f24b1b851a2c6a7f9c0b300b9) (ReplayFast.packedGroup 6 0x28de5c58413002e025c04c89ff076e0f148488a78944b1b4c8338a2502f601a451b86dd2022109c21586051c063b4c217cfb3085d28de3699067144a05ec0348ae50d2e374c200880b0f662e245d38415084e118c7018a3695cb18944d48b890c0a1b7420a84271497118c3314a379bea304c51b4a258822104c22b8463212605ec2088413002e118c22b809701321a5c6e98401211610442318457144a380c85a4a258822104c5c4846308ae374c200880b14961ecc5124a4b8826005c00c841108c6115c04b8099080227fc11b8a4b1c062b9451b4fd58a9a3f52833c17b20ce42940348401214e0dc484750a7a0ce42940bd8069214e1a5c6e9840110161ecc5c48ba7082a109c2318df518262872853c4010c4a423e5c48ba7082a15342138463211e268c33187bb0a22430a852c4110826115c231909397162e22847d09f134527fe0b989fea0cf05ec833806918472e246118414a0cf10046e9817b0822026404b845708c6104c00b908b02e6419c20983b7078a10442318457012e026434b8dd30802202c3d98a251bea16d4847839706b208dc5258a1ca11f0b848048a78944b304c6fa8a24a11705cc34b86231bea289483d823713ff27fc1ac50898cf60bca83ac2e118220e1435a8de5063541b60088f90a0d3158437250638d6a0c6a5cfc5b70b620f6c5cf5055865229aa3edc7db18253ece7d9866a9cab18943ba8e550be617fc83789029f973f2c335504b8d1e1f52822c6b9063d410629386b30d9d40e63028f80962b1a5c36c877b20de1d7c3d385f3094e12ac33d83c9162a0bca81ac09503b939c634b8e70a0631ecc609500381c220aa7eec6bb024a13ea7eac47f0b2d3e7623f86629e7f37948194f2588da18b43314f0193ba279c3118e569de700f403f4ef18652298a4d9c32913653a8e34286ca9d3b0f0c7924e578eea39563e18c129c0718143314df58bfe29f42f58669201a3e226b4c32913612e2600c80131711308e04c8093058a29e2609c59b0c6e185a605c6250c46267a5ffc5f31d3a198a4cdc37106d6266a5e9c36706da27225e5c46d0cd52e8e170838506ad2e4e399818284cf018c1334b89878a0edc72a4a0d87be16d23eec03d00f1148e2918a2d141a2aea291c7dd0a452e16199895c93f33b2c4fc4b71866626424fcc9f909ee0e5c81a4b15840a16da508c63714212bfe27b8aff0a012c1e5de8ecb15ff049429d4afb8d0216ba572c59d0bfe16c42d7821515430edc00d4a7d8b3a17fc2d84a7988ae422253bc385075129361b983a89497188c85b4a4397a612aa51cc6b70bcd28d636982e11a6528c62b08eae920b24bc31b8e02885f118c325406980d2241403488fd174e153421782770582078a506c32514dd27fe0b98b1493f327e40d981b71de20d6a4fcc35506b21a140d88500920b06a40d6835891fb1b4c15f908f04ed23ce152866691bf15345d348db884e2e9a46cd03109fd233e22b848a8f7b024404987bc8fc3024c20a47d18d121b723e0c551174d1dce35385671e391dc620a8457087d12362c1848d0d891db600b8414869b0d344fd835f14111b560648102869b0d9c1b08a7685df37d41a64201812e04b2034cdd3046e1004034855500ea1db482582010c36187c0bc81990daa072c0e68159029613fc17787730ee21f443e047718d321f843b8836120d11dc634c877114f11f865838aff212623f23e0cafb1cae2bfa3b9c401215d0bbe6e980750aaa186c30f817903321b540a5815909fe055c0e681cb026e412c7ca82ef0ee61b743798ea10e421ca4387870b1faa356c3178a4a8ee71a5c8258dd3046e1004249877320d2304c1b3836114f91dce2498697151a0b543388ae921262b9236acd95021209ec0088f9c8c3f005400b82530132105230dc095012e1ef21a0c7b917450bbe11b840106820bbc30d8a1e85df01d42aa84010fc20bbc3df809905262e1420a827b02c2073400b8d950331173600b801302110d0611b84010b9a1a5c03a86d51dc6280434e863120d2186c3f087c30f7e20845c283410dcd17368258dd3046e100430f9093146908063b6904b00d201d446785cd040224a43b989050bfe35e41998ab71572157431b8c228ee7233c825890511e617fc6bc8a9915762c141bb863717fd080603480750eda1734467823708021a5c46c8773120a17fc2498201066629f446d8ac08ee7236403a85cd0d2e412c7ca8dd3046e100424988df120a23cc2ff8d790ee62a7446d8b108ee70d9c2ae909f18162f2c61187c10b8a1dcc5218aa091bf233c11b8401120a23cc2ff8a83158e236e16a867091b301d42e6840111b2080449648d980ea173411b8401120a23cc2ff8a33215a28da2e6c5550b9a026404b81cd04a6004400a817902120662467c0750aaa0afc845827b082a005c0e581bf114f36540bc81988fbb0ccc1948a4c8fa33b8c4c2477186ce41a23b7c49d00351db60bf80688dab0804518461f94723b8c51942ef892601d42aa84010fba1f843d287bf170a05840cc80db09520f247c78457082a005c00982ee8b331aa41bc86e68a47283419689f885df066408480bb048b06f404d42018926155484f87bb0f721e943e38b9282ff15545d340699ba608dc20082451f2a412c100806911b20dbc1b0817f0b32166c46f90930be2238c33f8b9b1ace23720bfc49306c2)))) (q (q (ReplayFast.packedGroup 6 0x276c50586d71629282e1b68d688a833bc44f286991016357c3bd87bf1cf2282c34c8a690a8e1aa42ae82d30a8218443724ef19de20ca4800c6230c4a26c2778c32914b22c562028b149413435c57149b3941235dc778836d136627aa778c6991de242dc5774ef18d3242dc7784d778c4618944ee4a09a0aa2c02176ca3705da410c0bf8a291412286a505c405213d28268398d7721ca28245054d7798160b843bd87bf181639e433e8161079243548004a29946e285a176c17f05da439451b90e713ca1a641708d7715c643ac874824995ca004400c824907be28a2876c199015a01ea874c77b0f7e43a2875c9e50d321dec3df82e106b643a60b08e78a1cf279434c8b0113d62bbc1b690b685db0bb4872cc111bca2e8c0b7816d070a40cc18c86bb039604ba871c01100320f7a870c4eb0d25437e7668bc90ff9437686a87d50b6134c62ce8d3085db05fc86e833312c20bb44ad4e79892639e24efc6230c4a277a856c5a10b3e42b2176c40505d9437651b8b849bbf43542d785b107a6377c8564a1387a616d24d4cd7714260da44d445138a26222a86dc5110a2a22124f4c6210c4a27a248fc91f065a248a86ccdd309ed01c62aa801300e20f6c3b845138a262b8a86bc3291281362e3758d8aa1ab1a3c2d08ae4a1a7124c58050439436410c50b50d1a00a433e510888b06622aaa866c947064a259a850c333065224da41dc33310754166866905921422b5a7f0d0cd20b2145c4488fe115f943365698ae30a0e2b62865c3f70bd543260978318a18f11bc50a4a099442267450486950c560da485b4a0b933e0da450550c5933a0da450450c38d46289a85bc4050a8d145e28b850b110542b6174801b02de2b92855c8850a1e2b62174c2e705d2006a853c5a1040508066e98411040214021a0c46f080a0d023b8c7710879424e35086a314e142461eb8f3890e30ca4438508f8da60b9c2d08692a117101477150818a5a1b421a0c55b0682354a4f1c6230c4a18844f14d8388de360a4f2c6230c4a27926d9c6011b653e5e30086ce8ff3158428587f91f2d41ee78c8f96a0d70e14819504b8b5e412c2db50318c6a17d432b4eb99abe27e25cdc5ed0bd223f623383f68cf3157477189e3173627ca2a3c80b0f6e1dd43e1855d0a8e3ae40b086790cea187478e823711f921c619a88709be70b846f946738c62185c33986e69e7f0e1460886bb1e7d40063ea85b49e4b1b4c00d82e720013b4e1db8412981b202c35286350ac23032730c4d915eb1ebc3dd4ac38da62b0a3e0c2950cc901a603487c1146f154c5d347c18f8210442318457146e2bd272ac55d13f137ce79f83549aef0d9c1b689ce9ae71ae42d28692984700ec0578076971f159c2ae8b0c95eb1f045c48412956f1a343418ab695cb0d6c6ec835695870b847764ab7845217c2513c695171d23f61b983588f831f0403448ed8b3a17fc2d748db8d6e1a4a304c45708c619a21a7c6b9200101a6034834e884f1b4c17086b50d250d3e21384010c122e9c85288db069e10ac2a68c231712105404c8a271452304447e89eb160223b458248fd9226189447e4a2995860932513c9a1144e28a4476c62511d929ae15d83a891fb0ca4535434f869e23f2535ca6d14d623b62ae899a8c13109c2008af511da2adc2ae8ae511b6182461189c9157218944cd4ae59ba610042088aad08ae118c3118df513362ae2476caf5084e2b9447688db084e2b94476840118460ccc5808b050aba18244cd862513d5308e6e9859d0bfe37d42d7846307a61052476cdd308021044209845708c62e246fa88ed06662c045778b050aba2e6e311899a8f931f247664ae595ca2bd64768c2295cb109c5138dd30802157457a86091712268420a862508f6118c5724af59ba610042088a2308ae118c3118ae59bea28a44cdcc131cc227e245fc99b11560da445f48ff86ce0dbc1b688ae80d301a447f4adf81c2129a561c5a121012b0634e909f0aba14446f987bf0f7217cc41187c7144b1b947928580884f109c51288ff97121054209847b11fd28962138069974e01a4208845711ff118c70140698aaa01a2213c42711da2e2446f841291db1f6c5d3854f0a9a2b9420847db88ae2892213c4270d2e10043ed8b89082a104c23d8463174e198c2aa85f3158223b445d88ff06da41ac72a48ed85da23b2560c8cd1be6231a557c82313f11f6e3ed82bf14f2182420847db8d2e374c2008b9b0fb62abc56183670c121044578845708c6188c6fa880b20622c42557c6971ba61004304841108ae118c6fa8493213e15743df882313f22b1c57a83671aed27e631b86a50dc91f6e6b986971ba6100430484110826026422b846307860f146fa8bdb0be62abc31187db0a06141c56f8ad920f608dc4fc47db9d9a0ccc3fe87db15812abe1998aae9ae710041764b9b8802182420983c517b617cc5108df3125919f62498e708c1305fc03442ed89261a7434b909f0aba42ac58a87bf05da208c304867c962b1a5c84f8b9b1ae5289623f8410884f28941b7817b0d2e374c2008ed300d22c545c48ba7082a109c2318df51c06276c312880b0f66304c5734b1591be0dbc07186971ba610045c48ba7082a109c2318df5162a42ac48b5067865226ba808c0ad00ed2c56312880b162a1ecc2888c1315bd3b4e2098b8902f6104422b8ae588c6) (q (ReplayFast.packedGroup 6 0x154c7804b21832e091401f807510f601ac842855300d601d433386dd090e38840144197848a00fc03a887b1c560f7c00c8197215e09d4590825316560a7401450af8e7a1b72590c03f00ea0f7c00c806b16412be62ae8af8832f065c17e90d08a27144c56b4b2184ea199c59082529e03018436e4245848a09d4715873d0dc1091601f8075048a026404b90af04a5091686680f30aa600fc0358245098639bc0358f0121bb054c7738318848b35641218244a1ab3b1c17d82dd00354336136803f00ea21ec03583df0032094c14e8029165642de243866694a718dc5294b7196e224b243dd0b704ea19742d886870b3e21ea85bc29f0b86094c04b8463215f00645cb802910f72d4c1ef487990f221ea856c6bb093e0b9434949418aba2502850c5531ab2006c07684c2a13f256483ac3331249415e5549043066625d27eec1251fba13fc24e83f8a0ab049418c504b9d961aec81fc691063540c629d8bbf0a612aa65558aa50a222aa257cc56715f1224e2ae85671125271e82b89c69e1b010c1ef810905b20eea41acf0d106940064b389470656212a7fec337065a20da523c37906ee291a7bbc12b17793c0617e8ab29de31ad47534ee3819603343494b038d3a2c0a753c2e506353a8e02c81c900b539560e482449c370ccc4ac4def86363ddc1ca4de9a01625ca6efc55d1259369e36e819504ed20ee19a883a96e32dc44b0456f8ade04ac2804a0f8ace283a6b4c627144d2ad614c82cc9567247c8668932923f428448f487d870e2aca43dc87d157521e643c850710f2145443d4879956a143c43c4abf95ae222c2848adc90fb2afc284887c9a83274c28a885099b727542878850961f1adc2f44af5864e212a357c6af092a10142b38b0f15ea150a598c4fd166213da60ac4051a81303e34286cc97ff0ed41fd4bf788c6026a587c567161d2f9e34e87fd103a2ffc3624bd38d7217a258ac6311b4e3b32587c4951bd11b9635384db0dc92c0e35386a914e52bce049857a95d714bc3664ac18926125457e4ab98aa6130a100c18d04012ac6197885c955f1adc3498aad8b463ff2551cd73003529b6422832f12811ec61e884c689b71ec426d45458cf61512533c10f0631298e66d87fa927b2574196893c94530e5c15282a10bd5289635d8e1a8e9b09fc3a64a238f561fea3f3cea70fcd27e65fb86e890031a9c40049e988c63a7420a49e7803212824f0c3bf07fd274627d84fd08ca15da4e6c2a31e6915062a085ae938f2b442868880938b2b64284888493631bac27e4679812e121a176c49d1af509263e3881d0cf10636230841082ff1274349407182fe01c417682db146e1b4c36e8249031a0be22ccc7a50f76129a038c0710b3218140bf899b1362286a4d9ca23080a42ba4d8ca152116287a4cdc6d305b60bdc17c87d5031a1b723dfc0fb042e0bea3ddc0db05f11ede29386ce8b3301c451b817f0b32286c50a8c0b0aba10144cd8df71439166670384278d961b44359853280e3109c2cc8a3705d60bb4038896f06da1b5c3db855d080a266c6fb89e68f6f0db420284932116276484f836d0f761efc3dc87a510461f1c3db89d50a0a19e23dbc36d0d66382c3678503094e038442846798d4e15845124427946e0bac176817f00e219e434c8a3705d60bb40bf85990c46202c3db8d5f00e225bc0b08df7084d166651b82eb05da01c42cc896e8d93158485845999bee05fc2cc81610cf33a8c4e845999ef61a64364859906da277433c89b08d931a646bb90010c4a19e673c84930d520b4c6f789e08b331a642cc407185da01c44b7860502fe1804364836d1222101433c46c982fe181430089e320ea1a643bc881d0d921a6485b46c98d9229642ae8a288d933954579465988de2b522a3d0ed007e0662038c96f05da28dc03886d706da0d9c5e9855d02fe271c202909f1dc6266c3dd89cd13961e9436488ed0a060f247eb40718cb226cc4e2865912de01c42a349d1a1aa2c522a3c69913a2278c3bc881d0a8e157420289f9156240fc53349d1946e30540b089e30b331dec3df8779103a109e2a3855d1cf210144fc8aea80e3271432c896f00e228dc560816113d21a643bc877b103a1efc2ae8e7913f2428c5368599157101c64e2865912de0bb451b82e121ba05844f482e121ba058403886990aba1dec3df90ad0a8a123c21349c58cb20bb46fb86d305da1b742aa896f146e2e444e286991aee400431186250aba124c16986a9138e2784607903e938b1a643bc877b161e20743df81610d32151c73c855d080a2ab481f8a62936737dc17646598cb225161b6836713891966176860502fe17cc4b789b30d32278c3bc87e9128a18c432b846f154619644e849b3946e05fc17686010c0a17cc4b7869905c226cc0b08d689367278c3bd87bf1cf226cc780840513b927ce1ad8be706ad27a64f486210c4a39e42ae89f30f7e2aba32cc2a90c6219624d9c80b0f661de43f489b321462c0c55c8d9f855219626b4ca3705c2092260ad0d505c22c563ea8ae521c616ca587c6051d464372560d04b07b6377a514c6310d521b92400c63110012886230840e849309241ad4a0ba062367c5874a098b3a16ca4d9ce650c6e166c60a42ed85da2884176817f125a26cc49384051dc62b0450f49b385da28a22a0c04504310bb6176817f146e26cc504854106da) (ReplayFast.packedGroup 6 0x128e8698af1162208ec16a84a2937f0db41b089be93cb004400c8a0c920b41cc1a48a8f06fa298233bc2bf04f503ce0798191032a3e4c36e4671889a2d5a251c4050ce103ce07984a30aa61b743438677175a429401483730b6217cc715870d14fa1a240e581910e12130c178850309f224ca33bc0f303a603cc25185530dba1a2433b80ad074e064426385ad07ae3ec233bc5530dba1a24014819117864292251c19509450d264f289db0aba2a3c1b18f1d0cee0d2227cce351d9a1fec6af8905066a294a251c4a301e638ac36e870d03a638ac87a872120860bc40c887088947065407981d301e61b7401e8e2b09f202b403d82bf1f62072c0c885ad0a761c2438a8721028e128c42044f981e61b7401e8e2b00ea086400a801903e243d4390905909f2072c1d381bf0a26314c36185ff0ddd314e33f86891df6314c82990f788f6199a27cc68b0cfe1a2418d8029039606fc0968dbd09f143d60e5853a98a7407459d84f697bf0d8c4d14b1d8d3a289a523ce5b18a5062e2438b8a830f105401440f3830e062c2a980f301fe274e26384718d220be2137cd59098d03ce0c58553030e09bc55980f3098e1a342da803d098e3a6426486830d22126c6ac852b03e20bb618f831b036e04ba137c18b0aa6061c13785b50d1a131c079c0f321a109be0c58553030e434407984c70d2200f4559818b0aa6061c26384c90d06125c6ac853903e2063e0a9831e8317062c369818f05b62c7417c41d1948e399c176418f83161b4c595818711da074403784710be62acc82b82e104de16d40c786810b3e16847379033063e0dcc00d811f12b2295c867426f95660b8482b8b710be609bc1aa837312ea1ba634e86e888e301bc2d785b70d1e167c2d0826f06b605bc00d418f86b6063c5d341d18da62cac038418b830e38ac32690f5031643dc59586870d1616d43df820f17be094438881910e2a1c240e8872109462a1c11d89d283a31c7c38a854f0afa07340e8858d0a6e01ec39c84cb082e10dc2008145075a0f946cb8470a1ef43dc0c54af3811e2bca87bc1cd21a141ce34c907297bf11fc5ef418b8316061c6f78f71007a1f82875d0eb1c2542160928a25176e3ba6150822e9d7314ec3904e65854a192a70bc46507f1358626b8e429493252434a8a4906fa0b5c73d890c92871a541968909126a250c68cc3691cc9291e16c8ee88317006487a8013030e167c2da82190b5e23b47158251148e4164554849d21ee062c1c88e1505b21aec0cb85130d260cdc388823b1071062e554818b164234648004b21865a42120c5d0591c56385416c8e130d76144c0c58693066e1c4437886f3068e20e2523c0190026086471590f7148e43ec1c84a57866e38d4529c637108d291e00c80130be643dc10c8a4721fa070452b89ce83833b343fd8d5f0382358470b8b2114a534667be868b1af11f6662c8d111a321f646844a478be638ac87e8941148e1bc46bc49419d9a0cb43fd894312823ae287ece2b21f7385429d90f98e4235e287bcbdf00f602bc57f432186420c6287ac1871ee637ba77dc09501320fe477d50f396922cec33450e9893e0362873ca79082137be4ac907512e9061e0c386d316a637ba872c96b17e625ba842ca5b14be14445304def830e1b4c5958071030e1b4c595803f00ea01ac1ef859f1bde16c41388fb18cd642143324def830e16b46e285f3007e01d41ef86d316560f2455982e107761aec82c90e512e907062ae8960830f061c53e85ff1bde153c7d882710dba19947d1863f03813ec64078fb09bdf43a412a880f030e17fc53e803f1bde083c873866aa1d703ac6bd4df58d0a0b647108f35076a17b26f7ca7d04322acc0fa81f11bea1ae46f750e9a1d2243a3f0cd7b1c421f826faca7d03e200642ce85ff013218fc6fa8b0f07ed43a60c385ff14fa01d4035820d04e243a487550f18d7243be7088692a1d717fc3348487013211642f5900d045943a631e84870cd53ec63358fb31f61439e01f80af00f60f4c71087e10035295e52b8aba8c331ecc30c50ab876a3882803cb21200e24da52bca5719162a0a28bc5172155439676687fd0f462e14866c4a509220916122895e970b2e144944a9995760ddc54c46e98d8a1fec6af855d0dd1425618f909181a61a4a74dc091011e0e52732c3771cc91f8607582f8830f38ac0c3803f0fc202bc03d842d0e7a35e2733c6bb2135388e74d85b097bb275c28889d28fc3061c5ee83b7085a1f847334e2185ba0b7c00d4d4187aa38825eec18717ba15546a0880f0ccd38461718e229a8320ec36e4bdd830e203c7338aff9e76199a43dd0951c223bb2407c03f101d182604b83f8869b137c34941979a82144a0c3c1970b5a09c40c38bdd0c1242420c3c19704e216b4106821300d601d401f887b15662bfc1a683d5219a03cc00d8187023e0b946ac80d8a19b14e4850434d879241641a6508588ba121a1a6c34d12d625a4311867c95ff2bfc24b8bb095ff2acc01f908515fe38048684aff8d760f7c1da8afea10b33cc3354e2385ca006a679c45b090d2c861bc837d12912846151822e90f72cac332883b9c4600a241acd131a520d1c679419780ea3b4c0cb4245866624aa0cbc03f00ea21ec7158245032e0f545908b2b0e523884867883b106a2842710c0ff21a92c860cb8e2116413c0639086dc9c43))) (q (ReplayFast.packedGroup 6 0x19c6f747bf8c7e094a30dcea10051144e0d4817886ef010c08443499b76094c0488099053e121c33442b98b4227920dcc49d078d05fe35d817e831709e413d82b904a506260c58a570316062407981b907ae10f45c483d70ee106e6033909f219e0734033818b213e433c70089a916e22aac48e89810c5601c449989570d320ddc40590991319062e0c4806701e6062c476861b069206e428983d316222a9c800451394fa23b4022859d0bfe37841ef8bb1076a1efc17c8f7d12823b7480085130e420d3a0dcc0670316186c4768189114e06e41e98b11154e3ff20dcc8a7066e03cc033818b0c360d2453e88ed008a16742ff83df17620ed403887bf05f23df44a080db1072211442081b906ee2fcc42147bf8d161efa453c0f300ce062c30d834911da248c1e980711622229a491c06701e6062c30d8349155229f447680450bfe37845d88ac71c2a0b641a7853b0fdf016c39047bf8d0a37d431f85e68c3729f447680450b3a17fc559861b13be218410c86b904520f4c18f831b0bda17a45cd812b09da18fc79283948317062403380f30fde0d243df892303162a9c29d90011642384a0c5c18b1c2a144a491c7bf00ce03cc3f783491576273c34b807115061894491836317291f8610b87e08f7f03cc03387ef06921efc4a18aa88f7f1efc4a1c3370d2a019c07987ef069201c44a18e15108e20cc68c88388f7f03cc03387ef161e0d265368b2b0d161efc17c82f71efa016c075820f0dfe0d2401487db150e2a840f34b0f8fde06245878e151c2614ec590cedd1e012c468758b38961f019c563c071114f229c4864aa79efa2a6e34586dc93e7409c0d689f28fdf1fbc4ba4923958e273c54186370b363a523f7c06720e62e1454d90750d3a124c487892312920d8c16a89630c4a1fba552c219153b07c45124a9b83122e9a0dcc6b714fa23b4022859d0bfe0f7c5d883f309ee28e427e863d037215da54ac2d91a650d260cb83490e25099611d826495232a942838aa695171c4c1a486fe950f10440a290e694db1b4c5954a57831203fc4e98a4907ba1f846a04a4987aa12642634a338d6e426a4ebcf3b0cd125067be853a926f24dc6868c9104ba33e249bc93704ae09846474937991a096c67b48a792ba2524645893690e31c4c0148a470e19216e2cf8e8c8c3f103c2cf8bda86b30a4c12741c1961e432a0c9cb89081d051604c81448313019c2a9854f0326062455490571c26062e5908974831325d40c985550a9e019c0c480711bde384c453854f0aaa216c2f98871038106260c4819300ce153c2aa818b1be20a4c14b8fb306b217fc6f78e130c3d229e2ff8fb1017619aa30dc8ed0c3629f2438c3371282385452b8377107119e6047867890b73ec479d866490b306c40974735812a3eb230fc9431491186e0228e3107bd065e74d8b3c831702f4591414581260b12033c1d3073603cc326818b0aa62e9c36e806704aa0afc33b8e8f04ee0854106802904a6413475184010c3629e413e87290e261bc40a2857708a63d0439a82b080cf154c36e8689174e05ec0e581cf037e017437f819700ce1c4c1a4802921ce29e41eb8415098e03fc5c443499cea243c12d871080cf0aec6dd8e9100521bc45fb809b1e963fbc22084610e3e198c39a80a30b5a3edc38a8f230056019a0cbc6870e1a2eb42518029074e291c389418b81e621c40c58ba70dba065c10982bf1d1e09dc014861b0c3e072c4534197839606fc29d83491ea61c8438986ff032e096c38884f983e609421a4c67f0d1200b416182bb1d2200a43908dd30136416423084f6831721c40798555039e13e41a482bf041a09dc1298099053e062a1a4c4f9032606fc0e7855510b23ec42f985ff06920ea47098a870731216627c81cb0a7621c47a98189032606fc2aa86db02f636ec1d389d710b2085c17c8e131cda1a4434282df025a216c4e885711126349c6728d0919e23f44688485993ae429442c49d7832e144c86d8a6d1465216629d885912e9216e096873690b3216442d89df176221841908d311cd5218634781f50a81216e2f985ff0cba2a444eb485993be04b4832873710c221644268c8b10b513e60e581890326073c2aa8ba31c0a01c415f8fb1075217cc2ff837309f2410c832851289f313e44ba47378e6e050c09d8c3e950f026415290b694db0d8c34a8205054e35dc11d8d6a946728cc54a4a0d8aee3b2a4efc015170521c6079867710e22e9c36e81cb039e14ec02e87210dfe1c340cb826104ba1c4c38882bb049d21c60c982fd10e1275e4ef89d7141921c60c981bf039e072c2aa80f302f62a1c43889058a261ba6374896e90e319dc02e853b14fa29b454585b10b6e3ec434785a11bd637841d38a1106422a6c4828ae310e2286a482c90520ca27dc1be89fa953732a467d8c951896343c0a1825d1f552a2e2f9865d069329341a44a6da14a14ec53e8a8b0b6216dc33286630d1e16841e48de105760e9c236822f064229b42c2896b17921f1a545c5f3151625d4548cecd100a1f2c5e74a8b93be28344eb8990950f03cc33b807094db29b44c84a53951628ce2888a8693af1a54837836313ad28365488a9b1829128e209859f076e16d21a4d073094625bc1a486e98a2225aa251d0730dd2277c5068a9d13e2128c5194a0d9c6a41bc54d89bf17bd1ba683986e90691) (q (ReplayFast.packedGroup 6 0x3db402c47cd8b761f3466a43c3a0da0162034c06908c20f0a896c72d18e544ae7fc8edf18ed404e0058f549ff337646128e5f81663b426ecc0a9051e19ca6dec44519f231da510c6130f67374c63a4797866e014a3aec2811cbe3c840f481ef04aa376463546438b7206bc23285e318d20a043218b77013631dc0598c250f261d7463a479388861e423aec465035e190c04d80b3184a178c634872d09e205f60be8c628c87173c63e85e318d216e4152829f0c7e31bc63587571e8e1d643a08c770caa3cca30ecc63027e3fe21d9cb430db906d6230819b0ca602a422283b307ce3bfc3ce8b6708f2105c2be8a21036a005c632819f033a31bc63182a10622026c32181d502590ece1d58dbc84b30a1432980a9088a404c1d783ad0766002c05484451682188c21087930f2e1ecc3ba861d04b20ac41af874c86f71d741bd88fe8f9b44a43c7437b8ca60a14054875d055e0da42dd84450f9a0fac3c78eff0f161e7478385fb0c4a11e41bd85651e351f36329828501521d741578369088a2d043e6879d1e0e11e431285630d4e0dec78e47cd8ca616ec3e685f68ebb16ec32980a9088a1d643ae8eff0f3233541f58b6708f20eac1d78561082e31d45108c7a9def1e3c3828ef719a944a63c585f6a24f38bc638512597c2448e3098c74a2430fdc88fc4f1223b1b8c63d4035816600d288dc5c5075a114c1f64f858892029c3298b3300a53b3e767850099930bdc7098041020932d627284dd0d25321627484ef03f932067d28f851e550976640825d04ae3212640cc8104b6332242ace11176d213635d84fa904f209c42688b501c222aa426c0dd01be2682413c855104e038c4264cad9b5232b220ed119196a107463b5119883e106463a4e7385063f7a38bc0a70e2e3b5204fc09f1ce5445e021810a9dab106476a4e47814e11e4723804ca22b39bc7358278a2270d6c0d98354989303540b84c478b0e1b72622c52f0a4e15c2615c49711b530a6323900c8b0b11bc2c2474f8922141c253466f8d0a1a3c2f3461984ca08ec30c874e8bfb007c2fe866f0efa1c1a613cc29188a309c12b8c2a988b096c12e8c46985330a462282611891048607481210a42057a7e2c55107ae3f145d6507787ba41da888c279221f02bc03c510d8b4208345d6510b86e21de2884c4670689441e0ec8530a20b054c18e40c181820462881cc2120d62db2880c433170123e647c80e1119943fe0968015046943f653f8662a1f718fc3324e4f8152393a87ac6b906451aa6354837d06ca3a0286dc5f121b60c2c34950eb89c21cb286dc2a11e690f0e1e18414a1b30c6c18f81b7212a3bb4097426586c60992869c2131f5d2c862a883d709812a1e543801a94ff11a459049cb939608ec53f50cf84ea21c2865c0a50caa3eb2800d0011ff542e624b8f758d76049427e44db89221a9c7ba85610a0a136a85bc54f02e542d60c383b700512e8624b8ba0a1373a642a5851d2133010c2604e8b892a3a2a843c12502bd41fe234904ca0eb154c2634b4d88fe2d3278cc3011e3140fe14f8e769e330a341114ef984463be481247c38d0640fa339c453207519be04f804e8cdb0a7c12946178c4219b43e186170ce619bc78c466d90421dd433686e6a0df1a5c3bc505780260162826c2a50c8d40ae0fc85d1045d409e12d827f055540067ff82aa9ffb3b5c08a4fefa07a1bca7e9c6a30d422972400c80115d13f460228fcb87aa006a727c2851c9e23fa006c28700193eb613f82b29f2707ac10f486390ca15844314f6b83f20a6c1164f67816a0a541664859819e21627abc45f077a0ffa7a5c2d900820be2105c5bf04160f9a7a0c00b1cbd3c967f38e6b0b6900360068fd29e47031c0984f17836e04ca77dce951c22289276ac44308e93a8e710801b01ce0be274ac5a307e617b273ac4910a0e41fc2534a9d85b22a748424e3181fe384a700c6910d0a13ea6fac38b075137ae2a8843e9b5f35642604c8d86e632326b5cdbd21b135a60228aa09a830a04815497f8c42188c4bf4b6781522d9a68cc419079934362288f6099f711142688f6099f302dc0dd823c99ef0a6c04d4ccb88963d5a4fac1a513e932a604f801f100d1fb622981eb0fd9325607184aa99231a3c340831e8df71bec3624c8f857e1992646c2a70751314e7e285b48fb71f6c5bf4c4b853e39747b34c3f8bc6284260ad0b921692fde2228f6a91ff0a14665417d860a05f2338c5590ce122fe47f88be97e7031c78b4bdf8d6a2baa11fc0191b5d019611f806497930a0c7c18ec11e651fb62e287ed1ea92f0e39f87030096000c10f4b95857a0adc04d4b89808637840824b85842609ea5c1c6270ef12dc602183de96af0b7c17c4b3d8a56403a1d2c36905520e92591c3650ef117d62fa8d688e5f124c06f84a70e5e3862590c2991bf12c467e5866295ef18843118af6903320647664b0f84f609e415b8252958f210419a892895771574704406b80d6421a555c095012e191a554c12909fa385c27d4aa782520c7a543ce111ccd2a0e08f831e94730fd431e8a3894db1a0c34280d894af167c4f2c3d50b5d26a62db85b10b3e0f7a4a1c59b1da925063478681063912a62f086928317124c254418983760e52079c6b90bd9019e079818900ce084c6e282f705ba062a491c5a1041a16c2453c85b00352026404825280cf) (ReplayFast.packedGroup 6 0x31a41828c630dbe05443b4458f8b1e15e2800c57b18f53eee63f8449015216e413e809909963eec631800718d20a6c7f8ca2118d5001e0d183091e0e3cdc7a380070449373e32980a904fa0a8414e8c6918d63fe463387571b9e158a7ddc3f322413eb67688c249f2709f414a829718d231bc0f783091edb089473f8f2a9e9331fc229844f0f6631ca5f7cc630b72132c0f78c7917de31bc1528c7f0d6e288427e4bef84fa02440d18309044a1cfc2e9811b17de04dc02a8c24846f16e413e8039008a3094633813f014e3fec37e8ea5046e31ac14d8f9318d108de63385b9046e3adc634829518da09ce1398f489ecf318c775c31118dd3b5606890909d6f07b4143821e902709fc12b9001102609021f1c4cb09ae0f8a5b7c1a50342318c6328b6f0f9b1f346124e6785422d0c00a80d51d6e1a4c73386b704693ade00a82a10bb608ba6aace971d6a355417f83111ce7318c72cc13d023535566b18d5518e636f62dc83ea9b730bfc1888f2b18c5365e63c85f30d9e0524361884a9a7713c463d4bf782ce31a255ec4391b5225a23c3c5d7199a0fe228cc5b90b7e192432e8c7c8763054c63c43a398f6049467c8e97026e36640e480b903aa075c0a98c6d18f215fc26688fb17ee2af47b083e50f0e0e8c1d88eb70a3134661f38ff100a533ee1448f0699f3048c09b82ff088205446128d1919f231cc2298cfb1f5a31fa67cc12508820ff409281511b2e31dc6128085024604dc17f8cf918fe113c22a8c7518f634ec5bb822b18d133e62dc903f0bc631ac6348cf91e29365e0428089088a110c223844918e631d463d8c7f1eae29fc3218c6c9a770494896846d024604dc17f8d9919f5346609280850112366405c84450886111c2248c6d18e631d463d8c7f0c863d5a67dc085011611042298c7f01360a7c63581ef043a33e672c805299470eec69d4c2196863fec0258c67003a07c4012801b077631c25b3c13702923f1c63c4b5f84fa09fc140828518d631a48158c7e8f0b07ac14080a908d2118c63d8c75088a1e143c78eff1cd23c1c10e81a503420bfc6318b6f18c91f3663680a90046013c37e8e971d4a1f34634828103d6376410e8c7f05fe11a42318c7b18ea38dc66581a50342132c6318c2118c91f3663680a90046013c38387990e0a3b0437e8e9708821f342dc82af18fe11a42318c7b18ea332c26584d7099a318c63c815321fe21641888c6518de067c73942af98da02a414286531cde0abc12b8c6a8f9b1104054905d18ea118c63f8653036b06d423c43e3826a318a1c0c0b3070102ae2288dbd18f500260558c69028200243c68fc10ba61c1c08c811b000202040d181a5009631bc63d8c25054202cc3958cf9149e31f41f18c76801302ac63481410f9a30940528ffb0dfa3ad408c811b001202241f247cd8f9a1cac1e68c7c8f9b31dc3e6845308a231fc63d82a316ed1f367b0912681570504140830503d6407c055873f0e86174c7e0811900120f923cfc72b18d202cc7f68b6318f231c41408141060a1e7c6338edf18ee33ec3c6878f0ba639a408c800704391e7e182814103d6407c05587431f823d82395c2a7078631fc05983e105461744737822f046638e47f68c6b00220b8c633827318f201547b1825718c6134448a84ff149e2ea21e1c72b006a318c1e18c6d1fe604dc3cf8c6908a602cc5b18c711ec21e3477f85d30f3a1f3417f830318de0a847b647cd8236066c0d181a518de31ec1508cf9013631dc230911916cd1e7e14284530b8a0c14111873f0e86174c7e08fbb02310f0e395845316ca31c47b0878d0f1e3bfc2e98e690f3a3fcc09b83c318d20a3c2e28305044a001c08c43c396ca31c4059879f05fe0f0a3cfc0b30236066c04081a3034a3bf46378c7b074e118422d8f6718ea31dc3268ed48f1306b4596478599961cae2658fed18f21344395451b8996146c3c2872b98c606ac39547858996134426b8c791ca231ea395c0b302a21da4097451b8996025c2348c7b099a135c63c8c6302ba04bc0078daa8417029c027403187c60f3463c872b18e20eb40ae85f30166111402b8c670062082c63480550022282450843e3879a31e43958c71075a146a1e6c3e318e20eb46cb8db918da00dc1e6851b98fe193c3e643cd98ce31c41d685f3088a29fc63d84cd07ca1e243c28d19079a31d420b8f090b650f8e0598445007236e41d78c7516be3bac231912f0b7e0f8c63482a3068a026c631819b035e06b463d8c6f0afe328c63691310e4e1b0c0a0879f0a3544be222912e96bf00e42228c7f0b762d7c897c3eb09a23d8c6314b5f8c9e16ec5af4db99b7231fc2dd8cd50c9e2d7e3c7878b16bd36e605984451dd60f9c1f285bf09a213346348c6318f60a8c0d58db89dd702cc222878d0f1e3bfc2e98e690f3a3bac8988c6d225e41b2898c0b3053229fc6fd809b068a31ec63781a918c6354418189f49dd71e343c380b308d231ec266857f0d863bac28d506d8152195423c4d9786f631fc32a80a920da11a42318c7b18ea133476a8d97199541b61bd8c7f0caa02cc054844520da1e3c77f8e690f3a11e4897c57f18f606bc04d827d053e0a8c6358c6903de16fc10f506d875a02cc2228cfb07ce318c2df81ab1f5b026c1518c688ac7095c157425987423eb20dac4530fa641741f5825918ea158c0da8c7a9edb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc2dc873a82670a5c22981330e7702e42b4819b16862cb416681530c9a31e4266857f180504ce2e28c69062240ba026c56908a60a2c3c086fd009a04cc2e28c691cd62d52099c28b08a615a4781404d8ad21c647e087810dfa066c5a185b90fa61cec1f5800518c6132c0268137025e04cc17280d31a61265614a82c908c2265463a8abd08c231d482e8fc10e0e15a41358b5596aa319a55ec61318d526560cd85b9132a31a414a8e6f013631ac234846114a3448c63f49958b72171463f84691b25252612b8f208eef39a478a472b8e56319a2b4c0a70e91066e0cd874886bb31fc63a83bd1fe9066e0cd8c69035606a40d68c6318ca31bc184877706ba15a42e980030e06014232fc65f09151e7e72e82528f0f02943a4c0091849182e142860a86bb06ac0d48c630e9631920cdc1ab0012066a1a3c5d7045d097e09e8c248337318c612813d035a31bc0d78c7b04be066c1e7425f835a31bc0d48d5118ca025c04a8b4103d207ec0f881f918ce31ac1ae8347107239540e1889b12920dac0c187330db2097c7d28ffd0e91066e61f8c73107a0254116812318c6066c26b81af18f5066e04a822d0246318c17f822f0b72066c08d87270ba63f043818009184a014400283e88eef06ac3b4c13d18c51d862298455089e31cc63d90eb18e91cee26b83ea8e5716b4638464984d60b22305c651056517e65288c708bef35c47f845659b0231d228dc28f0882119422c845f18f631dc63a80a70f26159423c451988ce0ffa1e6c27f078702e46364083878631bc1e68c6b0116020c13e85f3017a3bf431d845d08ae31cc63f8c750b760ebc28c8c251ed60c44631813d1a3114660fc838087870a0c14883c2879b09fc14583c398da31fc05e845d1df908862df8220870302d414a822f00b200dc01c8a08868b02e41a242ad8046082c382878b055a31fc32785bb0bed0ab6011820b0dfa3a5c231846918ea31ec66584cd09ae132c63c8c6302a62164125c53f18c90826151864881530c3c34983bb01a6356425040358546119c32240318606318a004c031041231bc004860b18c60c0c49c4009815231f47f68c790d8600d463983cd18ee38bc6388031041231bc17f824b18ce00246318f63062e00443678a09142226542dd8c7e8013068c26882ad00121c9c6368fc1052a34345bb8c7a84970bfc01a8c73015231f47f68c79079a31dc7178c71075a00c41048c6f006e07c47b18c6303460ab439287270f163f0402b8cd50b72284463f4035806a00c41048c6f015231f40598c63049631ec0d78fed08ca31e477e8c6d07020c0c1d083c2870300c405981af01360a8c63f8efd18da3fb463c820918de1d8c3ac87611d6a06bc0d183030742050447f811b18ee132c2c7424b8702092a1e7c6e318fd0e060188381187d0f0e0a087e4849731fc018820901571b8c63740578d8617e2018cc69016600c463f805d015231f42de828f02ba054463c8c630d860c1411187430efa16f42fc403198d202cc0188c6d1fda31e40558c7308ce015c635805d03de0a040548c7d016604dc0a88c63060a092c10e809b0e7e0a943b28c6f07421f92055c0a918fa3fb463c8281079a16fc63b8e2f18e202ac0a88c6309a20c1477c40ab815231f47f68c79079a31dc7178c71075a16fc14080b300aa3d4c00e8c6703d60f3a018c0b30062057402e4031853231a405980ab00620e9c18c91090e7500c605582ff18f202a463e8a7f18f60a6405982cd1be2197c12a8c77006231cc23380571bf62dac1a28c6b18de06a463181ef18ca133c64040ab98f202a463e8a7f18f60a64059860b18c6133c05582cd1be2197c12a8c77006231cc23380571bf62dac6358c6f035207bc1848c8118c902ae63c8c7d0da20e9c63783010d86251a054c0b3015231cc1e180ab18fe31bc28d8c6d16ca0a645948fed18e231e43958c6906021cec3058c6309a2068c15687271f8240947b084410a311cee18c81ab02a23d8c0078a7f209604ba395c5d1222902a605980a918d2415c3c340a9815231bc10d80b300ba05446318319061224e228dc3c318fe146c228844518f631dc32d87408a3702cc5b18c710e5631a41e18c7f16be146c7b0879f0f1e318c734876881570f0c63f82a50156146c1048c6901662d8c6388f610f1e39a439d8c6d05021e7c63187698c16054417f8f53203e319a39dc2a5074e3efa104c0b300b20044150822f041231f42eb85d118e60f0c63f4209854200441178039006e17cc50440a98152082236fcbe118e9157e1fc83b518e10ab626881410235092e13f819b035e06b40d481ab18f631bc6328c6307420d1c1818d5107061ddc76b89f50abe31ca02bc46701663b9c14f8c6f01360d14146819b035e06a46318c7b18ca0c246a8855f0e4a08e47608e69203e319c0f9805718da0e8411183830b720cf4324824b0c9a0954156405780ae09ac0e18df08abf3cac5ac84cb18f236ac00988fc841302cc7738c6b050e3b4463381eb00ba01640a8801d18c637ec1828c6d043a095c104873a815302a463485d7199902a622f8c7508b231dc2328441016606b440b8c7f015231b45b28abc81530a3c0598ed118ce07ac10d8c7518f631dc05486530ed236a436f821d0e863d1c3cc8f070abe36c23b4cc6703d6086c0598fd902a21b7c631821d1cd23ca236fc2ff0166) (ReplayFast.packedGroup 6 0x176423b8f070886113451e4317862e17662328467079f0f3c63d431796860c5c63280d501ae179429e45198bca0fe223bced71e8e04744618f14862f1ecc05f80d118c6068c034839f062e31a4184847718f6005c28c83ff0996101c79b45198c26190c63f439f88ca117c5e0431780d2034463181a302c20e7c18385d3002e005418b8a2118fd0c5e15185e3062d0e7e0688017002a11041cf8d8f0bc60b9487483fe873f31fc22787b2862f08d41ff82ff09963caa068c017019e31941cf8c7f01a20c5c639851918f641245ad4317862e0e7c63f82a318d20a94637829f18d62c9c18b839f18fe0a6463687870eba026403480171e8e343478340d1862e0e7c63f82a318d20a7c635829918da1e1c1528c6f0132033c63280d301a22d0c2dc85d91a3231ca1cfc317073e31b41498c6b0132005c3098cfa873f0c5c04c80d301a2005c00a8b43073e31a45208c730bca0ffc094823094830c5c1cf8c69054231bc3ae84530742393c3718a3d98ee17de6c28c7a873f1e1c3ae8317013201a400b85f718f611541cf8c25147a31cc80a8787203631ac14e8b1b18dd28f63c385c51ed244ac633439f8eba01a47838eff1f0639a40cd8a3d18e617147aa8bf90016000c17f83ed073e3aaa51ec75d00d20c5c04c87918f223f7c2dc855f804a157a2fbc0170bee11242298c771bae31ca2fbc7870eba0c5c0348f831cd217dc637875d062e026400b8a41199917de04c8091053a31ac0f78f550bee31ca3aec317013202440678c6500d202040d0819f18f631bc5278009054231fc6128c690bee19cc63945f7833617da18bc0cf18ca005c53d8db118e60c5c0d08a4118f50c5e0cd8a7b013636646c98c7f068a31b43298449013a28f4637831718d2371c3ae4dd789e235fa6e3cdb118e629ec00b90149b63364c63f819b14f6026c18b8c6900d202746cdc0090ce630926c9ca7b147a31bc06980d1002e2d0c73285b90bb231cc67d819b14f6026c04e831718d201a4225800910ae30926a8c45f08ce2942640c61318fd29ee53d80cf18ca15a463b845b08ae2f0253dc441062e31a40678c6500d229ec0d08c7b08d211940048c7f18e640ec6124a7b88820c5c63480cf18ca01a47c18f071cd23bfc6408c7f14f6117c63985c5202611041f34a7b819e31940348441062e31a46408c7f1e0e3bfc63a853f18f6119463985c520b528f60678c65147a29ec640c46908c62f0253dca3d188e033c6328373062e31a406980d1002a2d0c64085b90bb231cc53d8d19833e01a400b901b1a1b112c67dc41518e932063258a3c8a3313c428c4c4b9b32026a623c19b013a15a404d845d18ed28f60cd8c7f147a02742b4809b18ee116c88e4a7b988e31aa51ecc7f019e31940cf831718d201a46258c811f063c1c7348eff147a132c88f8c730b8a0fb40058a7a947b0c5c6348017147a17141fd8c72999b31cc2e28b1a99030344067845508a6113c63d8c7318ea375c7ab4c4b98fe16e451ec0cf18ca0dcc18b8c6901a201a400a8c4718d60c0451e4c4786ae094a51ec19f1e2a3d1c31c8f06862f033c63280d301a201a40cd8b43188e0bfc08f831118de067c18b8c73051212a463f8a3d1f2a114c6358c4b1f0608e43ad839b07422cb46364c4b9f2a31ac0cd809d0ad2026c63b845722450c5e62380d101a62d0c18b8693002a177411745e58bba17943494c47802a08b2148c19b13ea047463d828b899613442bc858d18f10a2600a822e8497008c09e880680d3092c13e8015045a092c1448c7f051631ac7ca829118de0d4c6328017001e0ba40cd831101b201a46398e251ba62f0663d8b5b8a7e31d2034c017001e092c1448c7f051631ac7ca82e9052231bc1a9831101b20e141428c6d1bca09ac17d827d16b631d420a806917812d6e00b800f04960a2463f828b18d63e54174829118de0d4c18880d9093e318c17f8c65010e02fc5a1853f18f615c41e684d1188e31e21e6cc4b02390a26125827d017e00541e6846708d2118c6398c7b18ea0a2411a82ff16b6318c26b89f51897371c6654b5b802a092c13e8289046a2d0c06780d3062e0c446378c4b16b528f617280cf06220d5a144c3cd08c631d42348c7b0496005c0078b4305120ba429f84a901ae3192144c3cd0b72118c63a846918f6119c639824b04fa02fc00a819b04a631ac1448c6f073228f417f85db8fae318a1e6c27d002a066c04d85db04a60f3463545db84fa092c00b800f16860ba4640864b0953176c2544c81802e066c06b849f082a319463a853f2001092e634828d18de0a046368dfb18d20a04636828d18de09f45a2828f18fe118c63a846918f60a1c635828d18de0d4c1254c3f83f200641fc8c7f18d6117c891451b8b7a0a3c10f87430f32146a112c5b9002a00440cd8b430ad208946318135025a3c4435b81371cba37040fe8c6b18ce31a46cd8c2519023ada112c5b9044a31a40fc8ff0844b30fc1124c819d4a1bf47fd4225851e11242b481e91e0e3d1c1828224987f06940d18c7b18de11946fd4c0385c62adc6b94b5f851e135c2e28f6c96b70a246354b5983de15a41808b5b17ca31947a38e2919f631ec0d18c63019e2d9c0294b558ad211b463a841d088611ca3e9c2991eb51cee3a18ea51f821bf41f3800500a104ce0a98f30809b114c02681a7034a31bc6318297074e)) (q (ReplayFast.packedGroup 6 0x97c63980d518d2059c0348d9a8103077406a8c6904be31cc0688c6300d2020408c8c7f0b8a001c6378297053a31b46358dcf0eae31dc3a18fc11c96446c63a8d8118e1020604c81dd01aa31a40188c7b04be31cc0688c63017e02042b4878718ee31b451082990526047463f8c6b0e4a17143bb411983ba035463480d118c601a405f82a518de068c13140d5806231ec12f8c7301a2318c0cd80d501320a2c08c85b901a2318c06a829518da1e1c03482a118de068c7838eff04be0fac639411981aa03446318099006231ec12f8c730232132c2688e5118f1046606a829518da1e1c0688c63054231bc0d18069017e005479b82ff046103560188c7b02d6319406b80d501a2318c03480bf002a066c5a1816703ba046463f84a908d208d404d82ff1e6e068c6378e6715e504660ee816f04be31cc0688c63017e00541488c25051216e41f5878d0ba608b417f813d02310c5e09e8052852305ac63280d704be31cc00b800f002a2d0c116822f21e2172c63e838106f631b20eec25f18e6034463184d118f2132c0188c7b0b1a15c20b7c03118f62ddc63b4167833602742b4809b08b631da018c01502ce31a401882a11d92059c63480310542034463181a504be31cc26b8069017e3cdc00a81dc8063059c634801518de00c40b7878718da0a540eecfe3052105be637825f18e602fc0688c630062069426b80691e6d059e18b816718da097c639816f18fe17140ee80d118c6069426b8069017e0a4479b41dd84be31cc0688c63017e0a4c14b8c6b18de0c2423b89f482df059c63680d118c6069412f8c7309ae05ac6328069017e066c14c8c471aea3cdc09b82ff061231bc1d380b9071e05bc0ee416782ce1d22183c5c50471059e3c380d118c601a40d2816684731bdc7a083ec82d70c1c11c8c7f02d631a40688c63033a01a40cd8299188e0cf45b5816718490cf611c8c7f01a2318c0ce825f18e601a4220846308d21c6463a8c7b1f820ebc7f4430781a2318c0b58c69060a31b419e825f18e6066c53d830718d9102663d8c7908d2394219ec787047231fc0b58c6901a205845368c6304be31cc0cd8099054a0a7c6378c6b06122a7c228844518f631dc2bd8f59093e3d4211cc16b18d20344631819d04be31cc03485c508a6102411c8c6d0f0e0cf41848a4118dd08e6204809904be31cc0b58c690b8a0344631819b05260a5c6358c6f03de3e4c1848b5f0996134419e8c7b18f215a411c440984be31cc0b58c690b8a03446318409060a0a42204c0d118c605ac634830506790e0e82e8c74867b097c639845301a2318c0ce806902d631a42e28bf88523097c63980d118c602fc0cd809d0ad2026c63b845b08ae31ec3eb8c7482d700540b582910f0e3ed4636429182c205ac14880d118c60cf414d82a118d631bc1818a9e867b05ac144429184be31cc068801503361104229845118fe31ec151823501360b9406c849f15e505ae0b0825f18e6034400a819b02d60a841488c6d045a0bfc17280d9093e0c1c220845101362bcc63d430781a2318c0ce80691db61d22148c0151f220344631819d00d205ac150829104be31cc19e8c77088a0c1c2e980bf03360bfc6dc8e7d13ea134409b8c7b18f20e9c05c858d03c90cf60b0816b0542097c068819b017a1f4c52a83a7166d0a462dc825f18e6034463180bf002a066c04e85690f0e026c63b8c6d08b6115c7c88c7b18ea0bfc3eb416b81a20584536801502d61e1c6368f9105ca0c720b5cc6f052231f42e88c7f0062097c6398453153e31ac0b5833d1f2908e62bc858b18ed05ae12f8c7301a2318c0ce80bf00d23cdc2688c7909ae31ec73e81371f0608e47db8e9f070610240b54a9f84be31cc0688c63033a02fc0348f3709a231e426b8c7b1cfa04dc7c182391f6e3a7c58b875b081305ec1cd8408852331bc0b0825f18e603440cd85f314aa0a8c1488a7b88821114625429181a2097c0b085f314aa0a8c6238c63033a31cc03480bf060e174c01889f518f611a41484a5594da19bc2f3868d01b1170622c8c76862f03441828c6284bf097c0688c63062e1702520c297053a31b4635878720350c5e12f82ff002a3e447b5822d18da31ac1508787062e31ba510c0d118c6066c54f80bd18de3bf41848c68920319343298a5518fd230e01285690e2e11d463a8417081917661a98c6a8b830c14634425f8b82119463d80d118c611040d2845918ee15a405f80691cfa04dc049800f00aa097a2e0c00f118631dc2e08d87184917062e08c6d002e0fdc24f84cb07f2034463180bf0bb2138463d81a5023a174c09e87870b720344631806916862f0c63485e50bc6035463f8c6508aa390a2ecc5c118da1e1c00b83f7093e372c06884fb027e17642e9870300a5230e0048c251186170463648c3802e0fdc4618c7b09c203442ec85d3027e1c0c3d948c38ad2005c1fb84cb01a2318c03480bf034a111c79b47b38f0e014a31cc639009d1d765b98639800608722ecc0d118c602fc26584e1027e04622e0c0d118c602fc00b8443052a0a5c1498c6918de31ac1fb83f9099616e478784779cfe3c52221c19b0b810c5e0cd831718da110c6348d51204100c60688030888717640688c6306120c5c63681a300d202fc00b819b08ee3c1c31c890118fd0c5e0688c63034601a405f80171ba631d418b8c690612) (q (ReplayFast.packedGroup 6 0x44946394083823210f2040c04d18d20adc2dc808118e617143208c7e8103066c04d846500ae119c63f405798f60e9c055404d8b72014463e82951cd639bc0268c770cc209e4164404d8b72014463e8e6f18d6066c02b8c7f052a026c0418c73001230940268c7b08c2448a02bd115165101460048c25033601442dc805718d20f3c7358c67010631cc2dd8c7f01020ab2041c295001230941a385c080af01440cd85bd0b7e31fc639829910d501461108c7f0be60024612819b00ae014463485eb051e0e5c5d5809b18d6021414b875718de3a9437e8053026e059c631813f03460c243b08bf880a3015c1108c7f0be60024612803103363bf4220811118e619bc2548c7708ae116c0418c7518f60ebc66a8fc10e0e13747c48c670046134c0288bb9022d13760048c2507fe3c0c08a8116895300246128031168615a42698c671f1207c435c8ca318e20f8c01282259f821c1c1054111852a00c40cd863b07e231dc088801d003608a411241118012309414a819b0c7631dc32781110415015e0048c25033612a463483cf052a39ac633805709a631cc31d834718ed13560fe822e89a70024612802316fa31d422b82ad855a31da254c22118fe0024612819b051e0e5c5d5809b18d602143ab8ea50dfa12a4639845310ad12a60048c250abe013a1cbc28f001230940cd80990882015c42b8c730c76119422f8c7718f631d432787930a3606840d381ef18ca31bc63583531b7607ac63340578012309402b811684430024612819b01020a6463b809b0ad21104233846308d231cc63a8c7b20ba1e3c77f8e69072e2df40118c671cd6088463443978336020463b8009184a118c63a846718e641747e087070f1e39a477f846918f611042b48299044231a42f0804f001230940188b43000200940118c7118ce3e240f88ca305fe0c3c2ed4221801230940cd8e29044231bc17f83a7072d11de69d8c6288eb139c09743e79d8223fa1f1c44510dd0a766398c69053a319c1f38c7f1bb21d2214ec2810ad21104049803103363fe463f846308d231d463d83af053a3e0c3c08f071cd21bf477f83e507c60bfc31c8fac853b00c40cd81a518c6002408e8c2519961e3c7e08e690e0e014c31c813705390f9e153809903361e143e64343854e31fc2318c7508d231ec1d781e90ad21104018819b1682086c0f881f918ce31ac13f825708ea2524783874d0caa3bfc1f283e70c2a0f8c26a84d309ae1bb463183431dd511d604c819b07fe2dba221c46708be31fc63a822f03f22af21ffc1a5034e3d9a1a3c11b18f6111c2b48b431cd6319c011844308ce117c63f8c75068e31f4327804f0e2e1bf43838c711d6a1e641da84790afe31e41fd84cb09ce13742728c6303fa069411a82ff1cb10d1e61f83468237066c2329021183a11945a18c6d08ea0ffc26584f1190a318c09f87b30dfa3ad4118822f05fe0a8408d81a318dd11d600c83bd18ea39bc508842b990231aa1e7c19b20410ec62bc8c7a871f38e4633404998da0e3c38187650be60124281809102921b0c11982ff0fca0e8463783110626057c367888a871f02740ee4209812238e463383b10dfa3a5c0488e3918ce0ec43828ec1013a024c1e78381071e31bc636828304120e847b243cf812238e463383b10e0e1e640998c77088a332c1f28c7507670eac04980910c8a0274049864d08ea105c20743b180460274027438f8546133463d84691bf10e06018819b09961344631831102690cf614087870062066c3808f4700a61d7409b813f053b0bfc0964291876a1e1c836847918fa194c7fa8c7e851731f42e78c7e851331c401289010e2e1b7a131cc630346187212fcd8918e105be6358e1d18c904ce0998c7d08da3664636845d033605bc63c809b0f0e09f4152829f054631bc6358c6906020e845f28f471d4a1d6437e82ab04ae319c76f8c2503bb0524029417d876a3fd20b7c65b08ba10a20b5c17d184904ce0cd8080823312242a6848a822b0c44055405780921e1c636856918ee02740cd80850fa618ec08c8c7f18e61e3c2dd878b00ae15a463b819b022a04ca08ec0310336132c26683b1025d045e3c38c6d0ad231dc0cd8049010a045c19f8c7a822f1da4631878718da15a463b819b0092021431d8c7302321e347e085d30e0e047408b41158f0e31b42b48c7703360124042809d074e31bc3e9833f079d0216612878718da15a463b8085013a00c40cd809905320a541498c7f18d231ac2de87570e863f0408a8c7319aa391439d83af075a132c09b8c7518e204bc212813f0b2a121a08acc250f0e31b414a8c69053231fc2de829318d61d5c3a1877d052e31bc08a816702a6015a0b3c0310336447c097411598c61e1c636829518d20a6463f85bd052631ac3ab8ea50dfa1cfc2e9829718de04f408a811d8002014202bc05718f104660cd809d0ad231dc3c38c6d0fa631fc31d809b18e6115c66a83af18e90446894870481a30a5c06840d5957a113c7378e970b72175c82d8c7281a302e41d382c4810302f43e9403184be31cc018806988a2111451e40318102046463f803118f6059c0ee80d518d2097c63980d118c601a40048a7f184a31b4782811d0f1e3f0473487070eba0444029411d84be31cc08c8c7f006231ec0ee8469002e332c1f28c75075a103c638842b07650466040803118f6) (ReplayFast.packedGroup 6 0x13c6398009184a01340008c690062066c5a18051025a04bc17f84ed09e231ec2238455089a31dc63f8c75077a3b6414f8c6b17ca3a9437e8b7316ea00746388e11069e3622028c04f18e60024612804d000231a43c38031033604dc67c813509e231ec2238455089a31dc63f8c751db2014c532829f0dfa31bc59a8c6a809f00c40cd804f0112014405584cb025e33e409a404f800231a40278c77022201341408009184a1e1c42b411782a604ba088c5c5022102ae08b844b015631d208bc04f18ee01340008c6905021e1c11c8307022316fc0998c7e8157013c63b819b1db2013c63b804d000231a41408009184a1e1c3398c7f02660a7c2df8c6b0eae1d0c7528fc10dfa0fa40028b7280a301340008c69001205aa027c3e1009a00046348009184a066c6ec829d18fe013c635829f0135013e0008c69001230940268281088a1e1c42b85b91bb231fc1f0829d009e3994637404f800231a40f784450012309402682810f0e00c40cd804f0f023c1c78286fd1e8e132c029821d026e0c240978c62809f11140048c25009a000463482810f0e00c40cd81a318c6013c10e87431d4a1bf45b98053000a04dc09784cb169d013e000830118d100060048c25009a1e1c000827d054631fc14d8c6b054231bc0288c77015631cc0278c6706f631f42d68c71004a03560048111184902ae000829b18d60a8c63f80d500020a8c63f804d00a231dc32982a701550446105870507420f9a027c02304ae07b402786fd0e0a1d14760824100ae0aac1ba86330f0101460268001054631fc0288c7d0ca20a84637829b18d604440048c250f0e36046388b750e0a3b0412c411180020a6c63582a314a10146000829b18d60a8c63f805118e603562eb912480a301442b28001053631ac1518c8080a30144000829b18d6013415380d5205a09cc63340d580123094638802500020a8c63f845304fa01343c38009184a3f7c1ff85f680a300041518c7f08a60a6c0268787001230942dc842b18ea36046388025075a2dea000c19b000231dc76c8c7501aa014463940d5800231dc0cd860e80a3000463b819b00a208f463d40518896000463b804d0f0e0024612805118fa04cc63f828501aa3c0c7ef85b900460e3a06ac009184a00c40cd83ff034a318c06a812d0dfa020609b805280a30ebc0268787001230940cd809b08ba31fc2dd86511dee3354760878b1f82182c2fd87070f2d00060268787001230940cd805118fa195404d84410102110c639837b18fe0d0c2348463046a31ec63a82ff07fe00046318311179231ba000c4d7079a332c0008224810331f4026865508da0a9c0408c730bc602ae3348972810316e42208009184a013432a878703360dec63f846318ea41743c78eff1f823b043ce870720da014c2be813703ca0e6c86582b518d609546f24051809a014463980810b72174463f80ab0012309408b820a8157194c22287870dfa1c1c74b8799036902060288c73009a0a9c0048c25033638e4633802304161c1476082af045e0d0c04d405784fe158a028c04d0f0e002461280310336175c7a1811b18ce31ec011844700a231fc61f82850ca608d405582ff07fe31e476d80571d5501460cd886a809b00246128c6d00a231f4040811118ee013463482950bae0d1a026c11118ee31b40268009184a066c09f8c67051a31ac3ab8ea50dfa0a4c04d8299052e31fc637844916b10a4e6368d5101010a360888c7718da02040288c7d001230940cd8bab023a16b422f864d18e231d4110c0250e2d04fe0888c7718da0204026819b027e1bf47528eb71ebe31ac63f8467175504fe0048c250046082a088cc6d00a231f4330808108b22d0c3fa408180a231f45a18081022219843fa411198ee044409f416785260b3209fc08103363bf46348c73009a04fc63f8167208e31aa0b3c445001230942b4828710ad04761498648822302040cd8efd18d231dc639805118fa197409f8c7e81070a4c7bc408198e6014463e80990222020c0408b37059a31fc63b813f18d217fc88a4083809a0144041811d18d104fe147813e823b02640cd83a718de0a3478c87431f82047463f813f18ee0cfc88e413f801230942b48672823b04cc231838318ed020e0888083222904567b58f8904f1020e0288c7d0ba231fc08882bf009a045463b811d01050456220809903360cfc22b8c7b022a31d208ec009184a265488e411180a20134220809918fa00246128b29059231fc3308c770ad21bd47c58f5518d20464633802316f2082c37e8e9720ba31d4230811118f504662ff8e6a822f0094011872a822b0ebc0048c2502220fb43c685d3022e0bfc1ff81151ce5045e7b58abc8223135c08e8c62810b18bc38b4083874e31ba02bc13708ea318a026c04d18d216e40288c7d00ae020463f85c518e62f840428c770cc236fc6c48459010502160288c7d00ae020463f804d18d2171463985b917c231d4227828f001230940cd8b430ad202141498bab058a0b34232826b0c9a31ec63386dd004602ac63c81111d5604dc5964111834a318c2c88f3c815715fc599820a810b014463e8057010231fc0268c690b8a31cc2dc8be1157a31d2040c65d1569015e0268c6900a231f4040865d057631fc2e28c730336026c23280568103013463485b900a231f40408b29059231fc14985c518d6)))) (q (q (ReplayFast.packedGroup 6 0x404e813d009501260048c250006318c09e80070092009437e8ea51d6a000c63180010062073c5978a4502dd012600e8c6d000e000c631800101220024612819b001606740d28c6518f6366401286fd0e0e3a943cc804918e6376463f881505fe0e545f285d8809300040018c631b32069463d819d18ca001c0498009184a00c45a18573009231c446186550ca60a2c4804049808a0ed400d81e91b82087c27785b913550096000809d0012014c612400b800202740048e4d1849001e00083c3000202740048c250006318c63781a31e0e3d1c3c086fd000e31a4184875c800f001c0048c250016008c63381f100020244116400b8006318c63781a300123094000809d1b91001e637800318c6068c0048c2505fe007476d8c6c800b07c46514003800202e4001800518e613c463d84e718f200246128c6d000e31a4000809d067a1e740058c77088e15fc2398479052241b46d4865306ba31f2005c0bb00010016636800718d20a0400184cb000a1bf474b8ea5004a044410f800b07d1009600184cb000a1bf474b8ccb18ea31b40038c69050200246128001013a19cc63f87070f3231dc2228d4107ca16e41d9400580123094000809d0062066c0028081025900160048c2518da001c63480030996000404e82ff000a31ec271816a800b0a040048c25000211446cc820b0eba00145a78742800f31b400184cb000202740048c250062066c003812d0d760c441878c6f0506013463980250dfa30845b38c7b08a20ffc7824025809a31cc0048c2518da066c0188007025a0c446378283000202740278c7d004a012463c8fc718f611441ff8780804b066c018812d00061aec2658009184a16e40128d971f8e31ea027c19b006204b418780030d76132c5a1804f0b72172c012869309d631ea027c5f3033600c4096831118de0a0c18780030d76000404e8091168638e4633804f18f23f1c63d83ff1c6e31d437189e918fd013e0048c25004600041048c7f01aa3662026c19b0062001c096830f00061aec0008093168613b41df8518800f000c0008091168604940038c7309da13d479a40078006049409b8001013a02440048c25000e1bf47fd8e3d18cd001e74b8003024a132c0038c7b0002024401285b9046500962288e9707d5001e00184cb000202445a184eb09e607f46cc8235088a36f2001c00318e600c40cd8135025e04dc000809d0126002461281d700a61bf42bc83a2800700c40cd81170002366400083c3000e31fc0048c2518f200c40cd8135025e33e409b8001013a024c0eb80530e0e1e64001906d052231f463885cf1eae2d52003cc79003a001c636401d81720002003c009184a00c40cd812f026e000404981d71f0a000e2bf83b0800300246128031033601340278c73000e31dc028800108ca119c63d8c7f034a318c001801d022e31e42bf8f84803b01440278c730002119463d81a518c60fd400e400380a2013c639800108ca31ec0d28c6300123094018819b026e052409784e718f100060008c6900a2000c63181a318de066c6b88c6b004a1bf47528b2e800702ac0038c77009e31cc026800118d20a040048c250062066c09a82ff004a1bf47528be5043a088c63580030b723d5c4d5809b18ea31c414f808518fd0096055800718ee013c6398009184a00942fc40ab809e31cc0048c25009a00046348787033602ac6378d7118d604cc2dc87571d4a1bf409f84e702d7077463c413f801230940008c69000e31dc0cd804f18e602ac6378d7118d604cc2dc87571d4a1bf40128c7100a2318c0d28c7b09d2138404d823717dd04ce0558c6f00a2001c63b804f18e60024612804d003a318c0d28c7b0aea0a2200ec00718ee00740278c73000231a402687870012309427384f118f231ec2bf8be1067a31d43ce8473052236a2055c051009e31cc0d181a708ed014600e804d000231a41408009184a1e1c028904f18e101460278c73076a0144635800718ee013c639804d033602ac1fc8d7101360fdc637829f1f7502ae0268787000231a4140804f18e6117c63a846518f638dc3aa800718ee119c63f865305660e6c0288c6b033602ac6378b9706a60e7c63240ab809a000463482810f0e013c639845f18ea119463d8e370eaa001c63b846718fe194c7994051800e31dc00e804f18e601340008c6905020024612878720363c1c2dc8701004a31c41da8be116762942012c0250415001e00e804f18e601340008c6905020024612878703361164003809b053e31ac0288f0720361c042dc8b7504bd0146003804f18e611640cd809b054a0142003c00718ea31fc0278c7308b2066c05580511ae22af2055c04d000231a414087870012309400e804f18e611643c8405198de11640cd81a3034e318c63d84f10b1d001e0278c7317c216e463f805118de013c639872d003a01343c3800118d20a042658007223e318a028c04f18e611640048c25009a0004634819b1ae231ac5f085b91b021d5c6388ea5004a1bf45b9401d9e9202ac63d804d000231a414087870012309400e805104c6293c63740ab809a000463482810f0e0024612801d00a2098c637819b088e11542268c7718fe31d41528ed880a311040278c7303361d8463f805118f6111c2268c7718ea3b645f0863f085101463b08c7f0112013c639804d0f0e13843218ddc803b) (q (ReplayFast.packedGroup 6 0x23ca23bc2a5072911d600b8013021511ce09480d888bf385c7d442a180ae0a841c044579c22115a22dcde1222d115e35d8e6310a9115624b8bec81bb115447c80df01ba28b222ac8911062038c43444518d2e1a64494444d92ca212419889308897256c199892687f711fc33542e79d0e0bca0fdc6850d161a443cf41f591ba07d4463409f8836027a0fac8dd06ca2802001c5030a56148400182dd05c60b9c347868507f607ec5cd85f303ea1134225909307c23b343fd87ab089f12542b384d8889b1a3c34283fb173617cc28183e106821a7436287fb1abe297455d837d15110d0635084950ab61b1451184d883eb1484396800307f607d46bf852d0a0611346f18a7d15ba2ba41a08ace889b14b42958990889729c41948a2e85a3435c50d40038a420fdc0748465013223f46bf872d0a5a14ac28183e108a21a5400186a105a2378c22642d18d1e0b441f0844b089d000e56c83f701260fec47e8d7f0e5a000c56d908b1bc62b2a228c72d1afe140c1f08add08a22e3c35381151bc62bc2228c72d1afe2b7428183e10ab61a9c08a8de3159d113e24a855b09b21eb43dc87f11aa6184430a8d14822b125408a444d95c62b64566869d092a159c08ace611d15000e34786851bc623b453e80670bfe0f7403c85e90cd2384408a80028897094c126907705d103a607480f7003511263148d9e853b1a9414e40cf85ca033a221c6a720d110ae050902684cb189413244298da6433a159c0bd0565046e35b811a806b178c01a41178356045a204c5510f610ffe7478a8a87db0afc13a43eb8a4242e21f4c29716890f9e35b8e9483cb118c82341dd832207720c2c18503c90f9624b909a836306c4729433f8cfe1a1c32085ed08ce374c8268028817702ec19f43cf9c4e005c6fd8186879b02c488043c59bc23c321e1c69f0be90d260f98348877b11446b043b385ca42521d8c6d310e10ebe3698a4687471aec2b7429385262afa1cfc32915e90e5e1718d72871f02b45c0438380823832156c2951bf10a3e14782ac87031a0c81441a78d021a3c34381a686f73e1c76641138226338a1bac37d21810d7e0b28e7886bb15841be8f1c80d306bc034419b8c4e066a1a9c59d1ede179c151834a840708a4101434f8d2e2e621a6ca630d890d2e2348646868f16745d6434387421faa19fc45d000d0a261448bec867b149427f43178d7e019a189c37110210c263008f7a860f188458a42b58c6218dc58942b388ba197a157c6b709f90ab622985c50fe50a7e75180f51c250a762cd86370b8d09a61b880630ea209a214dc62b22150a4e148850f0a2a2b42148c8810a0e220a146d0fd0cd509764e389c515a508de11b825d19050a2e4ef90168513362c2cb428589fa031c59840518da60b841c2805117450a0e18e831f05421352006c1ef001909ce60782f683a30b640e84267870a0b845d44263824a38cc01b8e111549098654e8b3884bf20743b587b90a8a0d2a12cc259115e0d7c456425986d20d8c46b425788c23f92120c697148508f6627841b189908e66438cdc846f017c12e8cc704c2334211ac3bf07ed08ce00880150209089604890348447005400c8b9f21c5087e056807c843b105421c4211808200f40cc420b819a1dba104c45909fd07f616c8a95154507e65b082130b6907b610990d483d703240b941e5819242320eec0ad036b00ec03c41a7877e0fea024c21300922f5417d41a58b061f142a141a38a22289a0cecb610b65066e237865682df0f1420940cf870a2e8c067831c82d70afc335413f9c420bea09dc5b30d1e0bea099cf4b1671046e2d183f30bcd00de020803702bd044616c8a2481ab0b642ce81d114f902ae34a8e82813b0b6459c8e1307520c6c0208e6c8117005c00981028113022406f80e11195022647b80dd145502162308de68103020465081431879020609d813d186d01a66e6857880af1a0c348831c80a7025411740518d6a3dec7079063063a0ea47f3834d10b1013e0d481de809b125c590404b8a422eba024c3d507ba12fc86a403186e218ac133402586c62802011c21102020bea00ec68f0d020c6a005c6290c5e166c30c40098e6e05040a48c34800f0a947584003852a3e240f88e6b059223b40228e13043100060038001017231b41418c6f04fe31ac1428c7f050231a404580870006318c0048c25001631cc00e86fd1aaa132c1c084d7081100760008009184a000c631809d062d002e003828318de09fc635828518fe0a04634808b010e000c6318001013a024c0048c2500622d0c2f18d6306160c4c4f0813d099630846aa86fc800f000c6318001013a00246128007011236645fb806918e600246128447089231ec63f85e30235001e0018c630012309409e800b004a1c1476086fd1d2e000c631819d18ca001c0118c69003a31b40008d9900920c2c189804b18e60134633804f18d607e413d8c18809f000404e80570c9a194c6818c7e809b00046cc809100622d0c0f8800518e23f8c1f1404b8002000c63181a518f606746328009184a2d0c08d85730bc90126000800b004a1bf43a2800318c606746328007004631a400e8c6d013a02440048c250062066c0258c6b009238fc633404b9c3a073c60d404983da204a011c00318c6012463381eb00461bf475283050439008e0248c6700123094011800318c6) (ReplayFast.packedGroup 6 0x3bec1148e5f0f3a295c090801a8f3b29f435c88ed008a17cc2ce85e707be2ec41f98bbf0fee0a323c5c5f30d7216742f388ed14fa01141eb83d30f1614ec482879d1ea61c823cec8ed14fa01141e98e1101e716742f986b91a6242b400280f3063d1e2e70881251752115c1c6878a8f37188c2028e568f333e7423f842f09d51d5e1b780e3069d096612c875706ca0dc44db479790b20c623c9c3a906320aec1a247918f0633023c7c92f066a211a3c6c4970a011e2e0ea809a8bcf18f41fa85e68f1317cc6f690fb01351e1e2f98c8f0c7e1e160e3809a8f07224c19a8dde8f03023c04985768853018421444c38d261b6c261477d8e7a0ffa3bbcd5921e11dbe5e6881c8ed70f247bf47698d220c3c280423f802608fa3b0c31f05b204bc06382f88e6f040439b43d18aa21d8426184c107a203a23b0c5510932356407483d90991193e170864f06ad1d764b6850712d51d5e1b582588eab0dac1b388968bc7178c157812b1eb11d4684c84c28e9b02e4241866a8e9317cc23f828d1fa903ce34684ed01e51d161c184c68e4b0c6c392831e867f0cfc30b474385c20e1485f8ba28e7f3324119812909a11cee31582688e6f03bc00d472b85ca2a0a392c38d025d1c6608f801a8e2f0ecc17647078ac227e2196c959065a24e2382c94521891c0610588da8dfb127455746378192041212fc637159105961b2837d157615740b2825e8df706b472081de8513125c2a582888d47147422a42899d32147414446598aba159c56c42ef8cb223a216bc94b121e25b444f896905ae08ec17746439cba09422a4c6a30c8627ea191d0bd0645124e4ac849312491256833899c85df101424a816505de152237bc939065e20f237ac497155d1bb607c8e128dc70dcc00e46df81223672289c3271271106611c813d047b08f46188419083e30ba0ccc51303311b3e62d813d19cd1a8e1b0836d137119ce2878aca8c131824742466f84ea09e405782cc8cd303fc23842358d1a1a4411a465f81be400a32dc23305f51966478850711d5195e1b7837113391956057807c8ca30cac49c40df81c6037c42e464f90b20c722ccc4910a0e1662324d02300fa02bc3334493866220f2173c49301c20b9c56f4645a0ca2ac44fb464386c60d844ce463b8d46068a31cc07504f118de32c8ad28c6700544f344ef81c61bea274c4ef09d118761e88e1e8c330e9c3c441678172059a30bc22917a51856063812e8c233b54097423d847a30b2305c5910db90eb61d687ec8bef084c71145e18c0e16ba2ecc5570db914262848f7e8a7f2ec45de44cf81fe1762243c4cf19b1113e03a827a87c303fc238907486070c0c66743418a96165a0d2c5071efd04562678cd6811b22e41b789a6800737f416f86910bc203e417e8003098e0114524801a8007000c2fb8dfd0d1e12e42d740039bfa1a4407c82fd0b5a131c6ff80f905fa17dc0018e131bfa14841f4860b06e617cc2818691167a0d043428cdf05be1a3c2a881d503860e6404c82a5090e199c20889e3160602341f08115034a2e3c2b3855d144e0d8c4f641a59032382440f88230f5e1f2c2278bcf1619000e2f985f70a42140c07c8dfd0d222cf41a0868519be0b7c70985e105fa37fc1d48f91000610046b4907502ee054c581853f06fa297c2ae81a5091a1254539460f8ac2123229fc5710a0614fc52f855d19de15740b2881911a914fe683860f0ace15740b288fa800703e417e8dfd0d2217cc16f868f000602362d683c71af5000e2fb85210a0603e46fe8691167a0d043428cdf05be384c2f08dff07c2000c20481cb075205dc2b88f9102a60454046837d0c1e14fc683460f99da0c1466241159606183c5c78a73022a29a2307cecd100a1f2c3fd87ab179e113c538460b81f22f122fcc68f0d0a1a2c34885ed139a19ba2fbc0f905fa37f434884c5008a17da2fac36306ca22c21a0c1d91bfa1a4407c85f9098a148428185f51bfe1a1466f82df0d1e178417e82170b5e006c2f98a8f129e1a8436287fd0f721a3c34883411aa60f8420083c68bf72a142378a8c8bf303e417e80451bfa17de16f85e11f9517d66ff89508bc30b746fe45db87ae15447e445bd86de16f22ecc5530991174e369908f2139171e77184b7070517162d081f10b610bc61788dde8b83193c32a8d1c8b7f15ac01440b3807202cc02c45bd992a038c17345bb824a02a21f1c41f00560eb43c183e28b4735940f5459b8c62185a268c6bb09fa3ea4344869102ff05fc54344cf89a2135c2678d2289a334942688d268b1f24fc4af832d131915fe35c85728af703a426245798d16369a2b9c2d9063915be44c88a9065a227211ccc870472322420f8ce08553265c48e82a912cd05360a680c71dc204ba165c0b9074e0b2a2b4c0cd202d159625b8db68ac7405c88b85b48abf1ad466f4545886a2e022a1c36506c22332292c4830ccd146e6b68e5b06350d460d98351189114661d481d5000d117e22f8db48a1b0d8445644f5811220bc071886689e72c8c1b889bc89e3351c3288d16891702f424544ef8996145c571850d111513ae2a6847f0cd610ec057843689d3145c56e44e5899a133c669443788761e6c21b44e188c63ce211ac2350be11376590868d1759136617281548097125c025852107d603a41da84c089a70fe47bb44a9879a09ea23cc395052e))) (q (ReplayFast.packedGroup 6 0x16bc70885e28f57025c33c8b108e6b17cc35f8067006e00e405481270d7e2414284c7210bb102a62f98039024e015401b86bf00ce14ec29c86bb0be6295c3c480a90252138c27386191af6218428480450b563acc3d5887b1da61df418d45098be6295c30c8d7b0f12218434a85af06ff16843d783850a921e4a054c0a90a120b64430403986fe1afc0338055006e00e408f87350c321ecc3c48003008a3ee460885490f611f1636187208f6717cc52b85af0d1a16842bd47358e6a052c70947358be61e243d98e3310c21cd454085ae8e6b17cc34085a10e691ece2d882b90d1e1a0439ac7af03aa0e9c7d840398f1217cc01c8003051616bc2d8878b10c2178e25f8c0501510a2e3478734807317cc3c4803905b202a433f85d880730a2c2db89a908b600e40af428b85161e2a1bfc5f300aa1e241bf86bf0a62054c2f147b18d2a1e4e4b4879b12e118662f985b70b620f745b045e38006142443080a90cfe1a042d784b90db914262db85b1095e1a1c347868105050dfe13081550d1e0dfa22fc8770666217205bc5f3114d00de01b80b7044720f419b8958824f3d4c7a685b6816f17cc05b861900aa117c01b87890bc60f4c09382231c26031c6bd42238be6015401b845f016e18643c485e3024e16ac28b8f4d0e420f4c1ed8e110f56277c38b812f062a025c3c941278be61e242f183d307b638441e487ad0a2e16c45cf82230d02049c3d78373071604845f3896b12da20f43d185088f5f0c6c535822e8bc716dc2d785a10bc600741c6812f018e384c4ef47ad87ae2fa4590461980aa00dc22f8517016e18623d5c5c51422323c10c46198be61eac0998b3905b2083c02d80a90bc61c8434083190dba16bc21886188f571e242f987ab07a60f6c7a68e110e4202a434085b10432171418c838b071a1eb23d5c5b70b5e218439ac6810151117e05b803700aa117c35f804d120a1eac09487351ea61c848028d7b0b3e07423d5c6bb0be610cc2d783d307b63844054445f806e1afc05b805500ce01342f981630d7e241435d878908be04ac09487351ea638cc43087210f560014190838b0f5b048430cc6190cd51eae39a85f30b5e16845b085e3007a00741c58121043a292c21c47358be612862db83d3173d117e35d843301520dfe43085b082c71aec16c8cc9025202a205bc0370d7e17cc29d83d70b5e1a1c58c4037806e0f4c1ed8e1100aa02dc35f845f0a62019c1bf81630942047c6bd909e894338441bf878b0942039c6bd44a18f16117c2f9828b124617cc36f822f063206b40f181210582275a1bfc5f30b622e7c34686870d021cd20b1c0370be6058c016ce2f005a19aa0b1c6bf00ce00dc1ed83d3053e1e247dc8c11016e117c298828b0f162db409185f3043217144ef839b20b20bfc39084a1062a0dfc146865919e2349c68481631a210dfe1cd86bf20b214c4326847b06fe37b43cec6590fb112862508dc08f17397c0af429f841e0a7a3c4c5f30177323c0b580bb20c102a618f80a9063900de02a85f30b5e1a0434786870d1a00dc5b08735823e0a0a01bc055016e17cc2db86bf08be14c403382150e6a17cc01b81230dbe078c6f8812113ad1cd62f985b70b5e168401b81230bc600741c583a7024219aa2f1cee90b7739ac1d4445f8be6295c1eb85db0b5e168407444338b3e117a05bc0b707a60f6c70880550be60552212ce11003605fc24f8349a07a03620aad0850b8a2892090c48108f6026a05bc5f30b5e1a3c2db81f700aa4212054c5c51dd1015635f80670be61ae44768a7d0b3a011402a80a901e614e428b80b714ae2e6c1148e5f0e421dda05bc0550d7e019c4768a7d015203cc28b8539016e01142f98bb11bc2016c39081fd21a103ce022859d0d7217cc0798a5717363844114877700363564074903d02a903ce022859d0d7217cc87183df0a6241641da8f6f1cbe1c843ef85bb02bd02a635f80b700ce07844768a7d008a0f4c35c85f30b3a01545cd822900361afc1eb90590a62397c3908ee30152057a02ac6bf016e23b453e80450b3a1ae42f985e701e6048427b8a57092e2b0c20790f1216a3a6c7d880550e7904862f986b911da29f402281250242295c24b8521174238444e881bb1751048609286bf01e617cc35c859d0bce02dc4768a7d008a438c1ef8bb107ce046c1f98a35069208ac157903103122eec10c81af20a629fc13b40f38be61ae42ce85e7016e23b453e804507ae0f4c70881210a76241407986d3216a1c8474d8f5c824323b453e804507a638442ce85f30d72179c05b8ba902420c2c85680051df50c2e36986db082a11e4335843b04e21cd2090c8ed14fa16742f9804507a638445d484251c5e10cc3be817f0176185a05fc59d0d7217cc8568cb5000a3dba05bc8ed14fa01142ce86b90b720bfc2f980b702420c2c52b8b9b0452397c3bb801b0ae23b4c7d190b50e3a02fc39183f706221c6c3eb870a861704844768a7d008a1ae42f983df176237842989059076a3dbc72f87211a6207f4185906110c104864768a7d008a167435c85f307ae0f4c2989059173608a472f801b0e423b8c709821902d610c436e40b791da29f4022859d0d7217cc2f3878b024213dc52b849721e242d41c68ded0f1219ac05b80b107fd13de35c83df176214ec1f3811b07e6178c27b412191da29f402286b90be6) (q (ReplayFast.packedGroup 6 0x1a441da811b06962efa002c0a905b2051400285170d7e14e435c8b391ea61c8469882c10776159470942c5907a10644b4429f973608a40fe85ae815300142ce86b90be609147198b9b04521502002c1450d7e17cc002829f14ae02a214fc59d0a76241459c8f530e420742002c59d003217cc12289df1c66001424b829f008a3f4487885c5067d00160a28019124a1ae435f85f30a7600148068f6f04560d4c68184ff05920ccc18883a912b100160a282451ea61afc29d89050e4238cc4ef859d0d7217cc160804510c243c400284ed07010b062ce829f8be616ba122c59d0be616c2111cbf30afd0866187815e83fb16741ee877683db167435c8b9b07ee08ac61441458b3a1ae400c85f31f5e16bc02281450132024c1648ed102c6086416c8e15053e0eec03b83b707fe00a20b1c59d0d72171430b84671edd05162f98faf0b3a16bc02286b900321afc0a281ed01e6385410c8e3302c507b62f981871c66046c8268bba830f011470883df175240645d041458be63ebc2ce85af008a1ae435f83d707a6051482c8b9b0a6208a40b5c425003505162f98faf0b3a16bc02283d31c2204940a289df093e38540738348828b17cc2ce85af1f5e01141e98e11024a1ae400d85c5063d00de00c85f32176116422e900c803300dc35f85f30032152c52b8083028a248c6ac81e303da061c0b590d083db1cdc0f64187806e00640a2847f0a96020c35f8067090601e42f98a5708fa061c4918d590446078e0748b3c830f0afc36e8e8f030d051601b85f3028a3ecc33580191be217cc331866b0a96076409381e308c642ba0f1c5f30cd60b0c7d987848107003c1ee80830c31058e2e28b9a828b00dc23f86bf00ce11b42f9801914ae152c0a283c90b5e16dc041868d0b42277c39b84c6828b1a5444f89690846243a041c5f314ae16bc34686870d021d1200cc6bf00ce00dc2f98019124605145d8816312d61ec43c481e30cd6198c7d982c10c5a0b14109808306160f246f0888d1622025c23489ff072a07f43ae8a670896091431184911ce21b948288755141d07f635f86bb03f90c2e00c85f3006e0b1410a82130d7e019c0a281630f1217cc2d786bf0e6a4342162c0370be6078c33180190d7e019c0a2816312d61e2449187b1176216dc2d889a9079222343478b11008611a45e382c50eba1b8c5f387a321990b1634086bf03fb29d486841e3806e006435f80670be605140b1878912461ec423e81e30cca07f410a82c51bc22a8441d8d90858b17cc2d7868116c2399475341fd895216da0f1c03708fa120c00c85f3028a078c768861f0e7a2c7a0f1c03708fa006420186bf00ce17cc0a2816312461ec42d8801d036e0a2a0b1c5f31762248c476859d21a6116c01c8bdb076a28d480687bf02c619ac1e6827682c717cc47683b5201a18f40b18a7d1cbe37ec35c8f6f21a600a469886dd061e16440af800908bd058e2f9816b09061e1a0a2cf9d07f611fc0a2842f057e20ec6b3414587f60afc23f8f9d11da29f431e83d31ace0c2c0c340198be6178c00c801303fa26a410c86bf00ce00dc0f180170d2a0514335866508fa170c7328b8d058a12aa0a2c5f30bc6006400981fd1352086401b86bf00ce078c00b869502c60b140a28b110906020c5c684ab84b21e4a162c1d9020a384a0b1c6bf00ce058c01b81e303fa17cc2f1801313521d742cf85af0792006410c8297058a0dcc34a838d1c260e146f680db08fa2f9c3d187cd09561b5c27988a08bc71afc033803703c607f42f980390d1e1a042d087b10516178c33586650906299418d45e38be607f401c85f3006e1afc03381e30b421ec4068801c858b0b140a28483162107f601b86bf00ce078c2f9879883c723b453e804503c6005c1e983b9076e38cc75981fd1cbe14fe3be802883c729f42ce85f300723e741fd84eb0c7a3c4c3ed41638be600dc35f806703c6049429f883d02c6162e19a89248a7f04a409285f311da29f43ec804507ce38cc082830f05f1078e35f8067006e17cc2f181e30cc61eac44681e316221e642b6853e83c71aec23f847d1762078c2c58bbd07f236245d245e38d7617cc53e859d0bce178c3eb866b0fb20fcc24e8a351c660e8c28082d9176e37b40c447d994fa17cc3eb866b1e261aec2ce85e700722dfc27547d78be616742f186bb0bce11fc2418bb10072026c1f983a28fa7326c62c8ce5195233c23e6c7a30ef212ac6bb47c182520a0a3d8c22f14221f020ddc1bb13a11ebe2d0822f00391eae14585ae8e6b17cc14586e9823e2d822f1c6b90c7e08ac2f44349869243c2212c11f1cbe0dfe3908ee302bd078e5d8843309fa16bc1da803882ab1aec55440398b5e2a042d840378072088c01b86ed0072427a02ac7dd04ed00de01c82230072427c709814b006d00c6487889f006225a201bc6bf00aa00e401b85f31762055437480670d3a0a2c2d785b121c637843c59017153a0dfc18c837312da1c1c4b7415580ce17cc298812502aa0a2c17182e505c20b642d785b10ac6011421283b520620dfc82a8e9b0376078a1bfc6df045d00e62f9873514ae00e4054cb391c2603bc6bd40398d7e019c02a8037007220f405487350bc61e242f986950f561a3c340837e8f5716bc2d883dd10c2277c08187af0f5604ba3d7c6bb092e130a2f1c5f314ae049c004828b1e16) (ReplayFast.packedGroup 6 0xe4064c005065900e6002803903961bda01cc1610b3a1a540d28205041e085c01c81bb006206dc16d8ae51c0a032475441bb842e083c2f98e8d1ace3a8c7a98218807306ec0b081a5113e1a5448780051272085c10782050072167435f85f312de1444197883d1d463a34018896900fe12140db806308de1b4c16d8e05192e1c0429841a5800a06940b041bb807225ca0d2c5f314120bdc17e8043215617e20b0c42f0d86058201bc621006d058600281a5048a00e42ce800502c2072c3224161800a08142f985af079224940b086210d2a1b643af832911a2038c844875682c30584194867b136a234c3128756834b12541b689248303195c458836d118105ce00280f3865224e2046c08d01e60dc44654161865216f44694039800a17cc0b9803921a6247a01cc1730072001449e40398d8629f416b820f02e623b41e486bf00ce00142f986c10ade06040b0844b0072163c168833d034a18b431f85df0d0a1e846af8241170e2e343ea81b3145100e62f98a7d041e112c476859d07ce100c22e803883030dc41b5890c82c300140b986bf00ce29f416b856f11da0f240dd82db1c0a1f5406d8161030106ee00281730d7e29f436088ed07920e4427c81bb0a62163c24881a51ce21e846af9007048218346874241a00e1b9a0ddc00514fa0b5c476804507920fdc0dd82410c4a242216bc173085d0b463328f89087505ce3c4896b14fa23b402286bf00ce00142f982d106b605cc107844b087618f431f8b87171a109437b42d194fa23b435f8067000a1a542f982d1041e112c16b850706260bbc21d8a5d13aa2a2431686250d510c4e2f9800514fa083c22588ed008a1afc033859d07ce100c01c845d1d46241216bc5f3000a29f4168820f089623b435f806708be1a7419e867f0d0a0c4c1ae8d67121e252c1b182d686bb1a54487896d129625bc312836306b90c4e4d78625062510ee3318ff70bd50b4653e859d000a17cc71980390876140c288874905a105ce4ef8fb910c21f541aa838902e5120e1948c0a88973e2487d822c8877001447683c9089610ea22fc78914fa23b435f8067000a117c1adc6d30d6e01142ce835b041e0fdc1dd909c86b71b4c2f989df1f722184557835b06aa06cc6ae446d86e20db445e445f8be6167435b85e714fa23b402283c90d7e019c002843b0376117c1fb845d16960f7c85a8e3f07cd11761e9845c88bf38cc01c845d882a13aa0ddca7d11da01141e486bf00ce001422583f7037617d41208625112a059448b42418f7609020ddc90b113618940dd444b8652241c64589208877242449a862506c619f2189c69514b626bc52e88d10b320c4a217c005123d10960ea887c880718f41fa85ea87ef17cc2fc83cf87e638821e6c3a9038637b214fc59d0be6295c14f40a99cde02a21a4cee302090cfe069831c867b16747b783b517350c2e3108d5683fb1894311891083db1a3c14141e3824a0cf20c3c49f02a9058e1ea81fc828b0f5c2d740f385d60db40464083934a0d8c1b88a0300e22322025c36d06c20dbc4e08071116d00661b68361011a01c44e14005803200d400c800501e6012c041859d0d7217cc7d78a570b5e049c5cd822903fa086486981448107152c2f98a57010607b40b18d5903c5012e2a584970a3a3a641f2803516422fb42ce83d521e23b4c014804b1dba1f12025c5f300962e8483f861681e7006401a86b901e617cc7d7820f05b216742d7818721a61afc09382191a6207441dd8ca31b6e14dc06982c1801220f210cc6d309f21c440dbc90f0476252a0c3c5f30b3a16bc1e480f31c2a434c00281b7030e25ac487889f0eba18a40ddc3710cf906de2ce8b39177604440e8822b0da6076459f4187803225ca0b5cbeb13261b9a079c0f3028b249419a883c81e7001449281d91c35001600c80050069035e2d780d70bb5036604a808f0591035e340868f0d0e1a3414180c7025e02540db87ae817f02445c040a9845e0a5413a40378c4a246a01ac6bf1bd100162ce86b900321afc2f980051246434c2d885af006a00dc52b83d7173607f41158e5f0da6104c0f685710052025c39183950f06072c0794037806a17cc2ce80050b5e434c35c80190d7e416429880a9024e1c8401b83d30b9a0ed41dd900d1ede0c3c3168009110621fc442888908de1fe201bc6bf006a14c482c85f3000a02a409387210b3a16c410a90d3124600dc35c82ff003643c477180d301ae15c40048791112633c46728c591a860084053880681531afc01a853120b200142f9859d0b6208542d786b901520f4c1da80f31ede397c3908b4b16a20862054c6bf006a14c482c85f30b3a00142d8821512461ae40b54035800a17cc2ce85b1042a16bc49186b9003200d424b8a5707ae43c400d8129082600a405481bb109902a62f9859d0b62085452b849721e216bc1eb84130052248c00d81291c221ae425e80bf01b22ef40d683f5079e41342b585e8806b00142f9859d0b6208542d789230d7e00d4093853b120a13dc39083d3150d00d63618125000a17cc2ce85b1042a248c35c803509a20fcc0b54035824a00142f9859d0b6208542d780370d72006435f8efb01521a2434586db176e02fc58383f51ba600d42b5827107e610ec0c340bf94760d4a054c5f30b3a00142d886b9042a3bec11585af0032248c85680bf0036))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc6a782691822344c30682410625021e1d38ddb1a36344c12d8086861713c4242424583b20c2c24883a900861afc82c821306e600b47e98037144e41f4122449180861afc0ec9059042600b4153869d006e289c18382448617010c35f81d920b2181c2fa838504260bac016830b05570b3c58e422d80861afc883410d9c7e3dac248822d021a02641518835217609a44aa4087814a0e6c17582ff1c260ce45f987630ece339c3ac8ec3010e0aaa30bc38705b216f2021c04312e917d61118e128953316c5928c9c877b0b6435c831b071a0b6435c876086072f8c17e427d8172077c04a82c882c312dc1e98ea2826b0be40af82df038604d20adc3bf003501fe56e8ad717fa2b8a021c07f00863dec36886cb0a0619fc0ad84271ace05020adc07f00861b2c34282f902b21b4203fc5df1cbe056a021c07f008505264dd88b313ba1cbc429404385fa052454980431ee1052617e815904e5050649c896d12d21abc41e407f8c0208141098217060612a403f82a71e260e9c05c8b290592025404c827d021a077c1fe81611c1e1b341c3867f1b22363485481410292002e444888710a2002c43a41618b2a164436e8b7f005101fe25483a906e6174c0d681611e2e17d4366867f0c821bec1cc85c11ace1b746c8827d07fa278c03f8589215205041de8149829204f467443bd90562204441885106e21a5c3b9414198ba31040a083bc8beb14cc0ed859100ee0ffc36e4303842e083c10985a90b5a186473583a7038602e42fa811d16520b245c6809921523a8c1fe8017026a185c0ac86cd0d060c0a1decc331882310c62b8c5118be028c1de4617971a0be43488303878e100449c83030c2d0086010801f000118660ec8217041e084c2d485ad07520dcc774861901b643944b646198bea0ea41b98e0505f21a4471085c107fa0f1c200861792e60b3c2cd45f59c1e0b6435a818e8bd70ffc1d445e78086011417e415b84e6056c17e45e38df60ea205ec0bd16b9177e76e8f5305f909a61348d4f1a36194c6a245dd9b9a0ff22edcf891f220bdc78f82fc8acf15742b345d396720b6435a838b071a38e43b045cd8d1e0f1a2e3ce1308761ae477145c5880a26022e1cf73042604fc15e86dd0a8a438c6e28b0e8acf159c58545c181323cb22dec2f705f201046d045998bba0c7a2c7cb1913c515be7b984bd0045159636982db1b8a38142d484b10d2515067b9821307130e2417e44f78b963ba220acae115a909be5b08e111dd902c67e283d70aa229243b8803d04de443403b8093016210546f141f983f2314a275c5b50d1a13120fcc21504dd04fe109813f01ea039c0fc83d309d504fe10982fb027e1a3c509413f84260bec09f868f20f104365b4810c89eb0e3c13d44f39432141c50b43d19c562d9413d4049a21a0f42011c0490426008c5e38a4907ba3882278c85b1af61282275ce2105ed12de2f785b6895714ec59843e187c20f5407d44a9816e0b6c6e28e0515ca085c31b4495835604b2248ce3f1ed62e32241c95d0e9e257a044c4f50112223a23bc62f0335037e06f865f118111b61b583691169008e76381f90b6a1a3c01144338b3a10ca22fc6850ed111761b1846c88ab11fc0f3444b87721592165c2970595102624c840888770b64664442f91da17ba201cbdd13b503ee3f080fa8713010c54943879e462d5c098436581fe3f321aec59d18550d6e07f866915710d563d1876a86a327241b888e485d31adc34782e91c410c5e34983bb096e2dc2189c69d1ab6289a177c4770be10ba61f985f084af374c12b850085af071404d42d189321cda167c5f511360dc448542698b8213c200cc071003228141b189a6848309044708363117109061b28371138502de10780b6847709c41674031806222ac1b188bc843307ac3ea41b38aba2c220d2ce2f07fd05861a881b3021b043417c40fb85ee0bf407d8e20806b02541268034816f0b7432d403587122e32018c37106ca2662016c031005a00d2018c317016e25a444f821902c206940fe86950be6243c7118205006209a411d82a7129619ac2c98ba6843302dc0b081a503fa001434a889f12d20cb448785f31c460814018826904760a9c4a5866b0cca0ea41c386791ced02de2f9800502c202dc37b41a58be617da05bce23042e083c05b80171d45015602a82748193113c13d806f135100b60b0802d0be6434a01cc0ad04ed00b60648039000a0b4401681a5000a0734322402d805a00dc0d280710a92086401c85f3028a09020d2c039000a0694168c0030ded09164ec837111dd06960d285f3007200b40a28181006e0864120c6950d860ca450d8a1f1b06285210cc005127100b601c88ed07ba29f4016820f0be6295c0b9402d8d7e001455981a50d8617cc34a80050d7e019c01c814511da0f2453e8205043200b43224219935e234452c862504d2108c1538bca8377167435b84970a3a0f9422a83d50ba505162ce8144836f0f5416e8736834b0764002864482e7388439b82f8805b00e447683dd0be6295c53e859d000a05cc53e8039000617cc2ce8145090623b4002802d05a218b42a486950652377c83d41738da60ba461582d10c7a18fc5c38355071237b428c402d94fa23b42ce85f30d6e125c290802d10c2130a016c5f314ae171c0168720807300e42f990d302c305cc492403992d6) (q (ReplayFast.packedGroup 6 0x35aa100c201002e104a14ac2951e690ce61da888d07f2198c049c09901260b22189c59f167505f62d98a0902f90c2e42388491072212c1ba8836860b25d44b8896912e60b3c1e14303841e167417dca330dfa006a175c41d195a32aa147c2cf0b8a251c4cb895706fa166a104c741041212220cec3f508d505f6346868f0d02167c21982fb0c120a12098c6dd086219ac0be866682271a1417483f3203a1e32078c4330b690026078811300120bf40e58f5281e3044c00480f11db9044e00481d30012072c08983e10a65044e00481130d9a19fc3428b5105f1044e00482eb02260f4c07d41138012072c1ad82930e42044c1478e1282270024175835b033a072c14987211656378409886f7090a044c44542eb8012133c0e58293045a384c390828f96a20022089cadd14c209a4089428788b242ea134cae9159e11bc571419d8012072c0ce860507c21b2c6048426833b019c004403585b62b9401a81ea82e716842da413b911221fc2378884814704ec080819c8013002400185df014504662f383b702e5028e08c80a300120bdc3458bf08147002417581190012152c05187d117d9028e08c80090146000c294822d8dee25d209ac135106d028e0048e1301de08b40048e1301de0b6405181190a96000c36e88ed0cfe050439240a380120bac051422d87aa35ea051c0090232152c4e980ef01462fb424c8d7a818b07c400d40a38146002408c854b13a614a41168ebf01de15f400180c503ce3f0c0f783fd0e5a025c09782c483df190485481ef1bd234e46978c9f18c21114015825b883e3d3a0f7cc571a923264016900b0bf9050671d85ba818b165408c40a380120464294822d0a96274c75f80ef0202000c2ca8141070e083c0438ba70dba13e40bb86f30e2a1c7c37f870b0e1e1c440b9858d1d8a00ac0518739018a0a1c0f783ab1d25050630386dd0b720ef438a871f0dfe0f8c2eb871a826b106449d41198012046417b82fd036e04647b8411d89761b7208cc00905d60464004800304d214e418241198012000c13485390b5a04640778d7b0012000c134853909d21c840a086dd0b5a046425a85a90bfe2c6409a828f023a096c333428f8756002400182690a7213a439085a90b5a046417a81410dba12d434985ff1cd6197435e8009000614e427482ff0bba15c432c8d351a9a0a3c6844269828209a45eb41358cf204d2134c00904d21b2c342868105f212f42d742698c0a050613480090606050430382eb060b0464080820f174a05ca181c269028208b400486cd0d0a0be4080867f0b1e1a0c368869b0d02000c6e6830307fa083c2d6830484d3002410782170556085c10781410012000c11685391b9a0ff485d82690d961a0c340869b006e0c0c182c401078e05ca181d0a912e225bc4b68561128509a610b820f0006373436385a90aca09a41d481ad02c2174c1cc42699e2605cc6ac83c71bd610420a0c00905d616742d78269041e002408c8101060a0bd46d9800306060502182cd591c3d0c0e2ce85d509d21c846ac869285d7011410782ab87aa05ca0a0c3bd09d20502134c009000642cc29c422d8012084c17b868b17e20024109822c8483211441f908b109108b617b82dd0d0a1a2c3488dc500062c3c116827502c21e7a116c2f705fa04043478bad221d047670f8dcd0821046623884c48087227c4b5890f12d21a5c39d4009823a08b408e8f5305d6047430b800902320aac36882930e42010c33583a7042e39b418c826914c221b4016824085d7047430b800902320aac36882930e421b7409a8d91035a19e41d48431042e16bc736894104d224e2155c11d0a6e14cc139c6cb0b22301208cc0090176010a004c043023a046430282930e4200241d481ad026a199c15282ab1c2638141cc41359b22203208cc11d026a010a004c5f3023a010c15f83a70232185c18c81350c0a0a4c390826904e6002402085ff0b521af41a4427390e620a442783710c4a2c7209ac6050a6d047608e827305d60be434286cb02690bae13980e703b2056436890590e421b74278855684e7047413982eb026b384c0ec853102690c06349859f07050bae13982ab81b617cc4b6896b1cea25d2139c605008509a613483050602335a134cc011a09096e6ee83c6848b397c18142418c2e1b3a0d3c1a717fe16ba118c21304e508b61c48f70816f10fc20840879f1238fc1d44043810e177c04380b700861afc149802d0a6e08b41208b39071233fc2d98a091a5a08c432081a71a16353c1d68d368483010c10b8241010e1bda120c22d00861afc043853705261c840168e1305b204140668d310c8242a46a7416181220582116c043010e1afc303859d0a6e0a4c39085c70ded058604a81de823b397c0b04087810e04740b0c15705f9047672f808782c20ea40ec80430d7e021c086905905ee1a2c6e2802d0b8604720b0c087074e010c35f81d920b20bf46e2802d021a07745c2811d93c60aaa086c2fd01ea0bdc16e8160810f04dc021802d0d7e0e6c1758213041e085c11682450dde070c0ea81d900ee416462d8087048234a408e84a9021a1c0c685876506020ce208ec2eb1cda04746858d130602206a120cc9d07360e9c6ed8d1b1a2610ac7ff84a8810f010c01682170426075403b86bf03b2416464e81371c26039c5f9830b010e17d418c86411cd6) (ReplayFast.packedGroup 6 0x1d1c2a08d7d0d661b2c7b885a90d260b6c02140878aba2612021c27d0bc5008e00480230266384c59c80430d760b6454e83c107c5010e01182d902662ce418180088047008c0628043010e04c40868be102260ea40d688170cce11ec43e80a2822712040568438821b008c0628043010e04c44764043818a021c011804317c2043417e82f91e260e0c0be8438821b010c06282bf0046021c611810d022605f6330885b1691044e5f084390b5a0ce2086c08705ee1a3c06ac3830b69010e06282bb010e010c00486b707ea37b40d580d505f2086434883cd0a7637e427d40d5818a0afc04380090d6e010c0118c23021a00241f983f50d6e0bdc348868f07060a5410e866105660702062c0870046031414380d505f21a3c1c185e081ab03540208be102260ed41fc820f1d463732089c43904263afa06ac60705ee1a3c1c185ae818b021c00483f3077a021c0218009018a1adc08640c585ee0e0c25b40878086008c004808701aa03141d440d58046010c043800905760b0c06a8f1302260be4348868505be12ac0b2847b0732021414685ad0871059615d837d1bd9044e0218087057e035410780350145043617a8d7d06021a4c07380c70a7610ca06ac00905fa0bdc3488685080103160d680d51c0a0be4348868505be12ac062839881ab0e1c80e90f71b85021e04386070046043406a82f8821b021c303802309e2039c11640ef8126122a06ac2df09e103162e08576810f002435b804301aa03bc17c82f70082021c0628015046607dc15285ed0cba18f428c40ef80121adc348868f05be12ac20081c307320bf40438f590be1035600480430046035407782f90082083c06240ef8046010c06a80090d6e1a4434782df0bf212ac2d68d7b0372102c00481c30aee0e6206ac0090d6e0bdc34882df021a12aa062c6b705ea082c55780e70a760a12021cb19004700240118b391c2604cc16c86bb0086382c3a38f7b069216f418f85cb0281010e00480230d760b640998e131672010c1df83ad018a2a7470b853b069216f46da40c58012008c59c8e130266010c1d682d90d760efc06a811101ce031206ac2d9069216f42cc4043804604cc7098b390012010c54e83e100462ce400483c31c25010e01180090266384c02180030bb1010e1f082d906b9008e01180090e8e1762011c11301de03540118165040a0a9c109804282cb181c6e285f7060903be011811301aa002435b80ef05fa0be47c4868f02ca17a42fc84670532191a0b2c2fd05f21a4400486b705be0b7420e8f89042e084c17481d5165103be004859d01de010417a820f05f503be00482f7045a03d41e7800900461adc17b86910801028e4a58939113e05944b7402381aa008c30380a305fa0be416f83fc814703540118607020203bc5b0817d05ea06dc051417d8c0e0bdc4f28d7a8047044c00185db02fa0bf417c82df07fa0be417e80090046085c17480b9165105f6089800901aa05f417a835c82fb0bdc16e800902fa0fcc39b417d85ee1a3c07780090d6e000c2ed8497166217c42b782990126191a089c11301aa05f417e8e0507ee084c182c96b12ea25bc288830487ef00240be82f905fa03540898e05042e084c1fb82cf12e624e44b5897512d225bc313863a883b002429d8b3107e6085c00d417d81aa044c0be897312d625d44b8896912de189c288846f141505f6089800902fa039c07a841d05ea35f4557441d81ea0bdc16e8ea305ee1a4400486b707e610066d289b082fb002435b811301aa14ec5c4859d069201042f7817c8227000c6e680d5083a0be416f82fd08020be416f82fd0012000c10b8d7b0752021c24a8112883b107417a82dd0d0a03bc00180d500121cdc20f8607084a0ed405144258c0e03bc24b8b31097a028a20fc68f0d0a125c1f98b31097a10440dc441d85ee03bc080800901aa1bd4200c60707fb295c6bd40d581aa047681c800881ab002408e8b391c2604cc16c86bb078603541f1c53b0b7a10cc1a440d581aa09821f0c2d90a761cfa1e1c6bb05b20f0624b80ef06010ef617e82f905be35ea1ccc38705f21a443428f8c870f1bac6d284fe854b1adc55685f0843338141f4411d8bb2000c6e682190006002424b82a505860afc32a82bb013606ac08e8e0505f21a14347837d081a0e0c5da85030b5e23b42f983868707179c855437d835637e4280411d84320afc15d82c3013606ac0018009054a19546fc841106fa047424b84fb1b960ed4162437d823a13fa152c219058619e436e81df0006155a10cc00906fa000c10c813305b21aec5a588ed04c108661be83a9035a08641cc85c1054a1fdc333421983aa0ea40d6800905b610947028dc501ce0564375838304320fbc6bd421989fe11a45c58218870728fc67984fe86fb00241be853b0706384c09983ad85b23bb40778b60870705841d481ad07060e621c3c135059e0e1c20c86232186212a1c3c97d122226043568625144d0e0e1be853b023a38121bec3a9035a37340b0800906fa2ce4709813305b21aec1c38da302520c4424b90d907060f0450643878d760c7c0f884d104163d0c1df85e521e50df61d481ad02c20df41cc412d8dd62d5c096437d875206b46e687f702c2414c00482db1c0a37147428d7d0cd616b416285c91b8613fa1b2c365120a1c821bacde91a9d0d6e6e98b31002e))) (q (ReplayFast.packedGroup 6 0xe14772404f852e1afc1088a770292013c298806504220ae40a4804f00fa054405081d51f6105462da868d0d0e1a3c340859f0506047c0a88bf3008e006a050c6bf042229dc15c82510292013c2988eb3126e169c09c845b079200b434e81b30d8a057c3fe87a307521c84186848f094a244a027c1490422013c0508275036e0a6a05fc607096e248c05f429b8572058412942998a922c72050c0a1052f278c09c802d011a2c72105c28b0b61028635f82110292013c0db853b00cb04e408382b904a20e6c10882ff005a01f449b8ecd104e200c0008ca5194e1ed4050890b1232019414e41b78572155c54d9084836738bc0db404f85c20e145d18f3f04f62ea4056804e8293074c0a4408d841602320a4c1b3042216d434786810b4229dc0a4827504133e54772831a829308440d98a7703b2087c25185b50b4209443438139020e1b742c88593126e209c17581488367074c27a8139079200b434e8ecd0ffa1e8c10481b2852b019c303428f89661b72144c1cb12090a1e281890520b2116c843428598222e8c737827da17a0c62126c82b0a1e23aa122c67310fd08ee09c81d9046f2b1c10cc515107906a635d90e1176d047686f8ac681072e9c5d181a9216d012e20a811d080a1082012c02506c20db44df804b08ee26ea012c025043211dc041422d8b422d84113c06f161d08664cf836313f9009601289a284133f5c1044211827203cc49240f7922a25e414d88a2816b152c05a805d16c6016429580f70991082e1d4837320f90826104836f06da22d2104c9a106e22312100cadb0a1e22220fbca91066613ca0f8ce6f044e19ba0dac043036a024412940bf961e02fc12941ef852e0b320f5c6071dba1bbc18b41c18452080c82287c302462e5a0dbcb6515fe2d8a03ec07d1e7619220d9ca271fae35da09ccb39027104f6420874f108501ee09e8199007a01ea0d6c6a1069905f6114871682f3244448d819b122d059607380f5003504f610890ec8273000c196413592aa25444a98477129904c64178585105904b62948e0e815f02bc2da411d9fae2bb2089c3d50e6d02be1dd8fce80ef115403b80af0139040634a877b144e1cc43d386750d3e0402086c79706ad04160a983188203129c47a8e19152d027679d85248027004c04e89ce81ff2b9407f81ea813b004c04e40ff812a093488940ef85d608f409c823881ab192c33340c58a062d1c27440b9820236ba047c8cf087901ee0cc807b011e05e205bc5670c5e06ca051c6910b9902761b588ba8087444413a402388da0d42009c37106d2239a005cc27027a08da004c40b078d000e122800303a6002c59c800900063854718802300263dec70980430d760b643008141074e0c6a021c1910bd5008e001800b16a2384a005c00303a6000c004800b0d163df417c82f701fe004c7c0860504260024001800b0d163df417c86db0cfe1a240df812d032214fc2f58257040203bc21f40138a760d92005c0030016084c5a882fc8017000c004800b2072019a005c00301f6167c0048d7d0016381c16d86930d6608b2005c00301f6167c00980091afa010c70586b31f0218046bc8693090a002c1d481bf039e04b403d809d05fa16b42e0802317c20b12005c003008635e424280091f02180470580fb00260a9c049809d05fa08142d6823b037e04b420889690832002a04ecb510005010e00181cb0459008e34286910aee1402001c0230d160bdc10980230d160bdc17c80410006002475f85eb041e02dc0218dd30e79010e33f86891b463b3a011c00300860ea40ec800900461aec16c81331c262ce404e831f03e23ba42ce8c2b0691027600481d916720b642de86a30b563bb2021c00900461aec59c83a704260272011c0030012008c02181d90752076c0e3812d0dba164c2c885890cce205c27f40438006008c6b38009057e19540ec81c71bda04b42b6847d05121b742c88e0109fe0be42068b89058900d641f862b1639008e01182130046000c00480a303b20ea40ed81c7025a00d470282f90d221a1476783830b82374c6b38ef309120b1201ac003014607640e3812d03b60ea4011800905ea010475f8d67041e0c0c05b8b89006a010c2ca8208808701042e08042816f0aac35140a38006076405182f90d0a1a44011800300123c4c7c48ead0172071c164812d05323b3c1c18dd31ace085c05e82e905823814281813506160cbc14740a38126008c02082f51e26000c00481d91ace0c0c05e804317e22e22021cead0c0e15f435181ef0a7a0412011c2f70d1e1a1434882fd0006002437580d51d9d000e00180230d160bdc004804304261a2c17c8ebf0bd63a4434582f70cfe2edc18d8029025207c47358d6911d9010e00180230d160bdc17c800904263afc02180a31775010e75f8dcd2176010c051ce9107fd010e36d8029216a02da001c0090086382c00180230d160bdc17c82130cfe1a2475f853f1ba61002021c0230d160be417b80410da600242f1873d00861d1c6e6876d0209010e011868b05ee1b4c2f18f1305f2002402186db0cfe1a2429f820106b6374c29d84bd087e11ec0b285ea8087008c34582f70426008c3698042804700240118e0b0d661d1c36580a31c2604cc16c8233069216f44a084f7063d028e011811d0012008c35986cb0e8e382c05185ad0711028e01180091c16) (q (ReplayFast.packedGroup 6 0x3b470890a116c205740f540618d7e0a22019c0250032084409c86bf00660afc15e84b717022d8c030828703ba05b488a8607070a033a030c02500660af435f82bf096e2e04108806117e21b4c0b640618422009401982bf0d7e12dc15e8b8121c637840418b0e8067009400c850304221afc030808d0066145c0d58359013a1aec24b80d9012627442bb81291d9602842ce815d07e616d41ee801a8143181c1fc83d50b6d0276108808d003200cc28b86bb00c2125c2818a7d013a025c095843309fa15d42da409d8066023401282c303bd013e1ee83d504dd012e5ff8ed308d500ce0fe813903020094153802d0066012c4b94033811a08440308a7d013a04e40fe8181004a00b40278571214a00cc10d8373003a0f342d885b50cc219745ff846a813b2e841f5815108ca0e341e6408d80c200942a580190a06084409c808d017a024c1a082ad074e0c643e1900f0ea23742046c0b5027208440ec854b0caa00642818a7d00fa093466d824500c61bfc36e4061803204e411b8139003206040fe8025054e140c108802d0d7e076482c81250866012c20a82c300c1012e31880aa804b006428180250096154c046827b0396074c28b8191175d02362a980190a06084435f81cb03a6145c0628baf07ba0f54076826f09463d341d8404b84221afc025827b017e3ebc1c7842e8097009400c850304221afc025808d0a2e06ac05080d5013902862ce81630b69027624b86070b6e16c452b83dd02aa2d82046c04b003204e410880250a0602340508cdb049a0914031862b0a96060434a809d02c6132406d8b930db102760258019027208440128503011a028466d824d048a018c10f802d0d7e1a5404e82010c82181c2db8c93193e0f243298422813b012c012854b013a01740ff40a18d46058c064408d8a962e8c0e38d5d201e1d4436a404f8d2a1de43e7829d12e1012e10880190a0600940ec86bf14ee04e4025808d096e02cc027408d8d7e084430385b707ba181c2d886e90415012e0e1814902a20ea40ea8fb100962d8c1d881b70db9012e53e81730b6a3ba43468c9117e61312019c6591e35009600c86bf0096009413d82750032084409c86bf0066241453b808d071e12da046c4a3057219b47728b8b00523642019c27b0066140c0ec9059050e0494078402580321afc012804b83a60a22012c6bf0422006401281390d2a012c821840314a60b545268e7a80c316d45b18286809708ec00c402585c20e146088ba31bca00944828ba920b100960ec82930d760c8a00cc08d004a084435f80670096028400c8a37096e0f741ea84a3039605b41368e1103320054850853902520674030835c833b181c1054199845a006c2d8815d0c0d05b625b82bd16c60adc13c81dd0c0e202202fc553001e03f40cc404b8d7e02340338025054e00b400c84b70792438c0e9816d161e017c02586bf011a019c4bf404b9d9a1ff43ca87a3060e012a0b6c6bf011a019c1088025003212dc6f081d3090a1b4c1708385174605b45ca8ed303d2167435c8faf015e40cc0d485d1033907a625b90e30152181c067c01d0b61006635f808d00ce278c01282a7027200b40508b1d060e0062050c1d3011b0094108808d0b3a028415e85b517022d8c06781dd84f216742da86b920ee0f541018b0f09461cf41478e5c819f0284046859d0b6a009415e8b8104f20adc10890e31bc2094c7d080830bb1023601282110d7e023405082bf057a0adc25b860717020f742d8892304f21a0412980cf16c106ae36982e1070a37cc0d586811dd906ae17083851822379408640a18272084401681ab070a30445d18de504f9023601282110d7e023415f82b70142181c13c91150b622024340906a83571a7401881fd144d064e0d58318811b023409c8031005a07f458e408d804a084460882b91ba900961cd8211004a167453e86b9011a064c12a827504f616d40378e2b046a28dc1ea8f951c22074c24281cb03ba0c6c86c8ee50e261c34387870903d23af41408206846b1ae487183df07720ed451a8f950cda17c20b1cf4d009f167476983b102c6013c0ae4193804a29f40c9408d804a1674046827b071e16d2101c6d3048e1dda0ffc6dd09460ec2018c03108ba0dbc286408d805a04e40128a7d011a278c58e415d85c6080a027c6b91cb63794128824f1ade190c0ff8099180643d42768234804b084435f804f02ba019c0128275146e181c7ca85b112463b9400e40258d7e057403381d313c600920aec2110d7e057405fc27514ee02fc13a906109ea05cc77241b385c608ba0aec21114ee04e4016815d13c60a620aec1b302ba03520d9c2970272013c0ae81491fe60ec45f8415d82ba064e4f18211027200b453b829882bb04e40a48211009e07641d481d51f62064c0ae82830366055c275428387621b740db85b502e61a342cf857a836f12cc2d384bf061a057a0aec15302ba0ec436e84ad09722f5414141938cfe1a0418a86dd0b6a12fc5b184b902bd054624b85210d7604944e8407d892e2ebc3a8807c81ab05846e687f701a9052653c819281933a641f284970a3a01f604581550205013e35f804f00fa0a54064407d8d7e013c03389e30292009609c802d0d2a3b343fe88030df21de403880250031013e10886bf009e09d413d807d0143181c25b803f135101f615c906100cb) (ReplayFast.packedGroup 6 0x13a436287fb1abe028419a8a1f14321b2450e40a1910622243648886812f24b419a8844812718940f540878a062414131812514fa10cc06b85b50ac602ca01ec03d202101ee06e81070459012e0718b9d06bd011e3c187c8801725bc0058b9112e5002e023830900161ad402584510e0a243c4b8807b0c5230342f987b712d901ee487895912e22494314807a80e31574038407b8d3207b2038c58117ea42c2025c55f008f002c2494033801e005c094849f012e2152005c3091722002c0198e0f0d6a07fc0e58e0b19be050406c810480673dec00585ad0b52277c7198e0f1ea60144102850307361afc17f8141006614cc6ca84cb009601c4043848500f6278c20986db032a08dc2a480c1008e15744bd40879af242a4716407180a23dec2f983a920c60a9c3458d790292278c2a487790db21fa43a9813504ca0282025cf7b0016383c01985330996277c6ca81410b5a16a47198f5300a2140c1cd86b50d7e0bfc159803102c2373405290bb04960fe411b821d0702103c4f185010ab2011e22880c11d5e25ea019c14113be383c028851f0326045c1b9838b1e4e2d4c58c803113c6021a005cb910066072c0198051008e383c0df8503039e002c04982cb1dfa418c3458d790292278c2a4824110221e944b58e8901c22492005c033039e011c0df83a90716026c7078fed0752012c6bc84850c8214cc35a800b00e2138c273823702de11aa005ce0f1ef63fb402580511cb614cc2d386e1046e0904005890e8097057438640478066383c28f80d1037e0ea41c581cf0136014470786410a3e06fc35a8571008e01845d68485009616d2023c6151f8a06c2019c0471c161ad466f8e0f03fe070c019809302d603661b980d882d704140ea8efc81b300c401b84511016357c136816a8067011c1d4838b0d6a337c7058641006615ac1564033808e382c35a8cdf1c1e07fc0a980610a060c7c2da803107920a94019404781b2011a052c1070e1238b43188088810f0aac34c8924808f3734159838d071601447bd8e0f0a061ad417f8fed20a60ffc11c8533020e011c03090ad02e200dc6e689ad1b9a15dc2da8031079215d4280848f014a39c404340a5814a39c48514047825208dc2d3804716c108e67078fed056637341c5838d20a60ffc02880310b1e383c7f6838b071a414c1ff851f21760dcc281823904da1a64137892c856703641d44105820a383a156c22f0c661352155c26d1e3a02dc74041498d2e0aaa019c45113c600cc3bd87c70f4e3f5c0a442ab8d3226ca152c3d307b6384214ec6b507ba12bc1ea90ee853727c44f78bfd13d50a66320829883bb1ae40ee4299856a348214bcb0501c6240a142c385050a1ae43a1416d82d20ea2086c2e102da30441c286b91cde0432145c833120e0cc4486428985aa0b9a141c2831251060e366814f05b2060c2b942878a0a28c41ce8bfa83db0d9c0f6412f825e258a141c95d0662210213ec92b10860cc44af426f8aba27e2136c6a50d4e262a128c5710e4500960df80750dba113c31c82b71d420092097c847066224ba04ac2ed1c7638e418e8095025d093e422892d06622582119c23300a7014c774909705d9014e18e831b00a61852047c08f090906ce35a8015045e0eca068c1bf039e034411d40d98d6a05846e6816901a20d1406c831d0632180c0d9424ba022414c008822f042108f60dc801a8473140c36e8b19097212ec1208239082208f40a182ea84230e340958318840f1ad4103822f0327064c1084207802a0b8c103423b875208440498efc847325ec5188978846f137c186423585ca2a9a0d7c12b035e015c5de422d971e330210fc33b1d761d2a0f9c08b081103be13b827b03e60192060c23905d603bc0608ebb0675086e2b88b8f090a09a427485391a8506c62a981b1025e185424d854720e9084677890c8814b317c6808ceb19ea347c052824a840f045c18e40fd84d23512064c1d30191031606290a107b203f4264420390022b72100c7e7089107fe1708385220907f62a18a0706de238a0fdc6ab0e0d07c63b7844283db1a9431a877506863a020f5c907066a20ca0f4c86310ca40dc42f41dda08a031c17641b785c606d61148a2483573bd421b41a9922a420c48b419d843205520ccc49f08e5057e35c8e1106360c741148718812f115c04b40b38166057a04bc3950312025c2694191974206bc0a8405f80de017a066c6b905b210ec2de80cd208a0c7411585d10bae172c86d86d30ad63a6c166418781362e546fa41839c760c7a0bcc1bf011905ce4248335126105b61c2864e82c70e5402b4149930a261c4c1814912ed05761d7871282ab3b343fd8d5f0d3a2fac64683068293158481b403b80763e7a0a3c38d10a904e60a3818281e32b1c28385151085035e00b818681ab180421740cf8b4a0572062c4990c3902fe1eb80d6817b167414540b586de0d8444d40aba0c237340568ee68143246c48c863502f1027609c8019213d023635d8129093e2742041c1f1015100ee01d81b480e316d4030c68d0d0e07b2019c9e300621de200ec5b501520072012cf9503f6094c00a83208033006428182110d7e0094019806703a6018425b8289146e0f741ea816d04da428400a819880c30064281802500661afc03381d3042200b4038835900c2154c0e58517018a1aec5d783dd07aa)))) (q (q (ReplayFast.packedGroup 6 0x83417180d907a21c84057400d801600c42ce804906124164298804700ae158c83c86b90b72006c1d5885b07a617cc06a878b00f641ac881800d04d601941d4400d8ae214c482c802f012e0034660402f8ae22e3c116800d99e234ac6888d09005e030c006407b809200c402383090a62002c2ce905900ae158c83c801b07a6216c06a878b021e17cc35c830f0ba2397c39082851a663a747ca848f00f6027c6ef869d15f2157427788a4813f06b44b6407b8ae22e3c6888d4d0c2634f202bc59d0d72047c1bf8e5f07a212da023c3090a6241642ce800b20f21ae402d8721008e38440be8056808f021c08384170756216c2f9857100d202fc03d8cc118b2011c0a180a70725015e184853120b21674005907900b61c84878801b01a6015c2b8806906e601ec0028818812726044cb862701c102461d3803880c339bc1178091056e015200ec0d9003900c6049804900160954018859f00c24164298860710b616bc2d88bdb1cbe12143038137071e37a464e8c5b1a8a027c69f40618092383c0308fed0ae2155c36e86590e45028e0a080a880c31ad400580310b3e0f4c2da81410126383c0a9831f002e07fc0bb85710d7e04dc1cd82ff016a102c0518ddd0cb242a4675821f19e900c60498049001600c43038061017a0f7c57d80e8817b181c4918215096e16c4054803f0d0241ac7cf40618c0e248c298905905fe03c4007811f017a082c03085af20be045c774872b0cfe055c09b86dd086a15c432c87d2822f050418c40f19246006c10a84a080c31e2c10540318126012400586b5006203a400882150152041407883730b6a0184087896b12da136c4b740f1802208540548105007e0e9c13d40e99c220f7c07440318d6a383c0ff800b00e605640184073802208540398b0e80631ad40058e11006203a606c801b023e1cac774831c806315c47bd85ad07a200c4068c7090e460bc438640319ef6169c2d686b5015e00c41c581b2812701240494019810e26342b08018817f3f8429a857100f6001408e4093820e14cc12e8e0f0c0e024c06e8de91985024e7078087000a0282024c00b00921d1c049804d017e0fac0a8812507e6051a05fc747012601342ce84970d7603448788e11017e35ac2618029011a040a068c0930b3a125c0f983d501160fcc0dc8a490db61aec06883a7035e05a2068c3a90072079486d40bf81261d1c026805b0b3a125c8788e11207a02fc25e81030b5e04a401a8bb70ba20e9c2b540bf9f4e0304242801b0e3e083404e826881271d1c03c407d8d7638443e0801a80f3181c4918a57009a006c094803508ae08ba026c21507ba12da024c00b012601f406880490b3a41dc0268571050a075403c80f10f66196405f896f12da142c07440f18b3a41dc1ea8ed301e2186c87840f18d120a3a004c3f10011034600580930b3a41dc03e81d502b202c403c80f101a2057a078c07d02b202c4281804d0ae20a1452b85f301d22e3c04bcddf0ace1a7404b40e9817e1a5434e86c5091a1ff44bd898f03ea2e0a05fc48503fa09a457b8c170405024e026800b00fa024c05f40d98b4208342da40d1874e03ba05fc0490ae2181c2428a57034e1904209846b016b070c0ea818681270134005807d0c0e024a04bc0b50c42289a049c92314ae03a414281c302a605d410582151ab2136400d407d809a002c2b8806900fa1ae429c84e9183e0a7c6a58093068e027410d40938b3a41dc2d6820d0eee022c7a2407d809a01a403e85710c0e13a43d68d4b000a086a043c097132100e601c805480fb013429c40698f062e3a031c5710ab61c8a026c00b0d6a337c707830902c23734103838d1bf6414c077403d8542058a01ac6bb046900c619f86928017002c84f80688017034403490050016074c0348031030207ac002803d00fa1a7451380350c56249a01ec18103d6001434a803d048a093431580630db21ccc05f403d8d3a07ac5138035181500c603480310016060434e80050d7e00f403e8093144d00f623f854d010e14dc0e3804d1fa900c6034803d03d605cc314869d000a0a140188a2701e201f6281806900160864563854b01b201f2078c6290d2a1b643998245049a018c05fc139107900f6005854d00d22e9c01881eb02e618a434e8005007a012c5638219144d00f6005854d00d22e9c01881eb02e618a400286bf007a03c458e403d807a02fa034c00b00d2073408b406980d2124a08bc00b00d2045c5ef8dee822f22fc868828b0d6a3ab436686cb025a2e443008283089a18a4837881d21a20894103837320e204ba070c93311521d5c4c440d98b3a3a641f286a3092e012c0dd808b1dba040c8788ed313be00a41f483b0807b0d1c1eb81f30a9600f43b840d183b2002a060c2e5033101a60348974817f181c05f408783b611fc1eb81e71c9202c2034c00b03a6002c5ef8e0f17220c240968ead038e076c7f680690c16383a034c0a50475013657981aa809714740264035866a0db401a40198a6a3f8408380dd00d23302005c00b1bde0344060800512de162c41e82670032019c0c880871d9a1ff43dc804b1182285c1af89fa8097227c4b5804b1295006601b80c10d3a002c6f780d10b1620f4133854912de001458e81a30a06098c00c84dd12d50346060896d12de1a84002850b0c1d03060058974811b0e3404640a18d3a) (q (ReplayFast.packedGroup 6 0x4344006800900ce181c2ce80190bde08547a98025090a00bc01f871f0a7624148568c55021232ec0a1883c807f002c004800d0022434403380190bde08540128f5301b2181c2ce855303f203b400d83f3037200fc17d86bb009217c402ac46308210126115845f0f02021201fc4850e3e00be09d858b04d1009603a85551f1e073c04740198022002403386070b3a00342d68f4d0032027424282690e3e42b4027837721c6011a00cc555068e14ec4828f008023003435d86cb001a382c249800b004a1804004800d00a200bc2d4896f001a002c06c80a3006a0024028802f042a006c24e87471b2a3d4c1028b911c1e00642428503007e1c7c008830d01022224038888680231c7c01a801b037e05ec12a831907521b842738b950372118c8548c57197e004464c403f827617ec12f803f06c20a2201fd0c7143d00be06c85b51f3e01bc02b4025892600342d680090e8e002c028806b037e061c04c802521c6089c02885ad004a37848718f4d154200bc0ca8b0e805f1b741298428804b01442aa8024801b00346f78309001a37bc7bd8009052a1ad4366800b001200bc024803f001a03647748b910d6a07240c7868b0dc201540f7827680ab0b840de8b968093002c004802f17221ad400685ad0106063c34586e104f2059c13d403f80120a54017800b001200fc35a86cd0d6a054c18c831d1cde3c942bc403f972200bc006800b0b5a020c082403992e225ac4b6863503e100be0068492802f036403282748023050c7d5400d8012072c004800d0016004435c859d002e00bc82c8531037e073c02e87210c2200e42d78de106ee0b0201cc009001a005c005802f00ce17cc043905900d20dec10d402f821a4164298807300b643e200bc00903960024006800b00ce13a429c80690ae2005c242821b1a86162c09d40178aa6443406240118012003400580110396416429880670c0e021c09387211af212146f480a101f900460338607124602f452b90a1039614e2006c00b00120c245c881cb1c1e04342998b5300be016c320800d016e1ca2006c25116a50026004800d172237ba006c00d05c6002c49180090022005c86881b50c0d005e35d82e3124608343008083214e0c7c18d8247048604ac1ca401180160034171820d002a002400886b90452033c176831f0636091c121812307290046006800b1246181c35a86cd00160034491860701b216840088009002e438c2af829d049e016c031827c802f002c006892301b20b8c10685a1002a0044886810b0c0e1ad429983d1188a0344057400d802e1ae4004800d1f2e37ba006c009005e00342938dee805f005c35c802f1f2e00246f7402f805e005c1848530805f0034004855f1bdd005e0048def0d6a1b34004800d0d6a1b7c0a9822f063e0c641708b3e801b124c004c00b00122e4405d85ff001a083417180d907da19dc1e88e6f01560e3c21a8a25221a1b7482c85310e410036005800920c201f405d85ff20c23ba41c2838d07160afc5c8839b05fe04840398b8b001a075405a8059149e205c53c80651bc60fb42d685a9002e00d411e40178c9a4164298879c801b077c336806c8013002c0248009005e0184004800d0092002c00b8309007212dc092859d061200fc24e83f3078e2c1c7ba8461038607545ca805519ee437201fc21500fa215201cc039042a00fc7d085d88073099c18486bb07be12741f98b07007216b41a94039871e2c3a00bc049020e01842ce83090012003435d800b120a14ec02384b7042a3d4c03d8721002e12741f98ecb09fa0f1c230812b1fd62e542f881e50071011e29d89050d76002c7a68de1008e1c8410a85ad1696006c5d883f307ce0c3c27e408d856a05cc31a878e80c30024024800b005e0024006800b00c2023403e9054811b0034005800900c208440b6807d80ca024203dce11003605fc81e80c080af1a34343859f00f9007610a8073070a0072004c00d0092002c02b830900f606dc0928267026e015c2ce907900120f4c04b801b011a2152004c0570b3a0c2425b809f093a0fcc0048b07038615da04fc59d0b5e049483c8e1110aa289417d85d10db615ac1388770812f167483c85b90d76132c17f83d3054a006c42a82fb0412127c1c682571b561c740368fef0e16061c3a5844107ea1c9c38d8fc11ddd01ee005859d20f21aec482853b00b61c8403d82e304520e5c822831b09da2adc6e6904c80f7167485682fb00361a4415283f300120abc5d9812b0aed015e02b82671c1601cc303892310b63844842405780ae181c29d885b01ae03c202bc6bb1c1e0144039805b0032168410682e301b200c413d911520c60c7c0528236806310b421a86dd014a00a200cc0730146084401a801b16c20f4c00c81b909ce0fbc18c818700ca01b200cc40b030e1ef4036400d8092002c0068019005f438c06c4019801a00c4184859d0d72012482c8531003200bc23a8057096e1e2c6d6803100920c24298800d20b2142202bc6b9076a0edc05980470b5a3dbc188830f00520eea023c485008d00be0178b710ac63b8c25b8e5f0e4100be242800b005e0854023c09d04d232ec0728cfc805f006c1ef811f0f1612da00cc53120b2041c0438019000a2b1c0b98ecd100a1f2c2c58485027607a409880e319750036018859d0d720c24024800b20b214c40238057001a) (ReplayFast.packedGroup 6 0x4c4828eb880270024005800d001e1a2416c82f90da600440018e3103c100460018bbb022208ac114818902ca0fcc5df400f801a002c004859d03a22ce2006c00b0012098400480150016384c00682d90d761b4c28d80031672010402d800f1722083c36d803300ce10ec08980b90a3a0782007c2c70c821c443898729001e0e843788ebf07fd003e36989cb0c6a2b12006c00900162ce4099820f00ae0742005c009001e002c006801511da17fc00886d31f4642d40cb866b101e0692008c00f00120b6400688ed1a62112c17c400d801a002c0048015058e003c35c80111c2a004c7cc8b390032397c38982a9000a005c37740198da61ae416c90450636053474d8e4907fd005e59c80f9058e174472f856b0e2615fc154814f0eba1c82009c00f0d72002416c8011001a002c698801701ea38542d180e7002a056c009900d16722aac3ea8bf30079005e2ce82d9041e37140e040138be6002c004800f0d72003400880e701f20b646988f9901ea38542ce85a302b6004c18d85f106e618b44ba875d1c69004e59c82d9002a08ac3ea8b3f044500460078009001a002c00a82c71dba0c2400880130dde1c4c00282a88027003c2ce800905b200340088d31089616ba008c0110012003c16c800d03ba08a41848edd0016005416385d100261a2436d87210b7e0a4c08c84c08027002416c800f001a0774114822b002a002c35c8d3105a203344cd8b3f05b22fcc18e40118016002400782d9001a077411483091dba005416385030a6e38c439b8113096208fc51a8fc30e2617cc154869d002d003e0088009001e385459c82d91c2603ac04a86b51c62002c0098879066e0a42009cb391c2a0b6470980eb012a001434d80db1c621b143fe87a3027a0cdc24140118012003c70a8b3905b2384c07580950d6a019c004800f1c2a2ce416c8e1301d6025435a800b002a006a007c009002a004c00680db0006003c0088695000a1a743ae80190d8a1ff43d1874f01ed00660118d77163900460088974801f0024007800d041e0b6407c80530cfe2fc400c401b8c0e0b1c1548de90531006600180f903c1005e36287ff0d2a0b3c01b881080270034004800f042e083c00880150032005c073816509e20f4c30380770012003c107800d002a004400c801300061a7400280db05b2416436288050f9603fc12c81010c4a06a200bc00305b208cc33f8d6703c1004e0048011001a003c10782170032000c06d80150036039c0b284f107a6181c00988df00fd004e560807700260a6c82c80170c4a0d3a00dc0db05b208cc33f8d6700fd006616c80f90aa230140294017960a2c0457e8a9903f500561098b388023002400686b500220b6411981831671004635a82d90dda384c029820f1671003e59c8008801b384c004400b80060026004800b17be37bc00481d9001700240078ead21a2074c004800f1d5a002c00680111f5e085486880bb024e248c2ce8285002a041c03d849d07e60f9c08d822b002e0d2c7654017820e3ab4305801b0e12001406e40159f5e085474c8017006a040a008c00f00123ab486881d3001a00240078ead0bfe17cc868800b0b3a0a140088107002a006406c85ef042a3d4c03d849d07e606e400d818d1d95006e0838ead21a2140c30587090112055406e4019a0e60f242d6809d132e260406e81fd0c4e1dec3d3818b1311005608390d10a9a01cc36e805b0e12022406e819d158d004602586a31d320f942d68103002a00ea007c009001e3dec86881d30012003c7bd800d0d72002c2ce85af067a3ebc10a90d1021a049c00b82930a6e041c008872116960c3c1604017845616742d78bf1028a20247698016801f0034004860121a2074c006860121a2002c004810d0bfe003c1498537020e004400c85ff0bde3d4c390859d0d7243440e38611058100662d6809d1582024a008c54d00e61fbc36e400fa1a204342ff86b90a962fc40268689001e004402185ad098e022c2098017812200a2008c68b1f36082400a82ec801f1a2c35c834707ae02c40f9810303ba1dc406385d104e215ac18e400d8012002c0068ead21a2003c49181270176028c05e803500ae006c2d7849d076a0edc0e980c90d76004405286dd061a14042c384fc80230ea401482bd0dba36342c8904a801f3ab4303806720c20afc0ed81c700ba061c220856d08fa29e40778011057e19341cd82550b5a15141f686dd1cde3fbc38787130e46068475e8281056100360058009001a049c7bd90d10176003c1498537011a19041ba400f97e202343208728801b002c004800d21a2181c0339061057e076c0e3818708fa29e45c580ef08d2003c008c017169a1f72007c5a70b5a2e047ea8bad0a6d0036004800d03a6124a006c493001204b435a86cd1722002c028800d01b2028c0c98019001e3d4c008400f81b216d47cf80170d1e443c00782ec80331ad43668b91025a153436e801d1b560292006c12d0d6a1b345c885ad1e9a003487180a303260046052860a801b04b42a686dd0062029413d911503250026004800d0022072c6f7400d80160064491801121a202ec00686bb0012049c012859d0b5e00fc242802f0e3e42b402783c5008d00fe0a2885b0a7605e407840258032002c491801121a202ec00680bd00f214ec48280d70036216c242802f1bd2351200cc00b0022))) (q (ReplayFast.packedGroup 5 0x3f541a085970a9e002404e8e5f002600740138fb30e9a19ac326857d003e041c80b814b030a07640e280cb05ae4024196863d08f2005a00fc001196232e465e8c3b003e32cc20383cb1c8d009e00e8fd50b2e153c004809d0026397c1a0864d0afa116c02284e107be00042d683b5004200b46598cb9197a30ec00f84450836391c28a8ac8804300046608cbb187232dc338802108363d3a00ec3410b2e153c0048005065a076406f8ac680132f5c499834120e6165c2a78fd500520f24476800901ba0a5c0ec8c1500621e6c57740098b2e00a41e488ed0012153c4788ae706de009c3f18fd5159e101400e40298b2e153c014836f11e100a61a080090b2e153c01780290063038c454402f804e1ea40c58029800a148c53781d9073d009e102875f05e600141698946801b003408a400f97a2003a004c00912e9007e00f802718750096012801b005d00960128003124a00a44b68e0b006500a68598973006200a401b883d0a5e25ba01bc9710a0600da01cc83d0a5a25aa01bc6c910461f2c841402992e600a42f986cd0d0600dc4b885610d9218d441088230df21f2c0cd8969164225ac2828582806f00c441e802503b225ba01ac005127100a60178029006720f4018c0050a2500be0128003124900a660390810d961acc34086d10a0637dc4b985af079200e44b74025804a24944ac8005064a24e2012c00512720014196897312b20cac41e8975004a25bc2978aeb0da21a6c35883790be625c411886350402243a012c959004a25c4356832b107a25cc1bc86351f7a208441286f90efe00a42f985f7074a243a014c2010336243c09f8968804b0014196895912ea0cac41e89730d621b34296852712d625b434b860121a6243c31482868047133426b8ce6803b188c609401b92ea00140794019928e2bd449940179cd60c6200ac3190659004e05687dc80230014196400f8b9e3772006c4e5090d002e0c289f2801318145ec400580120b6400586bb001a003c34486d30d0e1b6c17c8b39002200547cc820f0006004c00b800511da17fc51c8067171242d40cb83fa800b0024005800f0db61a2435d82d90d0e0be400686d300222ce41078013002e01040018f99002a016c16387130552001437780cd01f60fcc1d1801905de0c6a00cc00905b2002c35d800f16721a2434382f900820034369801100b61b6c1078013002e000c7cc8015058e1c4c15480050dde033407580fb07e60e8c71386f30b5a06e4797871b0a361c4413f82ff045617441ca87290de2114c1d0819f1fb61d6a00bc1130a3a02e2009c0090016003400786890d760b6417c8b3900821b4c0088f9900b6) (q (ReplayFast.packedGroup 4 0x3e006892500060044005904112e9003601a802500020ca4193883d12ea25bc70586050da21b2c01c896d0a061a0412483550b5d0006007800303b20004006400f8012000630280010b2a1b42000c6051c06003c1468000801f1814139400d800a191400c400b800a2564328883c801300444ba400786f224e2000c0010006001c70780090722401c36886cd17a2003c342896d05f21bac006400980060022003c00712e9002616d800b1c09001e0008003002100062cb854f1faa15f4004809d1cbe004c00e8027000e000400a8cc1195e32ec61c802b088e096a00ac007003e005c32e8027003a3f542cb854f00120274009834121ce0bac56485150a0e21fc4b681d9038a075c196809b0c7e3f72003c01f0b2e153c0048341020e052c0ec81d705ae001c1518014803f009c00e8fd50b2e153c004809d00260d042338463003e008417581070ad223640ec81f68043285456485150a0e21fc4b6832903c6296200fcfd5013a397c326801f195e32ec61c8221196d007e2cb854f0682041c0ec8010802f009c00e8fd50b2e153c004809d0026397c1a0857d1f661d3400b8029003e026c233802d0042352c69b81070ad2052c46c802312d900a678485ae802f3f5402a8009005200b400b4029804e23b418985ae803f07140e39004802f) (ReplayFast.packedGroup 1 0x2003449240018012000c4ac8005004a002c09b86050002003c368896f12da001c5fd803880130024001801b1249)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40288 : (runProg 6 (evenMask 217) (s40288,get4 s40288 0) p40288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h94 h100 h109 h114 h117 h118 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u67 := (R (R (R (R Z4142 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u69 := (R (R (R (R Z4144 u20 20) u36 36) u84 84) u100 100)
  have u45 := (R (R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100) u109 109)
  have u53 := (R (R (R (R (R Z5134 u20 20) u36 36) u84 84) u100 100) u117 117)
  have u63 := (R (R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40288 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5333,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6604,Z1871,Z1871⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z304 7),(R (R Z4839 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5518,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2072,Z6903,Z2072,Z2072⟩,(R u121 Z2955 121)⟩,⟨⟨Z486,Z5048,Z486,Z486⟩,⟨(R u28 Z1346 28),Z5772,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2241,Z7565,Z2241,Z2241⟩,Z3353⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z5146 u20 20) u84 84),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u63 Z1571 63),Z6192,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R Z2475 u46 46) u64 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z941 u3 3) u20 20),(R (R Z5361 u36 36) u100 100),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1949 u46 46),Z6700,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u62 (R u53 Z2774 53) 62)⟩,⟨⟨(R u7 Z337 7),(R (R Z4911 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u109 109),Z7048,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3021 57)⟩,⟨⟨Z523,(R (R Z5074 u20 20) u84 84),Z523,Z523⟩,⟨(R Z1392 u92 92),Z5960,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2272,Z7732,Z2272,Z2272⟩,Z3425⟩,⟨⟨(R u7 Z720 7),Z5198,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1611 28),Z6276,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 (R u114 Z2542 114) 121),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4758 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u5 5),Z5422,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1977,Z6763,Z1977,Z1977⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z4940 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z5633,Z1224,Z1224⟩,⟨(R Z2183 u122 122),Z7167,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u28 Z556 28),(R (R Z5095 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1450,Z6029,Z1450,Z1450⟩,⟨(R u45 Z2313 45),Z7839,(R u45 Z2313 45),(R u45 Z2313 45)⟩,Z3505⟩,⟨⟨(R u80 Z788 80),Z5230,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1701 65),Z6420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2626,Z3741⟩⟩,⟨⟨⟨Z259,Z4789,Z259,Z259⟩,⟨Z1088,(R (R Z5452 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z6883,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2923⟩,⟨⟨Z456,Z4976,Z456,Z456⟩,⟨(R u121 Z1274 121),(R (R Z5690 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z7278,Z2220,Z2220⟩,(R u63 Z3230 63)⟩,⟨⟨Z599,(R (R Z5120 u20 20) u84 84),Z599,Z599⟩,⟨(R u62 Z1507 62),Z6104,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u63 Z2407 63),Z3581⟩,⟨⟨(R u80 Z807 80),Z5263,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,Z2657,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5340 u36 36) u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6636,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R u53 Z2720 53)⟩,⟨⟨(R u7 Z315 7),(R (R Z4846 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5523 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),Z6911,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2959 121)⟩,⟨⟨Z490,(R (R Z5058 u20 20) u84 84),Z490,Z490⟩,⟨Z1358,Z5797,Z1358,Z1358⟩,⟨Z2246,Z7627,Z2246,Z2246⟩,Z3372⟩,⟨⟨(R u80 Z682 80),(R (R Z5155 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1582,Z6216,Z1582,Z1582⟩,(R u80 Z2484 80),Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4736,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5377,Z958,Z958⟩,⟨Z1954,Z6719,Z1954,Z1954⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z344 7),(R (R Z4919 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R (R Z5591 u36 36) u100 100),Z1197,Z1197⟩,⟨(R Z2161 u46 46),Z7141,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z535,(R (R Z5078 u20 20) u84 84),Z535,Z535⟩,⟨(R u28 Z1398 28),Z5980,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,Z7792,Z2280,Z2280⟩,Z3443⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5206,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6292,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u114 Z2590 114),Z3715⟩⟩,⟨⟨⟨Z141,(R (R Z4765 u20 20) u84 84),Z141,Z141⟩,⟨Z1060,(R (R Z5431 u36 36) u100 100),Z1060,Z1060⟩,⟨(R u7 Z1987 7),Z6818,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u65 Z418 65),Z4947,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R (R Z5653 u36 36) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2188 u122 122),Z7204,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u28 Z566 28),(R (R Z5102 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1469 u61 61),Z6048,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7848,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u80 Z795 80),Z5237,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1712,Z6436,Z1712,Z1712⟩,Z2642,Z3760⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4797,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1102,Z5462,Z1102,Z1102⟩,⟨(R u71 Z2023 71),Z6888,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2929 u128 128)⟩,⟨⟨Z470,(R (R Z4992 u36 36) u100 100),Z470,Z470⟩,⟨(R u121 Z1280 121),(R (R Z5705 u36 36) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,Z7289,Z2226,Z2226⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u45 Z618 45),(R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u62 Z1515 62),Z6124,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u63 (R u45 Z2415 45) 63),Z3589⟩,⟨⟨Z811,Z5274,Z811,Z811⟩,⟨(R (R Z1789 u3 3) u36 36),Z6516,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,Z2661,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5347,Z907,Z907⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6660,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u53 Z2731 53)⟩,⟨⟨(R u71 Z321 71),Z4866,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5535,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z499,(R (R Z5062 u20 20) u84 84),Z499,Z499⟩,⟨Z1384,Z5845,Z1384,Z1384⟩,⟨Z2254,Z7682,Z2254,Z2254⟩,Z3384⟩,⟨⟨(R u80 Z689 80),(R (R Z5176 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1601 u127 127),Z6240,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u80 Z2493 80),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4749,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5400,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1961,Z6726,Z1961,Z1961⟩,(R u63 (R u53 Z2827 53) 63)⟩,⟨⟨(R u71 Z364 71),(R (R Z4925 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,Z5603,Z1206,Z1206⟩,⟨Z2166,Z7150,Z2166,Z2166⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z543 u67 67),(R (R Z5085 u20 20) u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u28 Z1406 28),Z6000,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2289 u100 100),Z7818,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3456⟩,⟨⟨(R u71 Z742 71),Z5211,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1674 1),Z6368,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3722⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z4772 u36 36) u100 100),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5436,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z6868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2885⟩,⟨⟨(R u65 Z427 65),(R (R Z4954 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5663 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2198,Z7227,Z2198,Z2198⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u80 Z577 80),(R (R Z5108 u20 20) u84 84),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1485,Z6068,Z1485,Z1485⟩,(R u126 Z2391 126),Z3531⟩,⟨⟨(R u80 Z799 80),(R (R Z5247 u36 36) u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1743,Z6460,Z1743,Z1743⟩,Z2646,Z3789⟩⟩,⟨⟨⟨Z291,Z4806,Z291,Z291⟩,⟨Z1114,Z5474,Z1114,Z1114⟩,⟨(R Z2051 u36 36),Z6893,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u57 Z2936 57)⟩,⟨⟨Z478,(R (R Z5000 u36 36) u100 100),Z478,Z478⟩,⟨(R u28 Z1302 28),Z5736,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z7392,Z2233,Z2233⟩,Z3322⟩,⟨⟨(R Z646 u69 69),(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1520 62),Z6148,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2448 u109 109) u127 127),Z3595⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z6532,Z1803,Z1803⟩,Z2665,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u84 84),(R (R Z5354 u36 36) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1925,Z6680,Z1925,Z1925⟩,(R (R u53 Z2741 53) u61 61)⟩,⟨⟨(R u71 Z332 71),(R (R Z4906 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5549,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z7030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z517 u3 3),(R (R Z5068 u20 20) u84 84),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1388 u92 92),Z5910,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2264 u36 36),Z7727,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3390⟩,⟨⟨(R Z703 u94 94),Z5194,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1605 u127 127),Z6260,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2507,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4754 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u53 Z1027 53),Z5415,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1973 u118 118),Z6744,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u63 (R u53 Z2839 53) 63)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4934,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1212,Z5612,Z1212,Z1212⟩,⟨Z2173,Z7161,Z2173,Z2173⟩,(R u121 Z3059 121)⟩,⟨⟨Z548,(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100),Z548,Z548⟩,⟨(R u28 (R Z1415 u20 20) 28),Z6016,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2293 u100 100),Z7832,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3498⟩,⟨⟨(R u71 Z749 71),(R (R Z5223 u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6400,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2613,Z3735⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z4784,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1078,(R (R Z5443 u36 36) u100 100),Z1078,Z1078⟩,⟨(R u71 Z2010 71),Z6878,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2900 u64 64)⟩,⟨⟨Z436,Z4969,Z436,Z436⟩,⟨(R u121 Z1265 121),(R (R Z5673 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z7262,Z2210,Z2210⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u80 Z585 80),(R (R (R (R Z5115 u20 20) u36 36) u84 84) u100 100),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1497 u94 94),Z6084,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2401,Z3547⟩,⟨⟨(R u80 Z803 80),(R (R Z5255 u36 36) u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1756,Z6476,Z1756,Z1756⟩,Z2651,Z3801⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4828,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5511,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2055 u36 36),Z6897,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨Z482,Z5019,Z482,Z482⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5754,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2237,Z7518,Z2237,Z2237⟩,Z3335⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5139 u20 20) u84 84),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u63 Z1560 63),Z6172,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2452 u127 127),Z3610⟩,⟨⟨(R u65 Z849 65),Z5317,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1814 u67 67) u100 100),Z6588,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R (R (R Z2690 u20 20) u36 36) u50 50),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5335,Z859,Z859⟩,⟨(R u45 Z1876 45),Z6612,(R u45 Z1876 45),(R u45 Z1876 45)⟩,Z2697⟩,⟨⟨(R u7 Z305 7),(R (R Z4840 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z5519,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2076,Z6905,Z2076,Z2076⟩,(R u121 Z2956 121)⟩,⟨⟨Z487,Z5049,Z487,Z487⟩,⟨(R u28 Z1347 28),Z5780,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2242,Z7599,Z2242,Z2242⟩,Z3355⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z5148 u20 20) u84 84),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1574,Z6200,Z1574,Z1574⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z942 u3 3) u20 20),Z5363,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R Z1950 u46 46),Z6708,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 (R u53 Z2780 53) 62)⟩,⟨⟨(R u7 Z338 7),(R (R Z4912 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R Z5587 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z7049,Z2151,Z2151⟩,(R u57 Z3022 57)⟩,⟨⟨Z525,(R (R Z5075 u20 20) u84 84),Z525,Z525⟩,⟨Z1393,Z5964,Z1393,Z1393⟩,⟨Z2274,Z7778,Z2274,Z2274⟩,Z3427⟩,⟨⟨(R u7 Z722 7),Z5201,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1617 28),Z6280,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u121 Z2547 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4759 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1050,Z5426,Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6778,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u1 Z392 1),Z4941,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5636,Z1228,Z1228⟩,⟨(R Z2185 u122 122),Z7168,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u28 Z560 28),(R (R Z5097 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1458,Z6032,Z1458,Z1458⟩,⟨(R (R (R u45 Z2316 45) u46 46) u61 61),Z7843,(R (R (R u45 Z2316 45) u46 46) u61 61),(R (R (R u45 Z2316 45) u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R u80 Z790 80),Z5232,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u65 Z1703 65),Z6424,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2631,Z3756⟩⟩,⟨⟨⟨Z267,Z4790,Z267,Z267⟩,⟨Z1089,Z5454,Z1089,Z1089⟩,⟨(R u71 Z2019 71),Z6884,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨Z459,Z4977,Z459,Z459⟩,⟨(R u121 Z1276 121),(R (R Z5691 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z7283,Z2222,Z2222⟩,(R u63 Z3231 63)⟩,⟨⟨(R u45 Z606 45),(R (R Z5122 u20 20) u84 84),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u62 Z1509 62),Z6108,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2408,Z3583⟩,⟨⟨(R u80 Z808 80),Z5265,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1779,Z6504,Z1779,Z1779⟩,Z2658,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z5341,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1898,Z6644,Z1898,Z1898⟩,(R u53 Z2722 53)⟩,⟨⟨(R u7 Z316 7),(R (R Z4847 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5525 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z6912,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2960 121)⟩,⟨⟨Z491,(R (R Z5059 u20 20) u84 84),Z491,Z491⟩,⟨Z1378,Z5799,Z1378,Z1378⟩,⟨Z2248,Z7628,Z2248,Z2248⟩,Z3373⟩,⟨⟨Z683,(R (R Z5160 u20 20) u84 84),Z683,Z683⟩,⟨Z1584,Z6220,Z1584,Z1584⟩,Z2485,Z3645⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4739 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5379,Z961,Z961⟩,⟨Z1955,Z6720,Z1955,Z1955⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z361 71),Z4921,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z5596 u36 36) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2162 u46 46),Z7146,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨Z538,(R (R Z5079 u20 20) u84 84),Z538,Z538⟩,⟨(R u28 Z1400 28),Z5984,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2281,Z7812,Z2281,Z2281⟩,Z3445⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5208,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,Z6352,Z1659,Z1659⟩,(R u114 Z2596 114),Z3716⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4766 u20 20) u84 84),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1070 u69 69),Z5432,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z6852,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u65 Z421 65),Z4949,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R (R Z5654 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2189,Z7221,Z2189,Z2189⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u80 Z573 80),(R (R (R (R Z5103 u20 20) u36 36) u84 84) u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1470 u61 61),Z6052,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2386 126),Z7849,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨(R u80 Z796 80),Z5242,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1734 u36 36),Z6440,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2643,Z3762⟩⟩,⟨⟨⟨Z287,Z4799,Z287,Z287⟩,⟨Z1103,Z5466,Z1103,Z1103⟩,⟨Z2024,Z6889,Z2024,Z2024⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z472,(R (R Z4993 u36 36) u100 100),Z472,Z472⟩,⟨Z1288,Z5712,Z1288,Z1288⟩,⟨Z2228,Z7291,Z2228,Z2228⟩,Z3318⟩,⟨⟨(R Z620 u5 5),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u62 Z1516 62),Z6128,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u63 (R u45 Z2417 45) 63),Z3591⟩,⟨⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1790 u3 3) u36 36),Z6520,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,Z2662,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z908 114),Z5350,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6664,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u53 Z2735 53)⟩,⟨⟨(R u71 Z322 71),Z4869,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5537,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6990,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨Z503,(R (R Z5063 u20 20) u84 84),Z503,Z503⟩,⟨Z1385,Z5866,Z1385,Z1385⟩,⟨Z2255,Z7683,Z2255,Z2255⟩,Z3385⟩,⟨⟨(R u80 Z691 80),(R (R Z5184 u20 20) u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1602 u127 127),Z6244,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u80 Z2495 80),Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4751 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5401,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1963,Z6730,Z1963,Z1963⟩,(R u53 Z2828 53)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4926,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1207 u20 20),Z5605,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2167,Z7156,Z2167,Z2167⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z544 u67 67),(R (R Z5086 u20 20) u84 84),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1407 28),Z6004,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2290 u100 100),Z7820,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3458⟩,⟨⟨(R u71 Z745 71),Z5212,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z6376,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R (R u114 Z2610 114) u122 122),Z3729⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z4773,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5438,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),Z6869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2888⟩,⟨⟨(R u65 Z428 65),Z4963,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5665 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z7258,Z2200,Z2200⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u80 Z579 80),(R (R Z5110 u20 20) u84 84),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1487,Z6072,Z1487,Z1487⟩,(R u126 Z2393 126),Z3534⟩,⟨⟨(R u80 Z800 80),(R (R Z5248 u36 36) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u114 Z1744 114),Z6464,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2647,Z3795⟩⟩,⟨⟨⟨Z292,Z4811,Z292,Z292⟩,⟨(R Z1123 u94 94),Z5479,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u36 36),Z6894,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨Z479,Z5014,Z479,Z479⟩,⟨Z1313,Z5744,Z1313,Z1313⟩,⟨Z2234,Z7393,Z2234,Z2234⟩,Z3323⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1553,Z6152,Z1553,Z1553⟩,(R Z2449 u109 109),Z3596⟩,⟨⟨(R u65 Z843 65),Z5304,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z6576,Z1805,Z1805⟩,Z2666,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3881,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z917,(R (R Z5356 u36 36) u100 100),Z917,Z917⟩,⟨Z1928,Z6684,Z1928,Z1928⟩,(R (R u53 Z2743 53) u61 61)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4907 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u71 Z1167 71),Z5567,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z7031,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3018⟩,⟨⟨(R Z518 u3 3),(R (R Z5070 u20 20) u84 84),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1389 u92 92),Z5930,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2267 u36 36),Z7728,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3412⟩,⟨⟨Z705,Z5195,Z705,Z705⟩,⟨Z1606,Z6264,Z1606,Z1606⟩,(R u57 (R u53 Z2518 53) 57),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4755 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u53 Z1032 53),Z5418,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1974 u118 118),Z6746,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u63 Z2842 63)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4935,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1217,Z5615,Z1217,Z1217⟩,⟨Z2175,Z7163,Z2175,Z2175⟩,(R u121 Z3060 121)⟩,⟨⟨(R u28 Z549 28),(R (R Z5091 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z6020,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R Z2294 u100 100),Z7834,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3500⟩,⟨⟨(R u71 Z751 71),Z5224,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6404,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2619,Z3737⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z4785,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1079,(R (R Z5444 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6879,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2910⟩,⟨⟨Z440,Z4970,Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R Z5677 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z7264,Z2212,Z2212⟩,(R u126 Z3198 126)⟩,⟨⟨Z587,(R (R Z5116 u20 20) u84 84),Z587,Z587⟩,⟨(R Z1498 u94 94),Z6088,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u45 Z2402 45),Z3550⟩,⟨⟨(R u80 Z804 80),(R (R Z5256 u36 36) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u114 Z1757 114),Z6480,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2652,Z3803⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4829,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5512,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2059,Z6898,Z2059,Z2059⟩,(R u57 Z2947 57)⟩,⟨⟨Z483,Z5022,Z483,Z483⟩,⟨(R (R Z1339 u94 94) u122 122),Z5758,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2238,Z7535,Z2238,Z2238⟩,Z3337⟩,⟨⟨Z652,(R (R Z5141 u20 20) u84 84),Z652,Z652⟩,⟨(R u63 Z1563 63),Z6180,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R Z2453 u109 109) u127 127),Z3611⟩,⟨⟨(R u65 Z851 65),(R (R Z5328 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6592,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R (R Z2691 u20 20) u36 36),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5337,Z864,Z864⟩,⟨(R u53 (R u45 Z1879 45) 53),Z6628,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u114 Z2703 114)⟩,⟨⟨(R u7 Z306 7),(R (R Z4842 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5521 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u100 100),Z6906,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z488,Z5054,Z488,Z488⟩,⟨(R u28 Z1349 28),Z5781,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2243,Z7601,Z2243,Z2243⟩,Z3357⟩,⟨⟨(R u80 Z679 80),(R (R Z5150 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1580,Z6208,Z1580,Z1580⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u3 3),Z5368,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1951,Z6713,Z1951,Z1951⟩,(R u62 (R u53 Z2781 53) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z4914 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5588 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u46 46),Z7114,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z529,(R (R (R (R Z5076 u20 20) u36 36) u84 84) u100 100),Z529,Z529⟩,⟨(R u28 Z1395 28),Z5968,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2275,Z7779,Z2275,Z2275⟩,Z3428⟩,⟨⟨(R u7 Z723 7),Z5203,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6284,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u121 Z2548 121),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4761 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z5428,Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6794,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2874 u117 117)⟩,⟨⟨(R u1 Z398 1),Z4942,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),Z5644,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2186 u122 122),Z7179,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨Z561,(R (R Z5099 u20 20) u84 84),Z561,Z561⟩,⟨Z1459,Z6036,Z1459,Z1459⟩,⟨(R (R (R u45 Z2318 45) u46 46) u61 61),Z7844,(R (R (R u45 Z2318 45) u46 46) u61 61),(R (R (R u45 Z2318 45) u46 46) u61 61)⟩,Z3517⟩,⟨⟨(R u80 Z791 80),(R (R Z5235 u36 36) u100 100),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u65 Z1704 65),Z6428,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,Z3758⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4792,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1098,Z5455,Z1098,Z1098⟩,⟨(R u71 Z2021 71),Z6885,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z461,Z4981,Z461,Z461⟩,⟨(R u121 Z1277 121),(R (R Z5699 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z7287,Z2223,Z2223⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u45 Z609 45),(R (R Z5124 u20 20) u84 84),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u62 Z1510 62),Z6116,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u63 Z2411 63),Z3585⟩,⟨⟨(R u80 Z809 80),Z5266,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6508,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2659,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3874,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u114 Z897 114),Z5342,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6652,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u53 Z2723 53)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4856,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5529 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),Z6955,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z492,(R (R Z5060 u20 20) u84 84),Z492,Z492⟩,⟨Z1379,Z5800,Z1379,Z1379⟩,⟨Z2249,Z7639,Z2249,Z2249⟩,Z3375⟩,⟨⟨Z685,(R (R Z5163 u20 20) u84 84),Z685,Z685⟩,⟨Z1585,Z6224,Z1585,Z1585⟩,(R u80 Z2487 80),Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4740,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5380,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1957,Z6723,Z1957,Z1957⟩,Z2825⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4923,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1204 u20 20),Z5598,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2163,Z7147,Z2163,Z2163⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z540 u67 67),(R (R Z5081 u20 20) u84 84),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u28 Z1401 28),Z5988,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2284,Z7813,Z2284,Z2284⟩,Z3447⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5209,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),Z6356,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u114 Z2602 114),Z3718⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z4768,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5433,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2878⟩,⟨⟨(R u65 Z422 65),Z4950,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u84 84),(R (R Z5656 u36 36) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2194,Z7223,Z2194,Z2194⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z574,(R (R Z5104 u20 20) u84 84),Z574,Z574⟩,⟨(R Z1472 u61 61),Z6056,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),Z7850,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R u80 Z797 80),Z5244,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6448,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2644,Z3763⟩⟩,⟨⟨⟨Z289,(R (R Z4801 u36 36) u100 100),Z289,Z289⟩,⟨Z1105,Z5468,Z1105,Z1105⟩,⟨Z2030,Z6890,Z2030,Z2030⟩,(R u57 Z2933 57)⟩,⟨⟨Z473,(R (R Z4995 u36 36) u100 100),Z473,Z473⟩,⟨(R u28 Z1291 28),Z5714,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z7323,Z2230,Z2230⟩,Z3319⟩,⟨⟨Z628,(R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100),Z628,Z628⟩,⟨(R u62 Z1518 62),Z6136,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2432,Z3593⟩,⟨⟨(R u1 Z817 1),Z5278,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1791 u3 3),Z6524,(R Z1791 u3 3),(R Z1791 u3 3)⟩,Z2663,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),(R (R Z5352 u36 36) u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6672,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u53 Z2738 53)⟩,⟨⟨(R u71 Z330 71),(R (R Z4904 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5544,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z7005,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z514 u3 3),(R (R Z5064 u20 20) u84 84),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1386,Z5890,Z1386,Z1386⟩,⟨Z2258,Z7686,Z2258,Z2258⟩,Z3386⟩,⟨⟨(R u80 Z693 80),(R (R Z5185 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1603 u127 127),Z6248,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u80 Z2498 80),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4752 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u67 67),Z5409,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1968,Z6731,Z1968,Z1968⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z366 71),Z4927,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1208 u20 20),Z5608,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2169,Z7158,Z2169,Z2169⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z545 u67 67),(R (R Z5088 u20 20) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u28 Z1410 28),Z6008,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2291,Z7827,Z2291,Z2291⟩,Z3488⟩,⟨⟨(R u71 Z746 71),Z5219,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6380,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3732⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4774,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1076,Z5440,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6874,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2897⟩,⟨⟨(R u65 Z430 65),Z4964,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R (R Z5669 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z7259,Z2206,Z2206⟩,(R u62 Z3190 62)⟩,⟨⟨Z581,(R (R Z5112 u20 20) u84 84),Z581,Z581⟩,⟨(R Z1495 u94 94),Z6076,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2394 126),Z3545⟩,⟨⟨(R u80 Z801 80),(R (R Z5249 u36 36) u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u114 Z1746 114),Z6468,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2648,Z3799⟩⟩,⟨⟨⟨Z293,(R (R Z4814 u36 36) u100 100),Z293,Z293⟩,⟨(R (R Z1124 u94 94) u118 118),Z5491,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2053 u36 36),Z6895,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2940 57)⟩,⟨⟨Z480,Z5016,Z480,Z480⟩,⟨Z1322,Z5745,Z1322,Z1322⟩,⟨Z2235,Z7396,Z2235,Z2235⟩,Z3326⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1556,Z6160,Z1556,Z1556⟩,(R (R Z2450 u109 109) u127 127),Z3608⟩,⟨⟨(R u65 Z845 65),Z5313,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z6580,Z1808,Z1808⟩,Z2671,Z3839⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z5358 u36 36) u100 100),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1931,Z6688,Z1931,Z1931⟩,(R (R u53 Z2744 53) u61 61)⟩,⟨⟨Z334,(R (R Z4908 u20 20) u84 84),Z334,Z334⟩,⟨(R u71 Z1169 71),Z5570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z7032,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z519 u3 3),(R (R Z5071 u20 20) u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1390 u92 92),Z5942,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2269,Z7729,Z2269,Z2269⟩,Z3413⟩,⟨⟨(R u7 Z716 7),(R (R Z5196 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1607 28),Z6268,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u121 (R u114 Z2535 114) 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,(R (R Z5419 u36 36) u100 100),Z1034,Z1034⟩,⟨(R Z1975 u118 118),Z6759,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2857⟩,⟨⟨(R u71 Z370 71),Z4938,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z5618,Z1222,Z1222⟩,⟨Z2177,Z7165,Z2177,Z2177⟩,(R Z3069 u127 127)⟩,⟨⟨(R u28 Z554 28),(R (R Z5092 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1447,Z6024,Z1447,Z1447⟩,⟨(R u45 Z2306 45),Z7837,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3501⟩,⟨⟨(R u80 Z785 80),Z5225,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1698 65),Z6408,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2620,Z3738⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R (R Z4787 u36 36) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1082,(R (R Z5445 u36 36) u100 100),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z6880,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2911⟩,⟨⟨Z452,Z4972,Z452,Z452⟩,⟨(R u121 Z1270 121),(R (R Z5678 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z7266,Z2217,Z2217⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,⟨⟨(R u80 Z590 80),(R (R Z5117 u20 20) u84 84),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1499,Z6092,Z1499,Z1499⟩,(R u63 (R u45 Z2404 45) 63),Z3551⟩,⟨⟨(R u80 Z805 80),Z5258,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u114 Z1758 114),Z6484,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2655,Z3805⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4836,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,Z5514,Z1129,Z1129⟩,⟨Z2064,Z6899,Z2064,Z2064⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z484,Z5037,Z484,Z484⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5759,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2239,Z7557,Z2239,Z2239⟩,Z3351⟩,⟨⟨Z657,(R (R Z5143 u20 20) u84 84),Z657,Z657⟩,⟨(R u63 Z1566 63),Z6184,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2454,Z3613⟩,⟨⟨(R u65 Z853 65),Z5329,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u67 67) u100 100),Z6596,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R (R (R Z2692 u20 20) u36 36) u50 50),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z5338,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6632,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R (R Z2717 u84 84) u100 100)⟩,⟨⟨(R u7 Z314 7),(R (R Z4844 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5522 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z6909,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2958 121)⟩,⟨⟨Z489,(R (R Z5057 u20 20) u84 84),Z489,Z489⟩,⟨Z1352,Z5786,Z1352,Z1352⟩,⟨Z2245,Z7602,Z2245,Z2245⟩,Z3359⟩,⟨⟨(R u80 Z680 80),(R (R Z5154 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1581,Z6212,Z1581,Z1581⟩,Z2481,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4734,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z5375,Z954,Z954⟩,⟨Z1952,Z6717,Z1952,Z1952⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z341 7),(R (R Z4918 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5589 u36 36) u100 100),Z1182,Z1182⟩,⟨(R Z2159 u46 46),Z7124,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z531,(R (R Z5077 u20 20) u84 84),Z531,Z531⟩,⟨(R u28 Z1397 28),Z5976,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2278,Z7791,Z2278,Z2278⟩,Z3430⟩,⟨⟨(R u7 Z725 7),Z5205,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1640 80),Z6288,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u114 Z2589 114),Z3713⟩⟩,⟨⟨⟨Z87,(R (R Z4763 u20 20) u84 84),Z87,Z87⟩,⟨Z1054,Z5429,Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z6795,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u65 Z415 65),Z4945,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),Z5645,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2187 u122 122),Z7203,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3105⟩,⟨⟨(R u28 Z562 28),(R (R Z5100 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1461,Z6040,Z1461,Z1461⟩,⟨(R (R (R u45 Z2319 45) u46 46) u61 61),Z7845,(R (R (R u45 Z2319 45) u46 46) u61 61),(R (R (R u45 Z2319 45) u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u80 Z794 80),Z5236,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1706,Z6432,Z1706,Z1706⟩,Z2635,Z3759⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4796,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1101,Z5459,Z1101,Z1101⟩,⟨(R u71 Z2022 71),Z6887,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z469,Z4989,Z469,Z469⟩,⟨(R u121 Z1279 121),(R (R Z5700 u36 36) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z7288,Z2224,Z2224⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u45 Z615 45),(R (R Z5125 u20 20) u84 84),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u62 Z1513 62),Z6120,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u63 (R u45 Z2413 45) 63),Z3586⟩,⟨⟨(R u80 Z810 80),Z5272,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6512,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,Z2660,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z899 114),Z5343,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6656,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u71 Z320 71),Z4865,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5530 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6978,Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨Z493,(R (R (R (R Z5061 u20 20) u36 36) u84 84) u100 100),Z493,Z493⟩,⟨Z1381,Z5844,Z1381,Z1381⟩,⟨Z2252,Z7656,Z2252,Z2252⟩,Z3382⟩,⟨⟨Z687,(R (R Z5175 u20 20) u84 84),Z687,Z687⟩,⟨Z1600,Z6232,Z1600,Z1600⟩,(R u80 Z2489 80),Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4748,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5383,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1959,Z6725,Z1959,Z1959⟩,(R u53 Z2826 53)⟩,⟨⟨(R u71 Z363 71),Z4924,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z5601,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2164,Z7148,Z2164,Z2164⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z541 u67 67),(R (R Z5083 u20 20) u84 84),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u28 Z1404 28),Z5996,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2287,Z7817,Z2287,Z2287⟩,Z3454⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5210 u36 36) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1672 1),Z6360,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),Z3719⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z4769,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5434,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2884⟩,⟨⟨(R u65 Z424 65),Z4952,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1234 u84 84),(R (R Z5661 u36 36) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2196,Z7226,Z2196,Z2196⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z576,(R (R Z5106 u20 20) u84 84),Z576,Z576⟩,⟨Z1484,Z6060,Z1484,Z1484⟩,⟨(R u126 Z2390 126),Z7851,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3527⟩,⟨⟨(R u80 Z798 80),Z5245,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6452,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,Z2645,Z3786⟩⟩,⟨⟨⟨Z290,Z4802,Z290,Z290⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,(R u57 Z2935 57)⟩,⟨⟨Z476,(R (R Z4999 u36 36) u100 100),Z476,Z476⟩,⟨(R u28 Z1300 28),Z5715,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2232,Z7367,Z2232,Z2232⟩,Z3321⟩,⟨⟨Z631,(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100),Z631,Z631⟩,⟨(R u62 Z1519 62),Z6144,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2434,Z3594⟩,⟨⟨(R u1 Z823 1),Z5283,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,Z6528,Z1802,Z1802⟩,Z2664,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z910 114),(R (R Z5353 u36 36) u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1924,Z6677,Z1924,Z1924⟩,(R (R u53 Z2740 53) u61 61)⟩,⟨⟨(R u71 Z331 71),(R (R Z4905 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5546,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z7027,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z515 u3 3),(R (R Z5066 u20 20) u84 84),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1387,Z5906,Z1387,Z1387⟩,⟨Z2261,Z7723,Z2261,Z2261⟩,Z3388⟩,⟨⟨Z696,(R (R Z5190 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1604 u127 127),Z6252,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2501 u128 128),Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4753 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R Z1971 u118 118),Z6743,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u63 (R u53 Z2836 53) 63)⟩,⟨⟨(R u71 Z367 71),Z4932,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,Z5610,Z1210,Z1210⟩,⟨Z2171,Z7159,Z2171,Z2171⟩,(R u121 Z3058 121)⟩,⟨⟨Z546,(R (R Z5089 u20 20) u84 84),Z546,Z546⟩,⟨(R u28 Z1413 28),Z6012,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2292 u100 100),Z7828,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3489⟩,⟨⟨(R u71 Z748 71),Z5222,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6392,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3733⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4781,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1077,Z5441,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6877,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u65 Z431 65),Z4966,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5670 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z7261,Z2207,Z2207⟩,(R u62 Z3192 62)⟩,⟨⟨(R u80 Z583 80),(R (R Z5113 u20 20) u84 84),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1496 u94 94),Z6080,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2396 u109 109),Z3546⟩,⟨⟨(R u80 Z802 80),(R (R Z5251 u36 36) u100 100),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u114 Z1755 114),Z6472,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2649,Z3800⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4826 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5509 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2054,Z6896,Z2054,Z2054⟩,(R u57 Z2941 57)⟩,⟨⟨Z481,Z5018,Z481,Z481⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5750,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2236,Z7508,Z2236,Z2236⟩,Z3328⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5138 u20 20) u84 84),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u63 Z1557 63),Z6168,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2451 u109 109) u127 127),Z3609⟩,⟨⟨(R u65 Z847 65),(R (R Z5315 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u67 67) u100 100),Z6584,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R (R (R Z2689 u20 20) u36 36) u50 50),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5360 u36 36) u100 100),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1937,Z6692,Z1937,Z1937⟩,(R (R u53 Z2745 53) u61 61)⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4909 u20 20) u36 36) u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5578,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z7036,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z522,(R (R Z5073 u20 20) u84 84),Z522,Z522⟩,⟨(R Z1391 u92 92),Z5956,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2271,Z7731,Z2271,Z2271⟩,Z3422⟩,⟨⟨(R u7 Z719 7),Z5197,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1608,Z6272,Z1608,Z1608⟩,(R u121 (R u114 Z2541 114) 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4757 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u53 Z1038 53),Z5420,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u118 118),Z6760,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2858⟩,⟨⟨Z387,Z4939,Z387,Z387⟩,⟨Z1223,Z5623,Z1223,Z1223⟩,⟨Z2180,Z7166,Z2180,Z2180⟩,Z3071⟩,⟨⟨Z555,(R (R Z5093 u20 20) u84 84),Z555,Z555⟩,⟨Z1449,Z6028,Z1449,Z1449⟩,⟨(R u45 Z2310 45),Z7838,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3503⟩,⟨⟨(R u80 Z787 80),Z5228,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1700 65),Z6416,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,Z3739⟩⟩,⟨⟨⟨Z247,Z4788,Z247,Z247⟩,⟨Z1083,(R (R Z5447 u36 36) u100 100),Z1083,Z1083⟩,⟨(R u71 Z2016 71),Z6882,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2914⟩,⟨⟨Z453,Z4974,Z453,Z453⟩,⟨(R u121 Z1271 121),(R (R Z5688 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z7267,Z2219,Z2219⟩,(R u63 Z3229 63)⟩,⟨⟨(R Z596 u92 92),(R (R Z5118 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1504 62),Z6100,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u45 Z2405 45),Z3570⟩,⟨⟨(R u80 Z806 80),Z5261,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1760 u100 100),Z6492,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2656,Z3806⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4838 u36 36) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),Z5516,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,Z6900,Z2070,Z2070⟩,(R u121 Z2954 121)⟩,⟨⟨Z485,Z5040,Z485,Z485⟩,⟨Z1341,Z5771,Z1341,Z1341⟩,⟨Z2240,Z7562,Z2240,Z2240⟩,Z3352⟩,⟨⟨Z658,(R (R Z5145 u20 20) u84 84),Z658,Z658⟩,⟨(R u63 Z1569 63),Z6188,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2459,Z3619⟩,⟨⟨(R u65 Z854 65),Z5330,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u67 67),Z6600,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u114 Z2693 114),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40288 ok40288)
