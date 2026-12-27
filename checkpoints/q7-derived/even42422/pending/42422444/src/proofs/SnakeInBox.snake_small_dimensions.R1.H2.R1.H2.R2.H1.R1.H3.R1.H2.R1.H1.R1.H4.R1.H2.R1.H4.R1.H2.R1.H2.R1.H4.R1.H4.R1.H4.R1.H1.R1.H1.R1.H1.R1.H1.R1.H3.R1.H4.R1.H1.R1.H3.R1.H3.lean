import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s36746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567060045864) (lf 693635709294297108) (lf 90117)) (node (lf 2617548835) (lf 119852807651368) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 125351037239368) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371))) (node (node (lf 9740205138888510980100) (lf 1105972) (lf 855766396733571094) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1117021358502264872) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 9150621013826612281444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 5903588682303826657288) (lf 3178761) (lf 3178761))) (node (node (lf 10182981046450943836164) (lf 128652189450326) (lf 101165807517728) (lf 10182981046450943836164)) (node (lf 837769598262853778) (lf 1026926274868150324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810651) (lf 1130507969470382092) (lf 1810651) (lf 1810651)) (node (lf 3424565) (lf 7305649318299359805448) (lf 3424565) (lf 3424565))) (node (node (lf 8043492070650799079562) (lf 10469408796) (lf 8191210143922015158310) (lf 8043492070650799079562)) (node (lf 34638576148511) (lf 119858981978166) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108016365720617126) (lf 1130494776270176282) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424613) (lf 8191020978444014092300) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204357) (lf 9060483112) (lf 8781397857995132813332) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 954865381221548072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 1117009263874195540) (lf 5973286983) (lf 5973286983)) (node (lf 8121147447) (lf 138001058758704) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 12214951990) (lf 8191327228716233981974) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470487) (lf 1130484879457419272) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326223) (lf 6124985639985762959368) (lf 3326223) (lf 3326223))) (node (node (lf 12282159251) (lf 126452897726560) (lf 8781559994178788212768) (lf 12282159251)) (node (lf 101717107957911) (lf 14227767348) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690051105) (lf 1130491477332590612) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375425) (lf 909801896485928968) (lf 3375425) (lf 3375425))) (node (node (lf 88521223397517) (lf 1035913683047874588) (lf 111063023042602) (lf 88521223397517)) (node (lf 1581121) (lf 1053944574500208698) (lf 1581121) (lf 1581121)) (node (lf 59930565173291) (lf 1103472079396962336) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506547) (lf 720652909012058124) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 837764092583575559) (lf 8781541973183208931348) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 6443040808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772377291) (lf 136353669906516) (lf 15772377291) (lf 15772377291)) (node (lf 2056315) (lf 134705074077790) (lf 2056315) (lf 2056315))) (node (node (lf 81605370723245044590002182) (lf 12482723851) (lf 828753601236353050) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 11543314476) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1130500272620437512) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326235) (lf 7010438362724686807048) (lf 3326235) (lf 3326235))) (node (node (lf 14563942549) (lf 15436177510) (lf 7010555471708161441828) (lf 14563942549)) (node (lf 12953526455) (lf 1053967664244621364) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 1130534358286712852) (lf 15504007363) (lf 15504007363)) (node (lf 3162443) (lf 7231979435594699227144) (lf 3162443) (lf 3162443))) (node (node (lf 2214846491) (lf 10469687324) (lf 891817192172601406) (lf 2214846491)) (node (lf 869299194305118368) (lf 128655343566906) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1957999) (lf 1103500666699710496) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 7010510422517748121612) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 100064618266676) (lf 7969714098252183502870) (lf 13221666949)) (node (lf 3288670247) (lf 125351037157416) (lf 3288670247) (lf 3288670247)) (node (lf 7449731143) (lf 1117012562409160794) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 1130525565414785092) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 116557292945492) (lf 7453376403172240179226) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 1026915279752134700) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 1130534357481406472) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162411) (lf 8191047997842755108872) (lf 3162411) (lf 3162411))) (node (node (lf 50029725442067) (lf 1053928081825529884) (lf 999890383049932838) (lf 50029725442067)) (node (lf 9224227824150620029082) (lf 864791188845625398) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913024039) (lf 1103489670912180246) (lf 6913024039) (lf 6913024039)) (node (lf 3277145) (lf 8191264170624869285896) (lf 3277145) (lf 3277145))) (node (node (lf 14966579355) (lf 136349911810076) (lf 7969885257028256448574) (lf 14966579355)) (node (lf 14161633475) (lf 126456722931776) (lf 14161633475) (lf 14161633475)) (node (lf 1007667) (lf 1103492970386636836) (lf 1007667) (lf 1007667)) (node (lf 85770967367708) (lf 7969849200743446724620) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 155655) (lf 9328558120) (lf 720657307058569236) (lf 155655)) (node (lf 12013838499) (lf 136347495333928) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 786504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224480056518695862450) (lf 16443179050) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9195012228) (lf 954863185621057590) (lf 7305703369191469744150) (lf 9195012228)) (node (lf 59926403964965) (lf 864785690750517292) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530437) (lf 128658296356966) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 6493884492663606050824) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 1138774) (lf 999887084515049504) (lf 10537312389)) (node (lf 1387172460461588500) (lf 116553870278708) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810589) (lf 1103490769752735756) (lf 1810589) (lf 1810589)) (node (lf 3359031) (lf 828753600028393480) (lf 3359031) (lf 3359031))) (node (node (lf 1286173) (lf 100066027552796) (lf 7969885243834116915238) (lf 1286173)) (node (lf 11732412989545260630046) (lf 12214599734) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6913040425) (lf 134702523695130) (lf 6913040425) (lf 6913040425)) (node (lf 3457387) (lf 6051207673089068548108) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204359) (lf 126452897726504) (lf 7969786154746709934100) (lf 1204359)) (node (lf 125355869642914) (lf 1053944574500093992) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 1026937269984690260) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130791) (lf 1130514568956166192) (lf 16712130791) (lf 16712130791))) (node (node (lf 11610988677) (lf 102263641784378) (lf 720660605593452570) (lf 11610988677)) (node (lf 96768634421388) (lf 8412553061706957799468) (lf 96768634421388) (lf 96768634421388)) (node (lf 65427317907479) (lf 1130488177992351752) (lf 65427317907479) (lf 65427317907479)) (node (lf 3277077) (lf 7305577260705321746440) (lf 3277077) (lf 3277077))) (node (node (lf 10805764245) (lf 786443) (lf 6494001601647080685604) (lf 10805764245)) (node (lf 101717107859607) (lf 136347495612468) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348640) (lf 1130494775867523092) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506497) (lf 7010555456314998652936) (lf 3506497) (lf 3506497))) (node (node (lf 103914386186381) (lf 954848888681562140) (lf 972886377069330474) (lf 103914386186381)) (node (lf 175926223028256) (lf 981886979388653626) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 134700912164896) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 7453205258689818394636) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 954857688331354156) (lf 5903651740395191353366) (lf 2483134469)) (node (lf 100617059360931) (lf 136347495497768) (lf 100617059360931) (lf 100617059360931)) (node (lf 1810635) (lf 126450683084886) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1130511271360757822) (lf 2056427) (lf 2056427))) (node (node (lf 1433735) (lf 1116998270033264704) (lf 8191102050933888303130) (lf 1433735)) (node (lf 12819243183) (lf 8486457131592242069548) (lf 12819243183) (lf 12819243183)) (node (lf 16711885013) (lf 1103489669972656136) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 7969669054559328321544) (lf 3522845) (lf 3522845))) (node (node (lf 12416458889) (lf 15704612970) (lf 891813892295540772) (lf 12416458889)) (node (lf 136352328261814) (lf 1117021358502264884) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1130491477466808342) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 8191210127429340741640) (lf 3293515) (lf 3293515))) (node (node (lf 2080595991) (lf 119857237147676) (lf 891820490707484740) (lf 2080595991)) (node (lf 4765294659) (lf 12885491776) (lf 4765294659) (lf 4765294659)) (node (lf 1648378493358686254) (lf 1130494776941264932) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 85771235426332) (lf 101164465340428) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 73735) (lf 116553870114827) (lf 828752501456273430) (lf 73735)) (node (lf 2751766537) (lf 125351037239336) (lf 2751766537) (lf 2751766537)) (node (lf 6107603027) (lf 8634112174264247173210) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 1103500669249847366) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 116557561462868) (lf 6125057710773940551712) (lf 10403094675)) (node (lf 12953460909) (lf 9150611975841031946284) (lf 12953460909) (lf 12953460909)) (node (lf 9224371956933029675162) (lf 1130484879725854732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 6493974564656153624584) (lf 3309867) (lf 3309867))) (node (node (lf 85231410240267290920763402) (lf 774704902646890524) (lf 7969786164642314584102) (lf 85231410240267290920763402)) (node (lf 12953559227) (lf 8486367065097252634678) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 1103492969447112726) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 5682263784414951669772) (lf 3440987) (lf 3440987))) (node (node (lf 8191210140627843104918) (lf 954857684640038952) (lf 8781560010671462629438) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 116554675683400) (lf 55531042054213) (lf 55531042054213)) (node (lf 111830139851395718072385586) (lf 1103512761596231716) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85771235885084) (lf 7969885229540465754124) (lf 85771235885084) (lf 85771235885084))))) (node (node (node (node (lf 286731) (lf 102263909990440) (lf 828752501322055700) (lf 286731)) (node (lf 1017911383462019235) (lf 954863182198259752) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217821735768159698950) (lf 1053968763756265544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958549) (lf 138001863180330) (lf 958549) (lf 958549))) (node (node (lf 352267) (lf 100062001020939) (lf 7969849206241004863510) (lf 352267)) (node (lf 59926672416781) (lf 1053936877918650412) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406036) (lf 137999045009434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 7305541231908302716936) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 1035947770391609434) (lf 855785095008075808) (lf 954848892909928580)) (node (lf 30239992635415) (lf 126450682888244) (lf 30239992635415) (lf 30239992635415)) (node (lf 105784551419033653416149022) (lf 1103500665357533196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 7453232278088559411208) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 9150422815860589019164) (lf 8191264187117543702566) (lf 18143888187405)) (node (lf 105015911309487) (lf 128655075131446) (lf 105015911309487) (lf 105015911309487)) (node (lf 8121000009) (lf 1103489671180615706) (lf 8121000009) (lf 8121000009)) (node (lf 3244399) (lf 6051225687487578062860) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335435) (lf 136348770959400) (lf 7305766418486741418004) (lf 1335435)) (node (lf 125355869642884) (lf 105558888153128) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 8486529211176512684116) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 134702926594110) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 102263910301754) (lf 6125057707475405668378) (lf 253969)) (node (lf 1433647) (lf 864785691287486508) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 1130491476527284232) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 8781316786604770230280) (lf 3277079) (lf 3277079))) (node (node (lf 10805764233) (lf 1117018060974129252) (lf 7453232293481722200100) (lf 10805764233)) (node (lf 105015642841239) (lf 1117012562409111604) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 134702523645972) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 7969786148149640167432) (lf 3195205) (lf 3195205))) (node (node (lf 121506572181645) (lf 8486457122796149047324) (lf 7969849220534656024624) (lf 121506572181645)) (node (lf 106115691421857) (lf 8634058113476532584506) (lf 106115691421857) (lf 106115691421857)) (node (lf 109412288167125515646877738) (lf 138001058627616) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3219847) (lf 6493992581253686394892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 981879286095626284) (lf 828747003898052630) (lf 9463472261)) (node (lf 1035923583015338118) (lf 116554675683368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810629) (lf 1117018059967332438) (lf 1810629) (lf 1810629)) (node (lf 893021) (lf 1130522266477199422) (lf 893021) (lf 893021))) (node (node (lf 2214731789) (lf 9060483144) (lf 891797393312661530) (lf 2214731789)) (node (lf 16040583343) (lf 981879282807259180) (lf 16040583343) (lf 16040583343)) (node (lf 52233044189211) (lf 1130512367248523272) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277089) (lf 6125012661583527231496) (lf 3277089) (lf 3277089))) (node (node (lf 828750302433935496) (lf 85765396955164) (lf 8191210142822503530532) (lf 828750302433935496)) (node (lf 34638576050203) (lf 837769591081353270) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778560549) (lf 1130494776001740822) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 7969876220142187741192) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 10469769244) (lf 909835988728627270) (lf 6375596055)) (node (lf 6644392003) (lf 12885606464) (lf 6644392003) (lf 6644392003)) (node (lf 131407344877742) (lf 134702523777060) (lf 131407344877742) (lf 131407344877742)) (node (lf 85771235524636) (lf 972854491231895564) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1122439) (lf 9328918580) (lf 6494001593950499291158) (lf 1122439)) (node (lf 32438747488291) (lf 786472) (lf 32438747488291) (lf 32438747488291)) (node (lf 14698586323) (lf 1053967664244621408) (lf 14698586323) (lf 14698586323)) (node (lf 3293443) (lf 1130525565817438282) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 14228185172) (lf 7010501426313609642016) (lf 12013723795)) (node (lf 3959857203) (lf 128654404042796) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 1130491476795719692) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 7453205256490795139080) (lf 3522861) (lf 3522861))) (node (node (lf 120407194837147) (lf 8633850931400998748188) (lf 891813892429758502) (lf 120407194837147)) (node (lf 12953559197) (lf 1035927976699035702) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 1130525562327777302) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277151) (lf 666609713483513868) (lf 3277151) (lf 3277151))) (node (node (lf 10625756950164884652048) (lf 1116987273641295912) (lf 8191246189211708604484) (lf 10625756950164884652048)) (node (lf 14295802051) (lf 1117009263874179144) (lf 14295802051) (lf 14295802051)) (node (lf 2007251) (lf 134702523793446) (lf 2007251) (lf 2007251)) (node (lf 1035913685262712860) (lf 8781650055176219508748) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 548899) (lf 116557561364520) (lf 828753600833699860) (lf 548899)) (node (lf 55528357437477) (lf 1035927976698888232) (lf 55528357437477) (lf 55528357437477)) (node (lf 126457193447558) (lf 16643981384) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007253) (lf 134704670638122) (lf 2007253) (lf 2007253))) (node (node (lf 1663115) (lf 1035927979182309430) (lf 7969885235038023893014) (lf 1663115)) (node (lf 11068532859376786292748) (lf 819749695013699628) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775721031) (lf 138002266234954) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 8781280757807751200776) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 14630469643) (lf 7305793446681575456800) (lf 10256777031044682629126)) (node (lf 65424633159703) (lf 116554675683380) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967062686) (lf 1130485979774369812) (lf 14967062686) (lf 14967062686)) (node (lf 3244351) (lf 792708304429465608) (lf 3244351) (lf 3244351))) (node (node (lf 10478164982626875817996) (lf 105563585773596) (lf 8781650069469870669862) (lf 10478164982626875817996)) (node (lf 864796144299327646) (lf 8633941019886220738618) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925227) (lf 1103500666297057306) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 828747003226963980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 94561490010123) (lf 7969876226739257507860) (lf 1597603)) (node (lf 56628540153895) (lf 1116998268757737512) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328519692063694858) (lf 9150621005030519259220) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905708437688) (lf 138001998348358) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 647179) (lf 1053944576446644282) (lf 7010501423015074758682) (lf 647179)) (node (lf 7449485359) (lf 105564659515436) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1103473177297993736) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 6124994647185017716744) (lf 3195163) (lf 3195163))) (node (node (lf 14563860617) (lf 1117019160485757030) (lf 855774093314965540) (lf 14563860617)) (node (lf 9076653869361651925158) (lf 128649974775860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772459235) (lf 1130514567077117972) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 891813890416492552) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939724) (lf 85768350122012) (lf 7969885249331675054128) (lf 8117414157133615939724)) (node (lf 106115557171377) (lf 8634103149472806371386) (lf 106115557171377) (lf 106115557171377)) (node (lf 137454725906634) (lf 1130511269347491872) (lf 137454725906634) (lf 137454725906634)) (node (lf 3441021) (lf 7969732107153134878732) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 1035922481355735084) (lf 6051252714582900473878) (lf 10000375941)) (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 15704342614) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 1130512371275055172) (lf 2007261) (lf 2007261))) (node (node (lf 3288604689) (lf 136348770959432) (lf 999900282681540634) (lf 3288604689)) (node (lf 35737416605737) (lf 981879283209945132) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961290) (lf 1130522262853320712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227943) (lf 7231817306008113594376) (lf 3227943) (lf 3227943))) (node (node (lf 972878685320429704) (lf 85767678656540) (lf 101166210170918) (lf 972878685320429704)) (node (lf 11585104749883086422042) (lf 8486340043499488362550) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134155788370084) (lf 134702523662358) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408215) (lf 7969885227341442498568) (lf 3408215) (lf 3408215))) (node (node (lf 12819112095) (lf 125354795368476) (lf 972888582535184458) (lf 12819112095)) (node (lf 15235326147) (lf 1116998268757999680) (lf 15235326147) (lf 15235326147)) (node (lf 974947) (lf 1103489671851704356) (lf 974947) (lf 974947)) (node (lf 837755301926486044) (lf 7969786150348663422988) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1122313) (lf 126452897726516) (lf 7453232285785140805654) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 15301640232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 15435874400) (lf 14698569875) (lf 14698569875)) (node (lf 3416479) (lf 1130534363252768862) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 9060483158) (lf 828753601639006240) (lf 1220629)) (node (lf 12282388643) (lf 12214255668) (lf 12282388643) (lf 12282388643)) (node (lf 6510321749) (lf 137998104870924) (lf 6510321749) (lf 6510321749)) (node (lf 3260721) (lf 738665108498317320) (lf 3260721) (lf 3260721))) (node (node (lf 120407194820755) (lf 85768349843484) (lf 1071957877524906022) (lf 120407194820755)) (node (lf 35738356244535) (lf 116560447045686) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 1130491477735243802) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440993) (lf 7231790286609372577804) (lf 3440993) (lf 3440993))) (node (node (lf 12953329823) (lf 105557411659816) (lf 8781560015069509140550) (lf 12953329823)) (node (lf 14295801989) (lf 136347495612488) (lf 14295801989) (lf 14295801989)) (node (lf 2023635) (lf 1103490771497566246) (lf 2023635) (lf 2023635)) (node (lf 1116978478555529244) (lf 7305586274501646270484) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 828747003763834900) (lf 155653)) (node (lf 2885984291) (lf 6442876968) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 126450683084872) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 1103512761730449446) (lf 1859795) (lf 1859795))) (node (node (lf 79791760605864921497911300) (lf 425995) (lf 891795194289405974) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 15704342568) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 126459138850916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 6051162634893771505672) (lf 3211529) (lf 3211529))) (node (node (lf 10537312403) (lf 136348502523990) (lf 855771894291709984) (lf 10537312403)) (node (lf 1387172460461703204) (lf 1035933474257109044) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853149) (lf 1103489670241091596) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 8191093033839028895752) (lf 3473717) (lf 3473717))) (node (node (lf 8043618172539944263818) (lf 6863008536317934354460) (lf 8781505954281794551846) (lf 8043618172539944263818)) (node (lf 96111964126363120197550110) (lf 1026920777310273590) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870067985174806694) (lf 134700509511706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 8781316788803793485836) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335429) (lf 9328918568) (lf 855765297221943316) (lf 1335429)) (node (lf 125905692565667) (lf 102260353220648) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 14227783764) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798679) (lf 1130507971886301232) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887652990688889487364) (lf 102259413696523) (lf 8781650060673777647638) (lf 9887652990688889487364)) (node (lf 103915728511117) (lf 7084387488397454164012) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 1103464381204840456) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 6493920521460625080328) (lf 3178773) (lf 3178773))) (node (node (lf 12282224791) (lf 128652189450336) (lf 8191327234213792120864) (lf 12282224791)) (node (lf 105015777091751) (lf 119852807929908) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 1103472078591655956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408193) (lf 972852292208640008) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638235) (lf 1053928081825792028) (lf 891817184522125354) (lf 103914654638235)) (node (lf 35738356162593) (lf 12482838586) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930564976683) (lf 1130493677161185312) (lf 59930564976683) (lf 59930564976683)) (node (lf 3252619) (lf 828750301761896460) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 837764098019508268) (lf 8191264177221939052564) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 125351037042728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768067) (lf 1053962166686400598) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007723) (lf 138003608961118) (lf 1007723) (lf 1007723))) (node (node (lf 1302667) (lf 12483387450) (lf 7010510430214329516058) (lf 1302667)) (node (lf 7449468967) (lf 8043735273822407524396) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210438565960) (lf 134702523547656) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3375389) (lf 7231799291609604079624) (lf 3375389) (lf 3375389))) (node (node (lf 12416360585) (lf 1117021359777448042) (lf 7305703376888051138596) (lf 12416360585)) (node (lf 136902151184567) (lf 1117018059967332404) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 1103466581167652886) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 7305766411889671651336) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 981870487116922908) (lf 909831590682116158) (lf 2214846487)) (node (lf 869299194305052832) (lf 136351925076026) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61030076833871) (lf 1130525562998865952) (lf 61030076833871) (lf 61030076833871)) (node (lf 85771235328007) (lf 7305658327697637818380) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 13221798021) (lf 100064886702132) (lf 6125057705276382412822) (lf 13221798021)) (node (lf 2751782921) (lf 704552) (lf 2751782921) (lf 2751782921)) (node (lf 7449862223) (lf 14630518874) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 1103512763743715396) (lf 3187075) (lf 3187075))) (node (node (lf 5570224147) (lf 116554004594699) (lf 7969885237237047148570) (lf 5570224147)) (node (lf 11215908654132681310224) (lf 1116987273641721900) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 666609718516678668) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195179) (lf 6051252706886319079432) (lf 3195179) (lf 3195179))) (node (node (lf 50031738724379) (lf 1116978477548240924) (lf 828759099599880230) (lf 50031738724379)) (node (lf 1126004373065261210) (lf 7822284278442500816950) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 7449927751) (lf 1130511268676403222) (lf 7449927751) (lf 7449927751)) (node (lf 3342681) (lf 8191327221019652587528) (lf 3342681) (lf 3342681))) (node (node (lf 12819095703) (lf 837764092583575592) (lf 8191246185913173721150) (lf 12819095703)) (node (lf 15235375299) (lf 128655746220096) (lf 15235375299) (lf 15235375299)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091)) (node (lf 85767678558219) (lf 8781505939988143390732) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 286727) (lf 100064618266664) (lf 828750302298767380) (lf 286727)) (node (lf 15235063971) (lf 426024) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1035953265466703944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007157) (lf 16845832234) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 954863185889493046) (lf 8191147084731138834454) (lf 1138699)) (node (lf 59926403964941) (lf 94564442865708) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 136354877866086) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 828739306377019400) (lf 3326217) (lf 3326217))) (node (node (lf 14295474325) (lf 119856096346202) (lf 828759099197227040) (lf 14295474325)) (node (lf 1499191) (lf 5771952180) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 891789700288266252) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 7010510420318724866056) (lf 3408183) (lf 3408183))) (node (node (lf 18143888236565) (lf 837755297430192156) (lf 8191246172719034187814) (lf 18143888236565)) (node (lf 106115691405495) (lf 8486529194683838267446) (lf 106115691405495) (lf 106115691405495)) (node (lf 8121016393) (lf 138001058578458) (lf 8121016393) (lf 8121016393)) (node (lf 3539307) (lf 6493929530858903093260) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1335431) (lf 126453166161960) (lf 882806691967041556) (lf 1335431)) (node (lf 1026915284114751620) (lf 1116994970222805032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899512329) (lf 1053958868151566420) (lf 4899512329) (lf 4899512329)) (node (lf 16712130743) (lf 1130522265537675312) (lf 16712130743) (lf 16712130743))) (node (node (lf 11611119757) (lf 102260353220619) (lf 828750302701420570) (lf 11611119757)) (node (lf 103365905588364) (lf 8633913990591875072044) (lf 103365905588364) (lf 103365905588364)) (node (lf 103367511432038939215151174) (lf 720650715021967368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 7453151213295266594824) (lf 3162391) (lf 3162391))) (node (node (lf 10134659209) (lf 1138784) (lf 828753601907441700) (lf 10134659209)) (node (lf 135802102669479) (lf 704564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401323098144) (lf 134700106858516) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3522881) (lf 7231916385199915925512) (lf 3522881) (lf 3522881))) (node (node (lf 88521223348365) (lf 8043735265026314502172) (lf 999917870841004074) (lf 88521223348365)) (node (lf 175926222913568) (lf 1116994970223034426) (lf 175926222913568) (lf 175926222913568)) (node (lf 58830516477995) (lf 137999447048224) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506553) (lf 7969714092754625363980) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630618117) (lf 94563771711499) (lf 6051225692985136201750) (lf 4630618117)) (node (lf 127005875298467) (lf 589864) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663117) (lf 128649974775894) (lf 1663117) (lf 1663117)) (node (lf 2056411) (lf 1130512370872401982) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 12885426187) (lf 792718200034115610) (lf 1433759)) (node (lf 16040468655) (lf 8634031084182186917932) (lf 16040468655) (lf 16040468655)) (node (lf 16644776148) (lf 1130511267736879112) (lf 16644776148) (lf 16644776148)) (node (lf 3178785) (lf 8191029983444245594120) (lf 3178785) (lf 3178785))) (node (node (lf 14563942537) (lf 16643981323) (lf 7231979450987862016036) (lf 14563942537)) (node (lf 1531963) (lf 15704342580) (lf 1531963) (lf 1531963)) (node (lf 6778806309) (lf 1103472078725873686) (lf 6778806309) (lf 6778806309)) (node (lf 3342667) (lf 8781505937789120135176) (lf 3342667) (lf 3342667))) (node (node (lf 4228112411) (lf 1035913683048071196) (lf 909834889216999492) (lf 4228112411)) (node (lf 5033730115) (lf 8486457142587358347328) (lf 5033730115) (lf 5033730115)) (node (lf 16040943847) (lf 134701180600356) (lf 16040943847) (lf 16040943847)) (node (lf 774704900767711243) (lf 855760899175432204) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 188423) (lf 9060401204) (lf 7010501420816051503126) (lf 188423)) (node (lf 3288670217) (lf 126450683084840) (lf 3288670217) (lf 3288670217)) (node (lf 6107619411) (lf 126458467762266) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 1130525565549002822) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 1035944471588290644) (lf 738678302637850656) (lf 12013707411)) (node (lf 105564995961004) (lf 125355869110316) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224371956933029609626) (lf 1130485979237498892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326251) (lf 828750301493461000) (lf 3326251) (lf 3326251))) (node (node (lf 85232590831888008332066826) (lf 8043555121041219354652) (lf 8191147093527231856678) (lf 85232590831888008332066826)) (node (lf 12685107373) (lf 105565330604086) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 1130514567211335702) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 5903624713299868942348) (lf 3490139) (lf 3490139))) (node (node (lf 1318945) (lf 1026915279751708712) (lf 8191327250706466537534) (lf 1318945)) (node (lf 11953868501719538221060) (lf 1026937269984591944) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023669) (lf 1130534359360454692) (lf 2023669) (lf 2023669)) (node (lf 1026906486007955484) (lf 8191246158425383026700) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 548875) (lf 9060286504) (lf 7305649324896429572116) (lf 548875)) (node (lf 1351717) (lf 100061329932328) (lf 1351717) (lf 1351717)) (node (lf 13356253318) (lf 1117019159478976584) (lf 13356253318) (lf 13356253318)) (node (lf 958517) (lf 134703462531114) (lf 958517) (lf 958517))) (node (node (lf 614411) (lf 100064887046198) (lf 8191210135125922136086) (lf 614411)) (node (lf 59926403915789) (lf 1116987273641361452) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 137999850315814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 7453115184498247565320) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 1053962168901124186) (lf 891813892027105312) (lf 1237015)) (node (lf 34638307581975) (lf 136347495497780) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 1130525561656688652) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506491) (lf 7969741112153366380552) (lf 3506491) (lf 3506491))) (node (node (lf 51129505521685) (lf 102265050841116) (lf 8781559997477323096102) (lf 51129505521685)) (node (lf 105015911309471) (lf 136351656640566) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120999977) (lf 1130511268944838682) (lf 8120999977) (lf 8120999977)) (node (lf 3285391) (lf 6125012663782550487052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 1105960) (lf 7453340371076686266388) (lf 1597579)) (node (lf 1368103) (lf 981890277923356712) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 8634103163766457532500) (lf 58829979607107) (lf 58829979607107)) (node (lf 1693419988264583256) (lf 138001461477438) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 385041) (lf 1026922978950807610) (lf 738675004102967322) (lf 385041)) (node (lf 3288719403) (lf 8412580083304722071596) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103472077786349576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 5682272789415183171592) (lf 3293463) (lf 3293463))) (node (node (lf 12416458903) (lf 15301927012) (lf 8191102056431446442020) (lf 12416458903)) (node (lf 100617327796375) (lf 14630469684) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 138001058529300) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 8191147077034557440008) (lf 3260741) (lf 3260741))) (node (node (lf 6936696433977169445004) (lf 9150539909450900865052) (lf 7305793455477668479024) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 119859250413626) (lf 106115691389105) (lf 106115691389105)) (node (lf 1126030764498763978) (lf 1103486373048336416) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3375485) (lf 828752500785184780) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 94564442800139) (lf 7010456384819777716246) (lf 10000343173)) (node (lf 1035927981061849222) (lf 1026937269984591912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613965) (lf 15301640278) (lf 1613965) (lf 1613965)) (node (lf 1711434936395595868) (lf 1130525565012131902) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288473613) (lf 125353386082376) (lf 855785094605422618) (lf 3288473613)) (node (lf 1071961176731410598) (lf 1026915279752052780) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232909905995) (lf 1103492968507588616) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195173) (lf 693629112224530440) (lf 3195173) (lf 3195173))) (node (node (lf 972865490509791368) (lf 837755296490520604) (lf 7969885242734605287460) (lf 972865490509791368)) (node (lf 32439015923739) (lf 837769592020877366) (lf 32439015923739) (lf 32439015923739)) (node (lf 107598678076771388835266596) (lf 134700241076246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 8191237149027105013768) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 8486529180390187106332) (lf 972886383511928902) (lf 6375858207)) (node (lf 13356277955) (lf 8634058116775067467840) (lf 13356277955) (lf 13356277955)) (node (lf 1958065) (lf 101166076616740) (lf 1958065) (lf 1958065)) (node (lf 819740903148535836) (lf 999876089398771724) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1237127) (lf 125353386082356) (lf 828753600967917590) (lf 1237127)) (node (lf 58827831894059) (lf 1035953265466703912) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 1117018059967332448) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1130534361910591562) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 14227767307) (lf 7305649331493499338784) (lf 14161207443)) (node (lf 3557187619) (lf 136350985551916) (lf 3557187619) (lf 3557187619)) (node (lf 6510321755) (lf 1103472078054785036) (lf 6510321755) (lf 6510321755)) (node (lf 3178801) (lf 8191075019440519381000) (lf 3178801) (lf 3178801))) (node (node (lf 102814874558611) (lf 94568469331996) (lf 909828290939273254) (lf 102814874558611)) (node (lf 12684992669) (lf 1053942375476953142) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 1103512760656707606) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 11543085096) (lf 8781541999571487998020) (lf 10625756967207516225552)) (node (lf 15369543875) (lf 14227767368) (lf 15369543875) (lf 15369543875)) (node (lf 2007219) (lf 138001058676774) (lf 2007219) (lf 2007219)) (node (lf 1035913685531148316) (lf 5682272796012252938260) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401192) (lf 7010510426915794632724) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 12214255656) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964805) (lf 116554675699796) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023543) (lf 138003205521450) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 1053942377691824182) (lf 8191246163922941165590) (lf 1155085)) (node (lf 11068532857727317475340) (lf 7822239236948668891180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232775720983) (lf 1103458883646619656) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 5534689829625983565832) (lf 3244303) (lf 3244303))) (node (node (lf 10256777044239291965446) (lf 14630871130) (lf 7969885240535582031904) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 1026937269984591924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967062686) (lf 1103466581033435156) (lf 14967062686) (lf 14967062686)) (node (lf 3277119) (lf 101164196904968) (lf 3277119) (lf 3277119))) (node (node (lf 10478164980977407000588) (lf 954848888547246108) (lf 101166881308714) (lf 10478164980977407000588)) (node (lf 864796144299262110) (lf 105565599039546) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61030211084363) (lf 1130522264061280282) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359091) (lf 7010456379322219577356) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 94567328546860) (lf 7453376399873705295892) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 12885426216) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385788735498) (lf 126458065109076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1121531563521802424) (lf 134703731900490) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385055) (lf 1053944576715079738) (lf 7305649328194964455450) (lf 385055)) (node (lf 3154468903) (lf 94564443029548) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 1130494775062216712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244315) (lf 675614713715015688) (lf 3244315) (lf 3244315))) (node (node (lf 14564139159) (lf 1117019160754192486) (lf 891802890870800420) (lf 14564139159)) (node (lf 9076653869361651925142) (lf 136347495694388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 1103500665894404116) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 909828288926007304) (lf 3260743) (lf 3260743))) (node (node (lf 8117414155484147122316) (lf 1026906483659030556) (lf 8191246178216592326704) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 125356808634426) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742821) (lf 1103490771094913056) (lf 7315742821) (lf 7315742821)) (node (lf 3473789) (lf 8781388846397831544844) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 1053936880133685292) (lf 6493974572352735019030) (lf 11074117765)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 16643981398) (lf 6375989323) (lf 6375989323)) (node (lf 2007229) (lf 1103492972534120516) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1105992) (lf 7969849208440028119066) (lf 1204243)) (node (lf 35737416572945) (lf 8486484153190006341676) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584825608357357961242) (lf 1103503963624030216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260711) (lf 7305604282303086018568) (lf 3260711) (lf 3260711))) (node (node (lf 972878685320413320) (lf 85768349745180) (lf 855775192826593318) (lf 972878685320413320)) (node (lf 105016045559963) (lf 8633913996089433210934) (lf 105016045559963) (lf 105016045559963)) (node (lf 1099004218327990436) (lf 138001058545686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424599) (lf 8191246156226359771144) (lf 3424599) (lf 3424599))) (node (node (lf 14966595743) (lf 8634112140179386712092) (lf 999917876880851032) (lf 14966595743)) (node (lf 13624729795) (lf 12885688384) (lf 13624729795) (lf 13624729795)) (node (lf 974931) (lf 1130511269615927332) (lf 974931) (lf 974931)) (node (lf 85770967253020) (lf 891813890684928012) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 40134925950981) (lf 128652189450292) (lf 8191102048734865047574) (lf 40134925950981)) (node (lf 90068884532267570048622602) (lf 1053968763756265512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981901281160872082) (lf 1117021358502264928) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3449251) (lf 5460866824533992112136) (lf 3449251) (lf 3449251))) (node (node (lf 46732801122323) (lf 9328918614) (lf 7305658338692754096160) (lf 46732801122323)) (node (lf 12282388627) (lf 102259413696564) (lf 12282388627) (lf 12282388627)) (node (lf 6510321693) (lf 1130500272888872972) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 6493992579054663139336) (lf 3309873) (lf 3309873))) (node (node (lf 120409073901723) (lf 1026906483658752028) (lf 7305766428382346068006) (lf 120409073901723)) (node (lf 35738356244527) (lf 100062001283126) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365720846502) (lf 1103472078994309146) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 7305577262904345001996) (lf 3490145) (lf 3490145))) (node (node (lf 12953329821) (lf 4832264232) (lf 8191327255104513048646) (lf 12953329821)) (node (lf 15369543813) (lf 704584) (lf 15369543813) (lf 15369543813)) (node (lf 2023603) (lf 1130512369261789222) (lf 2023603) (lf 2023603)) (node (lf 1116978478823964700) (lf 8191029990041315360788) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 286725) (lf 94567328481320) (lf 7010456383720266088468) (lf 286725)) (node (lf 2886000675) (lf 126450682724392) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 128649974775880) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859763) (lf 1130534359494672422) (lf 1859763) (lf 1859763))) (node (node (lf 9740205152082650513412) (lf 837769595577647158) (lf 999881586956910614) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 16643981352) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726246480931749908) (lf 128658162139236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227913) (lf 6124949611188743929864) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 1106006) (lf 891800691847544864) (lf 14295408787)) (node (lf 1387172460461703188) (lf 1116998268757737524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810645) (lf 1130511268005314572) (lf 1810645) (lf 1810645)) (node (lf 3506485) (lf 747672307753074696) (lf 3506485) (lf 3506485))) (node (node (lf 8043618171440365453450) (lf 819740898920677404) (lf 7305793449980110340134) (lf 8043618171440365453450)) (node (lf 11732417495893935505438) (lf 1035927976699232310) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8121016421) (lf 137999044395034) (lf 8121016421) (lf 8121016421)) (node (lf 3506533) (lf 5682272791614206427148) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597573) (lf 125353386082344) (lf 972858889278406676) (lf 1597573)) (node (lf 125905692565637) (lf 981886979388424232) (lf 125905692565637) (lf 125905692565637)) (node (lf 4899528713) (lf 981901273442500692) (lf 4899528713) (lf 4899528713)) (node (lf 7986798647) (lf 1130511270421233712) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652997286160605194) (lf 954865381221548043) (lf 6051252716781923729434) (lf 9887652997286160605194)) (node (lf 103915460010125) (lf 837764093523214380) (lf 103915460010125) (lf 103915460010125)) (node (lf 65427317907527) (lf 1130485978969063432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195157) (lf 828743704423596040) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 136348502524000) (lf 8781650066171335786528) (lf 100615985488019)) (node (lf 105015777091735) (lf 125351037157428) (lf 105015777091735) (lf 105015777091735)) (node (lf 1585320401457348696) (lf 1130493676355878932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 999873890375516168) (lf 3440961) (lf 3440961))) (node (node (lf 86322065875085) (lf 1116978477548503068) (lf 909831583300042794) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 9150539925943575281722) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076801099) (lf 1103473178908606496) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408249) (lf 7010483400919983849484) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630585349) (lf 954857688062918700) (lf 8191327227616722354196) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 126450682888232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173196812426) (lf 14630469718) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007707) (lf 138004682702958) (lf 1007707) (lf 1007707))) (node (node (lf 1433739) (lf 105562176667712) (lf 7305658335394219212826) (lf 1433739)) (node (lf 7449600047) (lf 954857685445673004) (lf 7449600047) (lf 7449600047)) (node (lf 12691900403601495457864) (lf 138001058430984) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3440925) (lf 7305586267904576503816) (lf 3440925) (lf 3440925))) (node (node (lf 14563844233) (lf 15704580202) (lf 855785095276511268) (lf 14563844233)) (node (lf 16711622839) (lf 15301640244) (lf 16711622839) (lf 16711622839)) (node (lf 15772442819) (lf 1130488178931875862) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 7453340364479616499720) (lf 3244363) (lf 3244363))) (node (node (lf 4228128799) (lf 8634058096983858167836) (lf 999903583229689918) (lf 4228128799)) (node (lf 869298094524989600) (lf 1035933474257174592) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 13503516619794991923246) (lf 1130534359092019232) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060024331) (lf 8191102043237306908684) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 7231862348606289805445) (lf 9060286516) (lf 738672805079711766) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1053962166686400552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 9150612001129799385178) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 1130534361507938372) (lf 3195139) (lf 3195139))) (node (node (lf 5570256915) (lf 116557561380948) (lf 8191246166121964421146) (lf 5570256915)) (node (lf 11879702701) (lf 11543511084) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 1103463281961631756) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244331) (lf 6125039683181291503624) (lf 3244331) (lf 3244331))) (node (node (lf 50031738740763) (lf 10469310492) (lf 7010555472807673069606) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 864791189785149494) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7449927719) (lf 1103490770423824406) (lf 7449927719) (lf 7449927719)) (node (lf 3359067) (lf 8781623031379431981064) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 864785690750451752) (lf 8781541996272953114686) (lf 14966579351)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 1103500666968145956) (lf 811059) (lf 811059)) (node (lf 981870489734168604) (lf 7305793435686459179020) (lf 981870489734168604) (lf 981870489734168604))))) (node (node (node (node (lf 548871) (lf 100064886702120) (lf 7010483405318030360596) (lf 548871)) (node (lf 12013854883) (lf 837769590141796392) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1117018059967332424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 991349) (lf 138001460477994) (lf 991349) (lf 991349))) (node (node (lf 106507) (lf 100064886964278) (lf 891813891356016662) (lf 106507)) (node (lf 26941055082509) (lf 1026915279751774252) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 136355146301546) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 7010393326728413020168) (lf 3178765) (lf 3178765))) (node (node (lf 14295408773) (lf 1026940570868416602) (lf 7305703374689027883040) (lf 14295408773)) (node (lf 34638307680295) (lf 6443040820) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034775) (lf 1130512367516958732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359035) (lf 7231871349203642138632) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 8043618171436002656284) (lf 8781541983078813581350) (lf 18143888236557)) (node (lf 106115691405487) (lf 125356540198966) (lf 106115691405487) (lf 106115691405487)) (node (lf 8121016361) (lf 1103486372645683226) (lf 8121016361) (lf 8121016361)) (node (lf 3162479) (lf 7305586270103599759372) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597575) (lf 128652189450280) (lf 891813891221798932) (lf 1597575)) (node (lf 125355399856260) (lf 12482723880) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286921) (lf 1117009263874277460) (lf 5973286921) (lf 5973286921)) (node (lf 16577781943) (lf 1130525564072607792) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907278172292) (lf 102263910219834) (lf 7010483408616565243930) (lf 774704907278172292)) (node (lf 103365704188044) (lf 9150422824656682041388) (lf 103365704188044) (lf 103365704188044)) (node (lf 1777753) (lf 1103469878763061256) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 7969660047360073564168) (lf 3211543) (lf 3211543))) (node (node (lf 12416376981) (lf 1035953267681312868) (lf 7010510435711887654948) (lf 12416376981)) (node (lf 135802102669463) (lf 119853210615860) (lf 135802102669463) (lf 135802102669463)) (node (lf 1859683) (lf 137998641741844) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 7305703361494888349704) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 954848889352650780) (lf 972878686393663536) (lf 103914654638221)) (node (lf 106115691421881) (lf 12482953274) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288176133265261609034) (lf 1130500274231050272) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539321) (lf 6125057699778824273932) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483200005) (lf 94567328825388) (lf 6125012669280108625942) (lf 2483200005)) (node (lf 127005875364007) (lf 116554004594728) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722117) (lf 136347495694422) (lf 14832722117) (lf 14832722117)) (node (lf 2056379) (lf 1130514569895690302) (lf 2056379) (lf 2056379))) (node (node (lf 95668115947654) (lf 116557292929096) (lf 101165404864538) (lf 95668115947654)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 891787500862357512) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 8781325793804024987656) (lf 3211553) (lf 3211553))) (node (node (lf 14564139169) (lf 16644137080) (lf 7305766427282834440228) (lf 14564139169)) (node (lf 34638576115755) (lf 16643981364) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315693637) (lf 1130493676490096662) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 7305793433487435923464) (lf 3375445) (lf 3375445))) (node (node (lf 6375596059) (lf 1053928081825988636) (lf 972885284000301124) (lf 6375596059)) (node (lf 5033746499) (lf 116561118134336) (lf 5033746499) (lf 5033746499)) (node (lf 16040943791) (lf 137999715483684) (lf 16040943791) (lf 16040943791)) (node (lf 774704907143184412) (lf 891789696731267084) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 319495) (lf 5771788299) (lf 7305649325995941199894) (lf 319495)) (node (lf 58827026571307) (lf 128649974775848) (lf 58827026571307) (lf 58827026571307)) (node (lf 5839151171) (lf 128657491050586) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 1103512763877933126) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 1053958870366240852) (lf 6493992592248802672672) (lf 14161191059)) (node (lf 1466419) (lf 126455380754476) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 1103466580496564236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3457325) (lf 7231844327605877866504) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897477251082) (lf 774704904257503260) (lf 855785095410728998) (lf 85232590957989897477251082)) (node (lf 12685107357) (lf 100061330079798) (lf 12685107357) (lf 12685107357)) (node (lf 131407143526599) (lf 1103500666028621846) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 6051198665889813790732) (lf 3539291) (lf 3539291))) (node (node (lf 53330676293661) (lf 1035922479140667432) (lf 8781650082664010203198) (lf 53330676293661)) (node (lf 11953940559313576148996) (lf 1035944469373550664) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056437) (lf 137999849701414) (lf 2056437) (lf 2056437)) (node (lf 1026906483658555403) (lf 8781541968785162420236) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 286739) (lf 9328721960) (lf 8191093040436098662420) (lf 286739)) (node (lf 55528088969251) (lf 100062001020968) (lf 55528088969251) (lf 55528088969251)) (node (lf 126457193447558) (lf 15435874376) (lf 126457193447558) (lf 126457193447558)) (node (lf 2040053) (lf 138001997414442) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 1026920779927552054) (lf 7305793441184017317910) (lf 1155211)) (node (lf 11068262641749675245580) (lf 11543150636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002017000365523092) (lf 16845283370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 7969624018563054534664) (lf 3293453) (lf 3293453))) (node (node (lf 47832446984211) (lf 1117012563415990362) (lf 7305766425083811184672) (lf 47832446984211)) (node (lf 65425170161703) (lf 589876) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913148743045081579550) (lf 1130534357749841932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 8191102041038283653128) (lf 3522875) (lf 3522875))) (node (node (lf 51129505521677) (lf 8043645193033766928412) (lf 8191327237512327004198) (lf 51129505521677)) (node (lf 7084410014100092207262) (lf 864793387868880954) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778593321) (lf 1130512368456482842) (lf 6778593321) (lf 6778593321)) (node (lf 3309935) (lf 693631311247785996) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335443) (lf 327691) (lf 8781505944386189901844) (lf 1335443)) (node (lf 30239321546787) (lf 1026926274868150312) (lf 30239321546787) (lf 30239321546787)) (node (lf 12175256455500754599946) (lf 9150611997831264501844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775325369) (lf 134703329247300) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 647185) (lf 1035930177937129530) (lf 6493992588950267789338) (lf 647185)) (node (lf 3288719399) (lf 8486367059599694495788) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1130493675550572552) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 5903633718300100444168) (lf 3326231) (lf 3326231))) (node (node (lf 14563942551) (lf 15301959780) (lf 792723697592254500) (lf 14563942551)) (node (lf 105015642742935) (lf 125351037239348) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024067) (lf 1103486372243030036) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 855785093397463048) (lf 3162439) (lf 3162439))) (node (node (lf 8117288054694580748428) (lf 116558702215196) (lf 7969876242132420296752) (lf 8117288054694580748428)) (node (lf 106115691389089) (lf 1116994970223116346) (lf 106115691389089) (lf 106115691389089)) (node (lf 137454927306978) (lf 1130507970812559392) (lf 137454927306978) (lf 137454927306978)) (node (lf 3391869) (lf 7010501415318493364236) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 94567328907308) (lf 7305604289999667413014) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1035944469373550632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1810573) (lf 1053968763756265558) (lf 1810573) (lf 1810573)) (node (lf 2056413) (lf 1130534361105285182) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 126452897726536) (lf 882806692369694746) (lf 2214731785)) (node (lf 1450033) (lf 1116987273641639980) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 1130514566271811592) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 828747002958528520) (lf 3162407) (lf 3162407))) (node (node (lf 972878685320429716) (lf 85766739132444) (lf 8191246171619522560036) (lf 972878685320429716)) (node (lf 11585104751532957909034) (lf 8043618185729653817398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 125909316706469) (lf 137998775959574) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 8781532959386884407304) (lf 3539285) (lf 3539285))) (node (node (lf 10805829787) (lf 8634103132980131954716) (lf 999907981276201030) (lf 10805829787)) (node (lf 13624713411) (lf 119859653066816) (lf 13624713411) (lf 13624713411)) (node (lf 1949872) (lf 138001058660388) (lf 1949872) (lf 1949872)) (node (lf 819740903416971292) (lf 828759097855049740) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1368199) (lf 125351036878859) (lf 7010510428015306260502) (lf 1368199)) (node (lf 58827831861283) (lf 1053967664244621352) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916691) (lf 15301640288) (lf 14295916691) (lf 14295916691)) (node (lf 3326211) (lf 1130525566756962392) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 119855827861590) (lf 8191093047033168429088) (lf 14161240211)) (node (lf 3959873587) (lf 100060390408244) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 1130493675819008012) (lf 6241869909) (lf 6241869909)) (node (lf 3211569) (lf 8781370829800298774536) (lf 3211569) (lf 3211569))) (node (node (lf 120407060603027) (lf 85766739230748) (lf 972878685722574886) (lf 120407060603027)) (node (lf 864795044787617948) (lf 12214403126) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 131407143297191) (lf 1130534358420930582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375457) (lf 828743704692031500) (lf 3375457) (lf 3375457))) (node (node (lf 10805829789) (lf 100059182432296) (lf 8191327254005001420868) (lf 10805829789)) (node (lf 125908377182403) (lf 6443155528) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056439) (lf 1130507971215212582) (lf 2056439) (lf 2056439)) (node (lf 1053928081825431563) (lf 6124994653782087483412) (lf 1053928081825431563) (lf 1053928081825431563))))) (node (node (node (node (lf 1106053) (lf 119855827861544) (lf 7305658332095684329492) (lf 1106053)) (node (lf 55528894341157) (lf 864793387331960872) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 1026937269984608340) (lf 4899528773) (lf 4899528773)) (node (lf 8121147495) (lf 138003608223786) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740957921293) (lf 1116992772475125814) (lf 8781541974282720559126) (lf 24740957921293)) (node (lf 11068532859376786243596) (lf 8412535047308448284716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106488855) (lf 1130480481410842632) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 5682263782215928414216) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279781031942) (lf 125353386082400) (lf 8191246169420499304480) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 1035944469373550644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826974) (lf 1130488178797658132) (lf 1826974) (lf 1826974)) (node (lf 3309887) (lf 855758700152176648) (lf 3309887) (lf 3309887))) (node (node (lf 10478164982626875768844) (lf 85768350007324) (lf 855780690384781354) (lf 10478164982626875768844)) (node (lf 864796144030826654) (lf 102261024423994) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030211084331) (lf 1130525562596212762) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391859) (lf 7305604284502109274124) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 819749693805658123) (lf 7969885233938512265236) (lf 1089541)) (node (lf 56628540203047) (lf 116553870278696) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504387) (lf 9150639019429028773972) (lf 14698504387) (lf 14698504387)) (node (lf 1121531563521802424) (lf 138002266783818) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 647199) (lf 1116994971498381370) (lf 747682203357724698) (lf 647199)) (node (lf 4228243499) (lf 1035922479140896812) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 134699301552136) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 6493929528659879837704) (lf 3277083) (lf 3277083))) (node (node (lf 10805747849) (lf 15436144742) (lf 972867685371428900) (lf 10805747849)) (node (lf 9076626847213796245654) (lf 786484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 1103503964429336596) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 972878683709308936) (lf 3293511) (lf 3293511))) (node (node (lf 8117414157133615890572) (lf 1053928081825906716) (lf 7969903263730184568880) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 8634112156672061128762) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742765) (lf 1130512368859136032) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 6494001588452941152268) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 828750302432985110) (lf 13221601413)) (node (lf 2751782949) (lf 119852807929896) (lf 2751782949) (lf 2751782949)) (node (lf 7449731147) (lf 1026940568519573594) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 1130514570298343492) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 589835) (lf 8191210137324945391642) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 8634058105779951190060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584816600607743361050) (lf 1130525561388253192) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309863) (lf 7453178234893030866952) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 1026906483658653724) (lf 891803990382428198) (lf 1269787)) (node (lf 103916399648923) (lf 9150422830154240180278) (lf 103916399648923) (lf 103916399648923)) (node (lf 134155788124324) (lf 1103486372377247766) (lf 134155788124324) (lf 134155788124324)) (node (lf 3490135) (lf 8781541966586139164680) (lf 3490135) (lf 3490135))) (node (node (lf 10671579287) (lf 126454307012636) (lf 7305793463174249873470) (lf 10671579287)) (node (lf 14161600707) (lf 8634103152771341254720) (lf 14161600707) (lf 14161600707)) (node (lf 974899) (lf 1103490771363348516) (lf 974899) (lf 974899)) (node (lf 85771235688476) (lf 972878683977744396) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 40134926016521) (lf 136348502523956) (lf 8781397859094644441110) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 1117019159478976552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 15704342624) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 5534653800828964536328) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 125353654517846) (lf 7969741125347505913888) (lf 46732801187861)) (node (lf 12550824099) (lf 105557948629044) (lf 12550824099) (lf 12550824099)) (node (lf 6241820701) (lf 134702523580428) (lf 6241820701) (lf 6241820701)) (node (lf 3375413) (lf 828752500516749320) (lf 3375413) (lf 3375413))) (node (node (lf 120409073868947) (lf 1035913683047710748) (lf 7453340380972290916390) (lf 120409073868947)) (node (lf 35738356211759) (lf 1116992771199778870) (lf 35738356211759) (lf 35738356211759)) (node (lf 1071983720075411622) (lf 1130493676758532122) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 105563922088092) (lf 116553870114856) (lf 8781623065464292442182) (lf 105563922088092)) (node (lf 125908377182341) (lf 1053962166686400584) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419)) (node (lf 10469212171) (lf 8781325800401094754324) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 548869) (lf 9060122664) (lf 7305604288900155785236) (lf 548869)) (node (lf 11208532131) (lf 128649974415400) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 136347495694408) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 138000520839210) (lf 1728691) (lf 1728691))) (node (node (lf 9740205152083120300038) (lf 100064618414134) (lf 7010555464011580047382) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 837764092583641132) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400518164) (lf 136354743648356) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260681) (lf 630578717441228808) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670547) (lf 704523) (lf 972865486348173344) (lf 117108525670547)) (node (lf 11363716796102272647188) (lf 12885426228) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832803997) (lf 891789699885613068) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 6494001586253917896712) (lf 3522869) (lf 3522869))) (node (node (lf 8043618172539877081226) (lf 7822239228152575868956) (lf 7453376409769309945894) (lf 8043618172539877081226)) (node (lf 11732417495893667069982) (lf 1116992771199860790) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040457) (lf 1130500273828397082) (lf 6913040457) (lf 6913040457)) (node (lf 3539301) (lf 5903633720499123699724) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138823) (lf 125353654517800) (lf 999880487445282836) (lf 1138823)) (node (lf 94569074278532) (lf 102261024309288) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286981) (lf 119860995244116) (lf 5973286981) (lf 5973286981)) (node (lf 7986667575) (lf 1130512369932877872) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246853) (lf 954865384912748602) (lf 6125039693076896153626) (lf 10537246853)) (node (lf 103365905588388) (lf 8043618180232095678508) (lf 103365905588388) (lf 103365905588388)) (node (lf 52232641372183) (lf 1103466580228128776) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 7231790284410349322248) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 1106016) (lf 747687700915863588) (lf 819742003734659206)) (node (lf 135802505339063) (lf 128649974693940) (lf 135802505339063) (lf 135802505339063)) (node (lf 12986944728738600517664) (lf 1103473178103300116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473729) (lf 828759097586614280) (lf 3473729) (lf 3473729))) (node (node (lf 103914386186389) (lf 10469572636) (lf 999903577189629994) (lf 103914386186389)) (node (lf 175926223028272) (lf 116560715481146) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076801067) (lf 1130494776672829472) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424633) (lf 7305631306099873546252) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 8781650059574266019860) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 128649974579240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663173) (lf 125351037239382) (lf 1663173) (lf 1663173)) (node (lf 1007675) (lf 1103489673596534846) (lf 1007675) (lf 1007675))) (node (node (lf 1302663) (lf 981890281211904064) (lf 7453232287984164061210) (lf 1302663)) (node (lf 11879702695) (lf 8412670155297269645356) (lf 11879702695) (lf 11879702695)) (node (lf 12691900407449987498056) (lf 1130507969201946632) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3490077) (lf 7453160220494521352200) (lf 3490077) (lf 3490077))) (node (node (lf 14564139157) (lf 15704342539) (lf 882806693040783396) (lf 14564139157)) (node (lf 16711688377) (lf 15435874356) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 1103469879702585366) (lf 15772442787) (lf 15772442787)) (node (lf 3260747) (lf 7969849198544423469064) (lf 3260747) (lf 3260747))) (node (node (lf 6375612447) (lf 9150566931048665137180) (lf 1071961177267748926) (lf 6375612447)) (node (lf 1597507) (lf 1053947873035092032) (lf 1597507) (lf 1597507)) (node (lf 1648378493627121710) (lf 1103473179177041956) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 85770966990876) (lf 8781397853597086302220) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1105927) (lf 4832264203) (lf 6493992586751244533782) (lf 1105927)) (node (lf 3288670245) (lf 14630469672) (lf 3288670245) (lf 3288670245)) (node (lf 5839167571) (lf 125358956118106) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 1130514570432561222) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 116557293027412) (lf 8191327230915257237530) (lf 10134659219)) (node (lf 12953460911) (lf 8634103141776224976940) (lf 12953460911) (lf 12953460911)) (node (lf 9224371956933029675210) (lf 666609718919331852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260715) (lf 720650709988802568) (lf 3260715) (lf 3260715))) (node (node (lf 50031738707987) (lf 774704901304713244) (lf 7305703377987562766374) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 864791190456238134) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7986798631) (lf 1130512368188047382) (lf 7986798631) (lf 7986798631)) (node (lf 3391835) (lf 5534689831825006821388) (lf 3391835) (lf 3391835))) (node (node (lf 14966841503) (lf 94562832187432) (lf 7969903271426765963326) (lf 14966841503)) (node (lf 46734143692867) (lf 116554004594760) (lf 46734143692867) (lf 46734143692867)) (node (lf 679987) (lf 1130525563267301412) (lf 679987) (lf 679987)) (node (lf 981870490002604060) (lf 7453376395475658784780) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 155659) (lf 102263641554984) (lf 7305631310497920057364) (lf 155659)) (node (lf 15235080355) (lf 864791188308672552) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 15301640264) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958565) (lf 134703328297002) (lf 958565) (lf 958565))) (node (node (lf 221195) (lf 981884783653765174) (lf 7305766419586253045782) (lf 221195)) (node (lf 59926672416805) (lf 1035922479140732972) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 134700107522068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 7231754255613330292744) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 1035947770123173978) (lf 7969786161343779700768) (lf 117108525670533)) (node (lf 34638307680279) (lf 125351037042740) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690001999) (lf 1130514566540247052) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391803) (lf 7305658325498614562824) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 8633913981795782049820) (lf 7969903258232626429990) (lf 15944730714125)) (node (lf 106115691405471) (lf 126456051843126) (lf 106115691405471) (lf 106115691405471)) (node (lf 6912811049) (lf 1130507970409906202) (lf 6912811049) (lf 6912811049)) (node (lf 3211631) (lf 8781325796003048243212) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1204363) (lf 136348502523944) (lf 999900282278887444) (lf 1204363)) (node (lf 1026915284114751620) (lf 954868679756480552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 14227865684) (lf 1663051) (lf 1663051)) (node (lf 136356019617974) (lf 1130534360165761072) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 139271) (lf 981886982677020730) (lf 7305631313796454940698) (lf 139271)) (node (lf 846773498580074636) (lf 102266124582956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287348821) (lf 720650715424620552) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 8191020976244990836744) (lf 3227927) (lf 3227927))) (node (node (lf 14563860629) (lf 1035953267949748324) (lf 7305658340891777351716) (lf 14563860629)) (node (lf 105015642841255) (lf 1053962166686400564) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 1130500273425743892) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7453277314084833198088) (lf 3178821) (lf 3178821))) (node (node (lf 103914386137229) (lf 8412670146501176623132) (lf 7305766433879904206896) (lf 103914386137229)) (node (lf 106115691421873) (lf 8486484160886587736122) (lf 106115691421873) (lf 106115691421873)) (node (lf 109412288176133265261609002) (lf 134702523744288) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3187075) (lf 738667307521572876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 981879282806915079) (lf 693636808805924886) (lf 4630683653)) (node (lf 819750800901554310) (lf 981901273039798312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624713357) (lf 786518) (lf 13624713357) (lf 13624713357)) (node (lf 1007725) (lf 1103500668712976446) (lf 1007725) (lf 1007725))) (node (node (lf 1140957193) (lf 9060401224) (lf 855768595756826650) (lf 1140957193)) (node (lf 16040452263) (lf 116559775957036) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189259) (lf 1103490769484300296) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244321) (lf 5903651732698609958920) (lf 3244321) (lf 3244321))) (node (node (lf 14564139145) (lf 774704900767809564) (lf 7453340379872779288612) (lf 14564139145)) (node (lf 34638576115739) (lf 7084387493895012302902) (lf 34638576115739) (lf 34638576115739)) (node (lf 7315693605) (lf 1103473178237517846) (lf 7315693605) (lf 7315693605)) (node (lf 3391829) (lf 7453367386077380771848) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 1116978477548699676) (lf 999906881764573252) (lf 4228112407)) (node (lf 5570650179) (lf 1035933474257289280) (lf 5570650179) (lf 5570650179)) (node (lf 16040911023) (lf 1130500274499485732) (lf 16040911023) (lf 16040911023)) (node (lf 85765396856843) (lf 909804095509184524) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 581639) (lf 119856096297012) (lf 747680004334469142) (lf 581639)) (node (lf 58827831877675) (lf 136347495694376) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107586627) (lf 136354072559706) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 1130534361642156102) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 828752502127362080) (lf 10403111059)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956382669815962) (lf 1130488178260787212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506477) (lf 7305631303900850290696) (lf 3506477) (lf 3506477))) (node (node (lf 85232590957989897410068490) (lf 8412490002516081475612) (lf 882806693175001126) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 100062001168438) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 1103503964563554326) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211615) (lf 6124985642184786214924) (lf 3211615) (lf 3211615))) (node (node (lf 10625612834976808796176) (lf 1053936877918584872) (lf 7969885260326791331908) (lf 10625612834976808796176)) (node (lf 97926681115941660810297348) (lf 1053958868151468104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007267) (lf 1130500274633703462) (lf 2007267) (lf 2007267)) (node (lf 1026906486276390940) (lf 8191327223218675843084) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 548883) (lf 116557292929064) (lf 6494001592850987663380) (lf 548883)) (node (lf 29140078370853) (lf 1026920777309929512) (lf 29140078370853) (lf 29140078370853)) (node (lf 15436669062) (lf 15704342600) (lf 15436669062) (lf 15436669062)) (node (lf 2007269) (lf 138002265882666) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 1035927978913873974) (lf 7453376400973216923670) (lf 1269899)) (node (lf 11068532859376786292772) (lf 7084369473998944649260) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834291348) (lf 138001460928574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 8190984947447971807240) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 1117012563684425818) (lf 7969849211738563002400) (lf 10256632915856606773254)) (node (lf 65425170161687) (lf 116554004594740) (lf 65425170161687) (lf 65425170161687)) (node (lf 1827034) (lf 1103464382010146836) (lf 1827034) (lf 1827034)) (node (lf 3162431) (lf 8781397851398063046664) (lf 3162431) (lf 3162431))) (node (node (lf 10478164982626875818004) (lf 8486367050803601473564) (lf 8781623047872106397734) (lf 10478164982626875818004)) (node (lf 864796144299327662) (lf 8043645209526441345082) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8120770601) (lf 1130514567479771162) (lf 8120770601) (lf 8120770601)) (node (lf 3342703) (lf 6493947545257412608012) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597587) (lf 1138728) (lf 7305793440084505690132) (lf 1597587)) (node (lf 30239724216359) (lf 1053947873035026472) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 125358553464916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905708437720) (lf 134703463465030) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 253963) (lf 1053944574500093959) (lf 828752501724708890) (lf 253963)) (node (lf 4228259887) (lf 8633941012189639344172) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 747672312786239496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 6051207670890045292552) (lf 3162395) (lf 3162395))) (node (node (lf 12416376969) (lf 1053968765970890854) (lf 101166075953188) (lf 12416376969)) (node (lf 135802505322647) (lf 126450683084852) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504023779) (lf 1130507970007253012) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 882806691161735176) (lf 3211591) (lf 3211591))) (node (node (lf 8117414157133615939732) (lf 981870486714236956) (lf 7453376415266868084784) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 12483035194) (lf 106115691323553) (lf 106115691323553)) (node (lf 137454927306954) (lf 1103489671583268896) (lf 137454927306954) (lf 137454927306954)) (node (lf 3416479) (lf 7305649320498383061004) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 1026915279751708683) (lf 8191048005539336503318) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1053958868151468072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120959836651660) (lf 15435874390) (lf 120959836651660) (lf 120959836651660)) (node (lf 2056381) (lf 1103490773510832196) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 136348502523976) (lf 891813891624452122) (lf 3288473609)) (node (lf 35737416622121) (lf 11543429164) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232909840411) (lf 1103500665089097736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7010456377123196321800) (lf 3211559) (lf 3211559))) (node (node (lf 972878684649324680) (lf 954848888546983964) (lf 8191327236412815376420) (lf 972878684649324680)) (node (lf 11585104751532957909018) (lf 837769592691966006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155788370116) (lf 1130500273559961622) (lf 134155788370116) (lf 134155788370116)) (node (lf 3359063) (lf 7453376393276635529224) (lf 3359063) (lf 3359063))) (node (node (lf 10805829783) (lf 9150611967044938924060) (lf 1071965575314260038) (lf 10805829783)) (node (lf 14161584323) (lf 1035933474257371200) (lf 14161584323) (lf 14161584323)) (node (lf 1007735) (lf 1130507971080994852) (lf 1007735) (lf 1007735)) (node (lf 837755296490422283) (lf 7010555458514021908492) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1630343) (lf 125353654517812) (lf 7305658333195195957270) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1117018059967332392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 1117019159478976608) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 1130534362850115672) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 119856096297046) (lf 6494001599448057430048) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1026920777309929524) (lf 12550856883) (lf 12550856883)) (node (lf 6241869853) (lf 1130494775330652172) (lf 6241869853) (lf 6241869853)) (node (lf 3244337) (lf 6125057697579801018376) (lf 3244337) (lf 3244337))) (node (node (lf 120409073885339) (lf 981870486713958428) (lf 999900283486847014) (lf 120409073885339)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 1103469879971020826) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408225) (lf 7010429357724455305228) (lf 3408225) (lf 3408225))) (node (node (lf 106113677910173) (lf 102258474123304) (lf 7969903275824812474438) (lf 106113677910173)) (node (lf 15369674949) (lf 128649974693960) (lf 15369674949) (lf 15369674949)) (node (lf 2023651) (lf 1130511269750145062) (lf 2023651) (lf 2023651)) (node (lf 1053928084040663068) (lf 7010438369321756573716) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1138821) (lf 119856096297000) (lf 8191102047635353419796) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 102259413696552) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 1053958868151484500) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147479) (lf 138004682096682) (lf 8121147479) (lf 8121147479))) (node (node (lf 80999653353768227677749252) (lf 12214919222) (lf 8191264178321450680342) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 8486322023603420708908) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641470535) (lf 1103463281693196296) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 5903624711100845686792) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 125353654517856) (lf 8781541979780278698016) (lf 10671546515)) (node (lf 101717107957927) (lf 1117009263874179124) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967062686) (lf 1103469879568367636) (lf 14967062686) (lf 14967062686)) (node (lf 3350935) (lf 891787497708011528) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 1026906483658915868) (lf 104465953177642) (lf 88521223397525)) (node (lf 860289795624386718) (lf 1035930175722291258) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930565173323) (lf 1130534358689366042) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424627) (lf 6051252709085342334988) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 819749699509993516) (lf 8191246162823429537812) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 5771952168) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772246211) (lf 128657088397396) (lf 15772246211) (lf 15772246211)) (node (lf 136905573990584) (lf 134704671424600) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647215) (lf 12483354682) (lf 6494001596149522546714) (lf 647215)) (node (lf 7449468971) (lf 1116987273641525292) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865737) (lf 137997836435464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 828744803935240200) (lf 3293467) (lf 3293467))) (node (node (lf 12416458901) (lf 15435874315) (lf 828759099465662500) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 1035953265466703924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 1130525562193559572) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 999900281473581064) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 1116978477548617756) (lf 882809992917844030) (lf 1302559)) (node (lf 869299194305118384) (lf 126456320278586) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693613) (lf 1130514567882424352) (lf 7315693613) (lf 7315693613)) (node (lf 3539325) (lf 828753600296828940) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 7305631311597431685142) (lf 11074183301)) (node (lf 26940786663433) (lf 6443155496) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1053962166686449754) (lf 6375989319) (lf 6375989319)) (node (lf 137455329837244) (lf 1103500669115629636) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1812111379) (lf 1138760) (lf 7305793443383040573466) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 119858310889516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610379350171) (lf 1103512759717183496) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 7969687068957837836296) (lf 3326247) (lf 3326247))) (node (node (lf 32437539397651) (lf 1035913683047612444) (lf 909818389160345638) (lf 32437539397651)) (node (lf 1126004373065261234) (lf 102266795671606) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1892455) (lf 1130507970141470742) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 7969903241739952013320) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 128653330300956) (lf 7969876249829001691198) (lf 12819095707)) (node (lf 15235342531) (lf 125357211287616) (lf 15235342531) (lf 15235342531)) (node (lf 1007699) (lf 1130512369127571492) (lf 1007699) (lf 1007699)) (node (lf 954848892238331932) (lf 7305766414088694906892) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 9740061023700435124228) (lf 136348770959412) (lf 101165136429078) (lf 9740061023700435124228)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 16643981408) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 5682227753418909384712) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931262867980292) (lf 126452897726550) (lf 8191102054232423186464) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 105558888153140) (lf 12550824083) (lf 12550824083)) (node (lf 14832853205) (lf 138001058463756) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 7010501413119470108680) (lf 3391797) (lf 3391797))) (node (node (lf 6862900449933387776138) (lf 1116978477548339228) (lf 7969849215037097885734) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 12214517814) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108012517094375590) (lf 1103473178505953306) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 7969660049559096819724) (lf 3391845) (lf 3391845))) (node (node (lf 1335331) (lf 5771788328) (lf 8781650087062056714310) (lf 1335331)) (node (lf 1026937276495052932) (lf 14630469704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056403) (lf 1103500667102363686) (lf 2056403) (lf 2056403)) (node (lf 10470121500) (lf 6125012668180596998164) (lf 10470121500) (lf 10470121500)))))))
set_option maxRecDepth 524288 in
private def p36746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7432492bd01820aec702824f0616045c35686670d7205a413989dea5a702dc96782c90c9a4b4a965c0b7259e0b2432692cb25a74aa41cd52cb9a2a02dc96783b71b8a00d495b8d9f031a387c32b82ad040e381415d806d0072034494e808d0c9619240f381e3088a39e46ba8e73250e038426b92caa5a31ec435c52cf8cae0aaa966c7af0e694b2e0b580c10d721ec434c400d82d61ae435e86670cde1a643a380c1001a10d21dbc1d90c9a0b241db839a816f02dc72252c98d7a1e4c3a352bd81c201ac95e52c78cae19543268649012a025c0dc87f704de1f62962c1ef01824a3c36552c38c9a192c960c09703054a2e945818d012a3452956c39f05920f1293fc6010bea01cc03a833d24fd02de95692b9016e38bc1d982eaa577198c340807ea57319340ec83b5073502de70f80b7050237ac1418d1500b602549568dc52572338495d818901594aee03480d9253a0acc04892bb03ce078c0ef8e791aea367c94392bf81c2030495ec6970d321a6c33186670cd61b2c35c86af03e205ac2868118a5770acc326839f07360c8c1d092b51c094ae602d80950cae195411380ad006a050c0db92b783be49ca956c0b71c3e195c32a864d018a032c15882cd059238147178281050637ac68a805b015a0624956839707420ed46e292b519c2089c0a1803524e606da95ac25f01b24a740f786d10cde1be417152ad818a387c05b82c91c5e0a046f582831a2a016c05682cd1c0a081415880cb06160c949568d74a56701b411f86d50cc61a0406b929d2566000c03f52ad80b6089c01a92731b3e072407092ad2566050c67052b380da097c958c117047e4abe35887930db54ab66cf80e1039201b432b86551a8206dc0a48ce10082097c06b92a7822e01fc946c6ab15a31ebc340496d8f621a9205bd28d1c8a0ecc71780b713e625b432682291bd609647028ad106460e7a946c0b70c9a2b441cd40b7a54e02da568c9f312da0b341648e051c5e09641148dea816f192c42880b70c92079c0f181df03b239e46ba8d9f01c24a34739923b1cde129c56852ab876a3912953c64b0c92079c0f181df1cf235d46cf84d71ce648ec9538e6ea5530ecc72252a7894e2b5a951d2a324eb036c0709274a54b026422252a380d619341cb839b06160ac4166811d1c0a1acc102823f254319cc36e529f8dba0304339869ea52b193432592948463487473c40b7a53a371405b8d9f039235d494b8e44845308a40118230a52f193419283b5072d02de94e8dc5037e02dc058896d15d6193432580970306061c0cf81890342008401a80db1a823454023809f0d1e1a44333866b0dea1a9c94b822b1bd6086c07f5297a53a37140df80bb0162193494b839b07420edc16e8e2ea53b06fc326864b0382070c6cf8d752537025c94a5299840a08fa94bc1bf0c96031494b927d8a3e39e21ccc3991ae925b693e927f12d94a5e326864b03a207346ba8d9f252b03bc0c3529385ba4a4606086f3251f1ebc34b528d9b3e37149459287011e195c32a864b09ae25ac0b581b90d7a19bc3a384350796114c732528b8312062c0c68d411a2a4a2602c80aca50f192c324845f08b64a16737923b1ce549fe32680c701920e7a4b6c96d059a0b247028e2f13e6097c670927f011125b693e864d072e0e7c0f381df03b225b467089f31c8a0ecc717825f04ca3814941d2811bd525b67228dc51b3e39e432b8655029e050c73b8d41036e148c0c5896ca503081c127527f8bfa17b402a80570ab549f62fe85ed0ab2155c560806324fa17f42fa84251cde4884936857aa4fb487c670527b804a49e601c8226a4ef015c90f5275a4e6367a3d9c7b30ca549ce326864b24e3025c0c3526f83ce147a936c3231c890e661928e44872f0e6406583968cff0b442e8467986ae1c34387867f0cf21bf4385830304ba0c6a928d2510e1949ae106820f0c1149a630c865e8dff1edc37f52678c46101c25552658c2a0d1431d526383ce1472929c6530a52494c3da52618c5618541a1863a8cfb1dec33e87290751495692a85268c6f185431b525f841600ea390c67f0e411c263e08708a4b70db492d525d86da185492dc64d241d4966281865ea4af149492ac74f24a71edc3bb4701821606da33dc701075219ec39252518f821bf2927c305245f194c91787008c671834319524d8a02197a3cfc79f0bd11d463d487508ecb1d943e086c2a4971d34924c7c10ec91d5e255874d0f821d5a1b1c64d06c5491e3d48700a48b0b9c06652118bfa17bc908524386e2197a920c7a70f521de291fc6170aad48f630884b108ce120291dc09907b6111291cc2df246f1b543d786f286cb19341b58364a46b19341b247178f5e1c5a919c73b24631e4c358522f8f521ee2105c20904161822916c077082548ae076847a9ff741147fd849d207d18f6314863ca453031c0fe463f8c2a18fa913c0cb03f94896324864d1781488e66a84d719b9488603b83d30829487e0388088a43b076c28d521b8ca60e9c3da87b70e45481e3dc867b0e021ed433c87a5240d48662ff85f1242f142490ac3730cbd484e2ff85f124230dc4907c5090cbd48363e087b28eff1edc3bf520b8c1a1884319447588e611d401d52098c1a481e31985dd0605481632382f506f20d52901c4f30c8a143423584d896db48045b684c116f5480625b84b916dd) (ReplayFast.packedGroup 6 0x361c67d8dcf1c0e38b4714818d09ae0a1c4b54a0780d6349450392e915ba0a041418cf4a5d30ae46df8d0f1b2e39c406c818d08c64afa503c6570caa06e43258cf91b9a36146d58e171c3a0a340c684d712d5213e0f180c3140e3552057c2cd00ea02bc103884f016e195c32692e9037e079c0f181df03b20f141cb830b25e14bd697780c08cdf19bc06052f38f461aba978cd251c424b4e15c8d5b1b62362c03580e101b2045c96992ef8d5e4bb63d1869a8cdf19bc34e52eb84d63312974c2cd012a01d406652e781821a7c17092e58ce61bea971d2e11b3a07446a252e1839207346b852cb800e102a005c2b90c96192416e92930de6002c035806f0cc635546b386e1247609e42d48d6a9a4b023c0488d84882b016c11340af859a025403a80af019908c63d786aa815f08c432b82cd054e01d405b81bf03ce078c0ef81d9082a024415f8d25015e093c1919275259534966e78d4d1afa368c6f380d908c64afc04a8189031602b402c8d24815f02dc118841503be079c3258649015e361c716844b1c5216a426b8a64a57f01ac95f52df80d6010c06a92c980fe4a3e060928f0d0102be05b82cd0462105410181d903be078c0f381bf0cae0a9c03a8281109e4b2405780d915ba112c6df52d7894e0472964c2bf01224b2437986630d2e4b4e6ad8e4300d6118c06052c9857e0b7a959c2cd00ea213e191824e882b0b3403a824f0646382a118c657012a0a9c05b86550c961924011803500724adc20a92d3037e079c0ec80ad088a06dc0c4823103c6213a118c035256e07fc32b82a701220afc959806b04624b5c6c38e2d1c52038423184d70b5210e4964816aa5bb1e4c35e52d784ca0a0456e8e3d0286335256ec2bf0122192c324845d0b522b7413c86e30cce1a6406080d91af2135c6e142319b9e35f46d18de71bc6038406c8230a5a7195c1668095054e19341cd839f06460f140fd80aca59738841328cc4a567195c16682a70c9a281c1cf8323066a356a503c035256e00e4325864903ce078c2228d571a9a35146b58d71050216a426b8adc909f4acc6aa44158cae0a9c03a80b7109e0c8c12589f3082a4ad4705441593e600e401186490bfa17b4503845301121054523855b1bb6087453a4ddb9bb632d420f8ddea56b19341378a2c909f00d495b80390046195c1668095054e19343258649072e0e7c1d080ad037e079c0f181d90312111495a8d571aaa35246b88d4d1a8a35ac15c809101b2118c26b8281109e4a4a95ac06b25664ad415f80911c52378c6df8e71050203642319292a56b19242d48a82a56736ac7038d851c3a385c06c82b9011e0384118c46309ae003205bc657016e08c4153839925523912958c55f08214aae1d081eea55319341d992a386460e5a1ccc2311bd64b2c702839904b6338494ec07124eb01440444399846202dc32b8399253a37141db82a68733381496580950c9a0e6471782c924ea4a8c1cd83b324fe0332951ce1f05760244036864d03ce39e494380c10d3619ac36c929906164aa293ace0525960e647178e1f057608c41db8dc51bd6080404a864d01aa338493a81e303be35d46cf80e125464aa69548396a54701b418592b08cdf19bc3588116a4eb01c4936c2c901990e6611880b70cae0b541534231a59602dc13f864d0542387c7178091056608c40df81e703c6077c0ec8e791aea367c6e2928700d60364060869b0cd61b649368e0507324a4c94c8e7787420c2c1cb439981b2097c6708e4525564af2118d2cb016e0a847178e1f0566024413f86570c9a49d40c492c31b3e4b4c1cc82cd073e0e6c191833507420f146ba92b500d6072467080d704610e66969927503124b0c6cf8e1f0c9639141cc8dc5076a4a5c6ba814d03924a8c73b849b24f90e6696580b7054238bc9598ce101ae387c702820500da4b4c93a81892586367c159809104fe19341cc839707420b74379866308a6112c33086e11cca39cc13b80450796057c00d4ad195a21b52118c64b25264a1c11852b3a4ea062496192b31b3d4b4e93a81892586367c96580b7054238bc9368e0504be3384959ce45255705240a18dc503163502936c075059a081c936824ea4eb4b2c05b82a11c5e4b4c67092ab24ea097c9368e04a4eb4b2c9598dc525b2367c955830b25a6338403480b7054238bc70f82b325ae198c35586d52532381419a8d7524ea4b6e0e48116a5af4aac96580b7054238bc9698ce101ae01a49598dc51c3e0acc13f864d0c0217d434086f300fe4b5c16e8041074235041cd813f059a0cf296cc1a125854aae9598dc50c9a4aac1cb52d780d204a403f80411a814b4e9598dc50292391295ad2cb00e2025416680cca5674b2c05b82a11c5e192c94e80d925a60b34702806d2566338495a830b1c8a0c940a78d751cee49d408b86ab0cc61b2c0f8852324f94ad696982cd1c0a01b496580b7054238bc06c929d1c3e0acc048864d0c960e5c1d081ef0d96198c34b80c1250e49f2959d2cb016e387c96982cd1c0a0a8471782b30c9a0e641cb83a125690e6696580b7054238bc12f8e1f040a0acc18592b307314b563d786d4a5a707ac96580b70542195c326839f07360d041e252cba596030c96952cb9a2a02dc96783b71b8a0344164808d0cae195470f92cb25a6031c0f381e303be39e46ba8d9f03720634070806b250e)) (q (ReplayFast.packedGroup 6 0x50c1e053b78cae04b409483c0a76b0b1c9405241a482149a9d9c2651af919e633c9224a52f195c32a80cb03aa4a5c17553b18c9a0ecc1cb46798c9219e45c853af8a46126c6255297854206f23b3d2971bdd1c363db87668cf30bd49d286410c921c34646860d0c4219e45a5470d85ea19245a586130c924ebc5f193a50c8219341ab870d0f821bf41a38e331b16077c1cf82cd05922d2c6f98e2104b20c0a9d7d3a50bda17f432086490c9a0e841cb8c9727260bd41ab870d0f821bf45a583030426086c2ac8c84a75b192464653ab8b8217520c1c1d503f6060a3d3c7a90f4d4ea634f80c0a74f363c94a8d5ea74b192454153a3a52a362a3a7c7b70e9d4e8630982f106094e7e2228e4ca72b0e849ca9224a73b1924326939517314e6e3248af0a73301b494c8d84a72f0ecc6c553958c924e4c1bc8be2a72719245c84721874e1c84386539185e20c0a9c7ce4d08ba39529c6c1df073d4e2e215804501054dc69b88d44a40f481c329538983aa4b6294ac1dd25294e1604b864b0c9a4e129c3c0970c96193401f80411a0234dc9c2c0e9034a06129b1c6a50f621a0a16dc2db13e54bde6c285a91b2d0b6e16a82db015e4d8c6f9825904be375497c8cc485b74d8c16a86570c0217d432682d105b60e7c1cd83c525ee0cf44f98df304be04c46625223a44632a297bc64d05a20b6c1cd839f26c6192419a85d10cae0b541e28575261a356c72192f715ad4c36325921c85b70b449b182d50cae192432681bf03be078c0f381d90ba234941e2930d0aea0e5c1858ab91c72390c4f9845f05ae0b6c6ad8d8b094e03849ac538385660ad46f652d780d6387470a92d303a24b5a9c0c06b197e38542128086a6bb117c22d935ca6ff19340f18325073d4de607492b6a6c70b549b1929705a24ae432b865526f24ddc0ef81e326fe06dc08489f30286099c1358cbb196a081c113537f92e6030c9bf814325124e0c9c2818d270232c29c2d38119514e0e64e938184d627ca944c0c325114dfe32a85ed0bfe4df4056932500ba054c24a84caa6fb4df49bf8ce9031633ba9bfc191031a34729becd211af2063c678537b81b233c29bbc64d26ed4d463099350a6f319341a38345072d4dde1cf834107354dd66df81c31ad54d461789350a6e706fc6d581c10386361494a8d54a6e3045c07080dd1a394dbe3d786e0a6c709844f94cf5a6c633d467c5361a69200fc03f466b8c96192470b923b1c29198e03682b901821a6c33586d90d2e198c379864d26c24a629b6d349007e02829b5c2050ad6091a9b4c7a30db14d9e06b80d319394d8e14682831b994d6e3d18684a6af062c0f753438c96192466a923b19a14b16036825f26854a5e05b82b9015e19349af935726ca4d6c0f19295064a4a5c6c083971b4e0e840e08137025a32ec694806903164b129adc0af26ca4d5c3258d5126c6070c0e8935b1b4d4d960488deca6af03649ab8da6a6c702bc6a8934b00d602dc9af82b90c9a030434b869b0cc619ac36586af1bda4d8c6d383b5072e0c2c08b5363a69601ac326864b0c92045c08c830b072e0e840f985171c02129c2868dfb18da48ec2d48dfca6c30c2c1cb83a105c54d7e325864908ba11849aecdfd247637ea9add21d1c014d6603580c125de04729abc0d7029232ea9a5c0db01c24d2a9aac64b094e4d4e28f8e00a6a30c0c9288356a69f1f04386534d81ae034c2258c9ca6974adc6c053498c96192491d844b1a194d1e06c80d719614d160a48cbe95bb1b8c56e82de99eb0a0467a5343808201fa9a0c64d0c0217d40ec92b9067a0e7a99fcdfd0ad6399a99ec7b10d1d4a4694882dea677112c67b533986164a6299bc64b0c9236046cb856b24763652906c5e90ca648343cd533580b602b2333c093266a01b40f193091c3a19340e6866701824a4c34d83a10cd60e5c36c830b04894cd606c80d71b5604c465f466783c64c2470e84d7039a024c036929504fe199c06080d701a632fc67c93232649199e049806d0d321a6c333866b0e861b64120801908694cce36b93318f621b8a976d2ed0db14cbe036930ea65b37f466a930f01ae48e2995c1c1031a030405093298d2e1ebc346532781a60a3416f5325812a014405653238cae19540989321825606da98fc6570caa014402981baa63b11742308e668cef1cfc06086770d4119ce36a86dd0cc619cc340873d25954c6e33593198d36030298bc0c10d2e1a6c331866b0d021ce4965d2cb01054c563d18738a6271b743b9873ca623370c94b8e42a61f0814120530d8cae193430085f5067a0f141cb530b879a129c20853098c96147a983d2d91b594c16325864908ba1184981ce292476389a980c5a9079a135c21d5295812e4a52503c0910506034c005484fa47639aa057c0af016e213c5038e0aa5ff1abc08b52f18c96118c90e8e1ca5a7036c07092b71b09281e05b80af109e0b3432b864d0122281c97883c5072e0e6c1858335037e079c0ef92d2a5fb365491d8d96a5e3281c05b80af109e4b3c16681d925e233fa97dc07f0006045a97cc055243d4bc603a828325e2033297bc4a71c714bc6324809910b616a471e52e98d1e2b763d886f4940f02dc057884f1c4125ae04c80cc909f4b3c16680750cae1954326864b0c920c8c95c839f049e030c0df81e703be00e40ff8207037211144278a071b5a) (q (ReplayFast.packedGroup 6 0x32c06380c30c9619241278039088a36fc7268e1701220af4a175431894e2eb29dac30b1a9a05746e781d503be06fc04993b50b5238346d582c5285a3734a17c26925bd50b606580c725014ed61858d4d0196031c03493b5285a50bc2af930b250615d49408ddea5070c2c06580c7250550be06580c70c92095c2e882071bd550b60498d4d03aa077c0df80cb0c9250bc2e8809300d2157c98585751c9636f4a168e14a85f39546e28e1f285b0af496f53b58196031c034824f04aa081c2af930b276a09a46f553b58aea09a46ef4d4da52e05746e781d503c2077c94a81bf00d235446a48d5f1ae20354a098d5501220af406086970d361ebc3d186810e723534185942b1ad616a46ba92cb276a09ac6ab542b8196031c06180690c96192491d84451ace00e41e383d504ae358c2af9429883e102a6a6d29503c235c4a0981df1abe4a5c6a88d55057a07546a480d5037e01a404880c10d3e1dcc3ca869b0f461ce434b87af0d0205746e780cb018e030c32586491a9a4b2c6ba85a91ad6111401c85c9284f157c12852cb819601a432485d10aea157c6b384252595353694a81e11ae2504c0ef8d5f1aaa0af40ea8d4901aa06fc034809101821a743c9871b1a9a355c1d183869a9b4a540f08d712826077c6af92971aa2355415e81d51a9203540df80690122030434f87730f2a032c06382691a9a081c128855f0b9250529dad295252e354406393b504d23532a12c0d5268e36b2a11d2991b554a9e03492fb0ee61b7411f8015000a4a9a97dc0690d121acc97d542188c64a1a94bc263252e4a540ef86010bea08cc19f8a1aa5db4bb4122541f8c962e02a0ecdbf247636f2a0dc6d10d6206fc06180690c96193408b811b01b614340c2818903e1503e06083870d3a1e4c38d540d837e030c034864b0c9a045c0f780db281d4a5e94b826328194a5e0ea81df252a01a432b8d491abe0354160929707864aac12f83a311964a540ea8d4903be357c1d181e11ae2504c0df941781821a5c3d786f305c550562e98d74a52f4a5494b8ceb007e07846b8941303be357c16081d51a9203540df80690196505406086970f5e1b2c34680c30c961934a0b8185031207bc04f83a1283309fc1755417a52a07546a480e91a3206440505297a52a07846b8941303be357c16081d51a9203540df8069282a030434b87af0d961a049c28d19008201fc12d8d4d252e4f02a0ac0911aa9504e325864908b6117c6b5923b1acd50360ea81df00d20c4c9c38db501aa01fc34086830f5e1ec434b86ab0d1e5034a08c2bb1c19503e0c48184a81b077c0ea8db501aa078472981bf00d2192c324940d1a6e037408c84a71c9648ec726809308b60302a06c1df03aa36d406a81e11ca606fc06180690c9619349c280e91a02061404681890182116c22f936d1c994aae71183131aad4a5e0c481d5252a06fc6a68d4925564a5aa05c1bf0196195c1568da325560baaa04c2bb040a0244324869d0db60304123855f0b8617449438e78a71b1934164938ca80f03840e4809106a20c4c0b493e7280b4bcc35d5403a72a2e62a00c69f04ee1ba63b986e8a7ff367c1a88e1ea7fb111471453fb8d42103c39fc71f0e7d4fe638e93f78ee61afa994d32901814fd634c80c0a71303540678da7271233da9f9ce0706a2388a951c64d25454fc60c4818d278233fa9f7c2cf0ba94fb60c481eea7d70ba415552b3840e4aca9f4c069019e027c040935b0d214f9e0708116a7cb0d4413b53e389e611ac28684daa7c3143463a53dd8c9a4f729efc07527694f760ef93db85920e6a9ecc0ab05594f5e0488276a74b0b641d5539b812e195c32a864b0c9a008402f805b030a061c0ea81bc9b9f19245a586792736075496c8649128a19345e093a5252a025c0c18dcf15e2195c30085f50c824d441bb833f05564f5616380cc9b9f07549398021006a4b6494a86010bea09fc1138cf51b9e0edc19d833f06824f4e16382eaa74b19e49d2864904264e6c0ea92d927a62d2c10b8af0a7a7195c156539ba74a060c33c807927a619241a2939b19194f4e94a86010bea05449bc833a8e1f1edc38753d180d203540e181ef022e4bcc36753cf8f261b9a9e6c07100a602229d7c649275d4f2e03b83d308254f2637487730d294f1e6be93c585420baa9e1c117002a09e29e0c09505424cd29dfc3b71b0d4eb620f8d928cf319243258c6d18fa145c9df850d1b39060e9d28679275a060a9ddc6e900361dcc33853ad8cae4e549ce837703d60f043248347275a4e6e2cb8c16a7270b1c1274b918ca61e943db87b4830719e49dd9395273a0ddc9d286570c924e4c0c183c31af24a546a483131b4e4ed46d18b4b042e0ba45784183972219e49ca939d0cae060c68e81d525b233a469983bd1a5e4e6c69641838c9219e44a49395273a192c326818327814e6e155828327354f0633c8b91272a4e746c586550bda19242ff81fb13be05345a5849101fa30fa9dec02100a206f40c24b918cf2192c3268b91012e03a40c29273033e07849de53bf8c9231629dec657272a4e741bb83c10c9619240858347028e31b461f8c8d18b231f4259850d1ce92e4633c9395273a0ddc32b8b91077e04fc1e14b918cf20ddc9ca939d277232a49db8d4517224eee3248944972319245c88679274a0c4c6c093b504d235f29dcc657027a) (ReplayFast.packedGroup 6 0xe8406a8113017206fc03481151a9a360404793e70d561ac43d787930d1a1a0434e929701820b5c6e48043287d0b5e06a806905ae01fc01f8cf727824e0c6f742d78172360404783a101aa032c16b8def27820bac67b827f007e378a94bc0cb0c9618042fe85f50c924d7c9408e051c0217440f3833f1bea507c9ca84311bfa48ec2bf4d4d81aa02e40df8d4d1b0a0aec93cc263254d35360df8ddb01aa01a404793e70d621e4c34e86db1a9a1cd26edc0d504be0ad49534d4d80d206fc9f386b10f261b6c35587af0d02035406586491a9a098c9538ddb00fd378e0c6809e9a9b01a40df93e70d621e4c37386db0d3a023c06a80cb0c92081415d80c1048e157c17585d104fe09e413b94090b860d440f38e548e6b06fc06586491c0e081415d80c1048e4c142af85d11c5d04561d081eb0172195c32a81b9022a353404786570caa07ac05c81b900d206fc6a693e70d561ebc34086b10f261b6c6f1825b04be1abc3d186bb01c2062439a816b02d2135c93c8e2d03ce4fca93cc0cb278a379c6e681e7280e375a6f1c0d5037e032c0348649254e01fc15d8ddb85860014121855f0ba2387a6a6c0d5017206fc6a692a7057636126a6c0b90196097c12d8dda8e6b02e40df80690c96192439a87930d624f9c08d8d972476145c6ca84a71b391cd60f580d50d0e353439a4ddba78e361a6a6c6db0cae19540f580b90372112c02180050196378c6ed825f1a99376e06a81bf019601a432492a704860b04161855f1c9a17441cc47358cae195405c81b9036e032c034807900fe020412f825b0e6a378c6a6d3c51c511cd602c80c30c96192491d8445089e376c0559278822b195c32a81eb017206e40c480d5022606fc0348d81011e03849f386b10d5e1e4c3d1869d0d7605a40b58115089637f208ac08f037e18042fa84d71c02079c19f8df5272a0dec21880c08173078494b80b926ba380205cc1d503be032c32b8649022a1cd405c845b08c6117c943866b0ba215d46de8e4b1cce174c9a4844b088e0f0c1558e271cb20e8c141842b15611cd6048808d012633e4136c44b1c2d02e605c8d4d03aa077c0df806904da38346d580d525ea030434d87350f46000c97f52f5858a0adc70f8d218ba6381a39acd4d03aa36ac06a81df1c1a045405c81bf0196030c034864b0c9a1a5c34d87af0f461a3436586af022e503406d83a107460614703818905d6348413f809e84db1cd405c8d4d03be06fc034826d00064e1c08b82bd25e909b639a8115017235340ef81bf0196031c06180690c961924326826d030a00d401b80db088a045c35887930d3a1cec06082bd057e09447268e550abe15d49858e4a8e6b075403c80d5268e033c9c48dac84db075403c826d284a077c136940b0312045405c815d1b9e06fc03480c10d3a34843c987350e360a0c13783891c45502e15e82b31c4509b608a81df037e01a413693891a42030415e82bf27d3174c72a4d21817235340ea81df252a06fc034864b0c0217d434b869b0d3a1ebc3d187930d021abc03f8081022e0374690941b17020cec1a2939b8b2e31ba690ccf1270a34829c4c15d1b9e075406a8cf1089650ec6df426d831205746e781d5037e01a404d80cf0e6a09fc136828701821a5c3d786cb2816081c9cd82268e6b033c08a80b91a9a077c0df80c700d2027c348868f0f461ec435786990236030425382bd057e392c72a8575082d045605c8d4d03aa07840ef81bf0196030c034864b0c9a394c6e18e1d01aa024415e811501821a5c34d87af0f461a3436586af281a045c1d083a301b6000c06e8e2d030a34fc1758189270a09fc04f8d12822b078470e80910186192c324864d288639c491d84451cd600dc1ea8461030a398473c8189008a107c2258d130ba64fa41418e2c8173353494b81d503c2077c0df80cb018e030c034864b0c920c2c05c8e011ca6370c06a8e1d01220af4a168de70086080c9c492df00fe1a043d787350cc2510c738923b088a39ac01c83c707aa095c00d8e610abe045420f840ca887032c324845908ba39ac73c94418aea17429c4c0b903c20c2c94b8e01285a09a46f340b9a52e02e49aecded252e34a494081df1bea4e240ae8dcf037e01a404882bd01821a5c34d87af0f461a0439c935d1bfa16a4702807f04d650de2e98dee9a5300fc0208cf7270a34a2a17c069008a10ac040535da52e4a046a680c300d2192c324923b088a37ec1e383d5094e102420f8df6a503192c324935c8173032c061864b0c92193494080b908b6118c22f92870cd617442ba8e67088a4d2422385d3006e00fc72c8e27030a10ac141818927d14a060ea81df00d24a0439a87af0d0250dc021942f288236d2a17d43700864a0439a87af0d020754034942f1b56510606a943f84d201faa1ec2c51c3d50bea1b92810e721e8c34d815d1b9e07540df806900f2024415e80c101aa4d1c6d6942f287716a4a1cc5d31b8950de94087390f461a6c18581d503be06fc034942d286a375c6d18091057a035406054338baa15d470a8e271b7a392c15e80d7276b0e8c17152818616353406580c7276a50cc9408ddf818601a403c864b0c92378c91d84451bbe0f1c1ea84a71bb61022a1ad42d1b9950ce9da942ea563032c06380c30c961924726923b088a392c01c83c7094e4ac412b542f861635340ea81df037e)))) (q (q (ReplayFast.packedGroup 6 0x1b743b9869f0182281e06b85d31aad1b9e08a8d5105760f3c6b894130172351432586490dce35ac26b87198b5231b2373c6ab0172351404781bf018601a43258649247611146b383c707aa15ac6b18045083e102c39b87390f621e8c332869b0036030406f80d51a32352409f8d5a879f04540f28d5104c604540f28d5103ce357c0ed8d490c0217d419f83cf07464e5439a8d57282a1aac05c8d45011e0b0406a81bf00d21b9c36e87730d3e1a24060843108c24d846b546e78582193411f837914590f3e08a81e51aa21aac05c8d45011e079c6af82c103b6352406a81bf019601a43258649079e09042af85d11aea15ac6b3923b1ad6117406086990f621b8c6aa83510b5209f2355c2051aa90f3e0f28115017235146a881e71abe0b040df86d90f461c646aa835107090c661a88d54822b06fc03486010bea044c08a86ab06320f3c1bb82c106260cfc1318a330dce49e40678a0703b6508c36c87a31b561c649e34a0786ee044c05c81e906260b040348d1d06a2281c11f82011c0e373467c93c103ee2daa503c1bf140d49e60df8313058249e291bc64b0c921174230941c8dcf04543558319079e0c4c08986010bea0ddc19f826314660b5491b92970626098c51983770cae076c1e186e6a52f193470e8351141948de03482c10626098c06b8dd51466023c05c81bf1a3a4ffc231940e9bab032c32485d10abe2f4e64b824494670b0405c81bf2732281e36c87a30e320e1a338c35116bd0f3e355826301720f3c6c781151b6a1aac08980cb074a375418c92971c66281c3388e550c92032c2e8864b0bfa17d4519857e8ce302e46c792f500d2192c32482c3246e090436e87730e7a19c472684d717a64a4e2d48e0ca46f192c324856b1c9628ce91d8e4d09ae28ca503c0b91b1e023c97a81bf018601a40fb83bd2556035c15a8dc91caa118c949827f1c1a281c1408d01266a375a6e4c2b5019619242e8855f0482325e91b82e2879f032c0898115074a375418c86ab01724d046bc8263257a4d2c05c8d79011e06fc06580690c9236c41d98dad01ae0f3c6e285d10abe0b8c37b87a30db24c3c6d543cf9b5a118c3318daa8633045408980b9019637241d283191b1e4d046bc43a583b6079c6da43198d56098c0658113022a37246ea83a10d564af494b8319056a0b0c9f492aa86334a5c18c831125ea038403483cf04821b743b9873d0ce2393422d83a48ce3030c32586492476111472583c7094e117c20843cf8196031c324855f0ba239542b584171c950e9664b808f037e01a4320869f0ce2030406b92ff074a006c39183cf07a21e763db879d0bd14a5e97a81bf00d2504494b823ea57b1aac08a8113019619349a0839706164af49a5c2b5058650e46d652bd80d206fca1192978dba1dcc35993e69bab394c9a08dc29b931aac08986010bea0ddc189833f04c6286a373c08f06260b040df80cb00d2076c9f386b10f261b6c373942304be36b46d582eb040a0d4413f82769a9b36740ed8d789a3b19345af46ab822a044c05c80cb0c9618042fa86490c9a36046d3934103b60cfc6fa8e010d561cd426b8dfd247637ec2538ded06a22eb239ac64b0c9a507c1bc8bb28d571aac6f646f98c962f52355c1151b4e032c08993411bea02e46c0864d06a22e6c0658113022a369c9a08df5057a076c700928103ee1aac6f783bd1be51aae05c8d81011e06fc061806901ae4b9c11ac27f05060a0467b93351b91045608a9297046a1aac37c830b276237ca37cc6ab022a4a5c11a81e71c024a049b280b91b0203540df806927ce1ac43c9869d018237b415f85d31c091aae94b81e7022a08d4700934b01aa06fc0348def04d608dc03f942f007e37dc2298cf6846f1a0434287af0f461aac36781191baa07ca11ac1e701aa02e40df80c300d2192c32487351a9a347436786d10f461e4c33486850d5e1b6434e86f9257a01fc12f8237046a361c716808f01c2030400d845b078e4ff295ec0d5037e01a40008003007e046495e825f046e38b406084a708b64d2471452bd818e01a495e8e071c5a0aec98784a70abe105c71352bd81aa4fc268ecd4d01aa01a468e86ab0f5e1a04379826300fe00fc02292bd27e30ad417152bd99f6114c7124d1d837e03540f781f30c9a1cd418583970cae07ac6a683c503ce02e468e825f1b0e38b40c585231a5e051c7154d1d837e03540f781f30c9a1cd418583970cae07ac6a683c503ce02e40348d1d01c2063495e81190dee37543d18d130d0a01fc02284531cc134766ce85231baa366c08c80dd028e347295ec18903ce06fc070818b031a04646ea8e2d1a2634fc15a82dd04fe4a226eac64b0a1a299a6a6c7350616079c06a80b9037e031c03493b11b16390c04780e11a9a37540218201281a1a043d786610d56006c08c83c7094e104c71c4d4d8172362c04780d5037e01a49f88e0b03de4af415d86d101821e4c22d845f0d264db471e4735817206fc6ed87351b0e362c1d98d4c8e6b06fc6ed80d500d2023c07093e727a21aac3588189031a1ebc3c98d4d0d021a7436d940d0e6a0ecca04540d80d2096c021807ea81333fc9e08dd4a78f0d441c153898c9a2e6a9aed35b0ded045632683a1022a0c2c1cb9296a5ff00fc0228d0108a6392297ac2051c194a5e05c81eb022607a46f1c64b0a2d0b5e0f68bb6822b) (ReplayFast.packedGroup 6 0x3046aa8e1d0d321a6c34e80e10f621e8c3c986b90d5e1dc49cc866b094e04741bc8baca733038426b85a50b3605bc0b585130a2a0d3c27d84a9094248329c0cd25037e192c3248679272a0c2c9c08dab25e2075c0ed8d551c3a03849ac84a718da135c335538186a248929b6c46103b6213a99ad23b1ce14c7669281bf252f0e946da8d8f1caa383472981d726c2357c06080e10d321ec43a1929725614b4e142920ca56306fc9b080c10d361e8c39c864b0c923934958923b0616392c2539358a597383405c8d25018601a432586490086080c00d8279078e37262d4939e822b04542ea4aa3a63a39bc22c8e7292d3394c0f28d5e8deb0a047064115822a02e403d8d25037e032c03486490ba215d437a896905660a0c6e481e704d6344c551844b0d0239c43d7944325471a5c0604dc984d61bd44b4828300f6032c32485d10aea2a8c37a896905060acc03d80cb0c9217440f580b91a4a06fc03486810d0a1ebc3d186970dee0304a1993b508b23404686c44b1c992a8e0348087285e109472c84531a1925a603d80cb0c9217442ba811500f238740f381e504d60f3c7068d55276a4d749c046f580f6032c32485d10aea045405c8d25037e01a432b8aa30556112c37a8e1d1c2a385c0f3826b08b20f3c94846f580f6195c55182ab0896032c32485d10aea045405c8d25037e01a41598dc903ce25a437a83a31b2a365c22c92e69b9301ec06586490ba215d405c8d25037e01a41358e6b1ce2116494846f5856601ec32b8aa30556112c06586490ba215d40f580b91a4a06fc034864b0c9a0f0c4b483a306a24b9c1708b9717321bdc37a84310f461ec473386850dc609ac2128277000a020a551c1eb0cae0b6c1e183cf12d20e8c13589e492d301ec06586490ba215d40348e4b04d6109416f86fb010e1dcc34446ab87460d44551411583d601ec05c80cb0cae1954324811508c6116c22f92fd250e19ac2e885751cce112c223934903720aac72c818d050610ac4b441158baa142c0f580b900f634940df806904d604540f483cf018208dc34b87af0de64ed4719832928590f3ea0582b71c1908de06092910d2e1ebc37993b51c1a0a046eb411580f609ac06586490ba215d405c8d25037e01a408a92a3074208dc1599416846f01ec95183a103c606fc03480791aaa4b4c11b9380822b078c0f5826b0cae19341e28397061604541598e0a822b02e403d8d25037e01a406086970d361ebc3d186810e721abc96593e71b1501ee05c81bf00d20f3c35581e303ae4cd408a8d811b4e37d47009281011e035406086970f5e1bcc03d8def04d64ed203dc5d300f5045603d86ab03ae0f3c034811526da370c06a82630ba638b41d18dc9040a38729b6d3350196192403d85d10abe1aac0eb80b9037e01a4131936d1af2035497e8d251b0a081437352fd8c96192422d845f25f94db613193350196192403d85d10abe1aac0eb81bf00d2192c047936d27324fa4373845b08be50729f4c0d70ba636b29ccc2051b554db60478263022a4cd4065864900f617442af81bf00d2192c2fe85f501aa15fc200923b26da0014102866b08b64b229b6c6e70482116c36a87af0ba61bcc9da8e28822b4cd4065864900f617442af86ab03ae078c1e78115037e01a49d38db525ea394c04780d526c24d9613186e6a6c3192c324845b08be39349a5d23b1c954cd603d86ab03c64cd416082b50ba6388a99ac07b0d56078c6fa82b7286d01ee35581e300f6347668e82c3058a37d268ece050582395203dcd1d0d56075c0f183cf00f638146e28e551cf2387c05c8d9f011e06fc034928701821a643d886e30d720d44102827704fe4a2c0b4816d0006135c739932b25ff112c68a407b9a3a1aac0f183cf0172192c324807b1c02394c6ce8e1d06a24bfc22e8461109f213c73852ff9c3a081405c8d9d011e06fc06180690c96192406086990d361ec43d186e30e7209f42d48e712476111473583c707aa15ac95ed4291cc1324e26b8e2880f7118c68e80b9037e030c034864b0c9201ec6e78d251b0a4bdc06085a92476111434d93371b2a0f1c1ea87a31b261ce4a14407b8d56075c03d8dab00f6324c06385fd0bea385493cc57b082d324e2318d1d037e01a404780c10d361e8c39c807b24f21a743c987710d321ec43a186ab03c6192c2fe85f50c8219342008583257a324c6fa8dfd09ae0f3421d8bb30a2a144c63585330b360d3c252849f0a42483295ec56b0c96385c26b8c6aa4f3030c034864b0c9210bc22283c707aa38446f6929f0cd501ee2318d1d037e01a404780c10d3a1e4c38d869b0f461b6439c86990f621d0c34b87af0d1a1aac0eb81e30186192c3249279247611141e383d508964af497f807b1a1a06349b652ff811e37dc67b8045031a028203dc08f00d215ac987840b00f6107c9958d04a57b01a46d38dbd1b724a7e2b59428a4f3023c23181bf24f2393494bc4d7087316a421c52798c961904324864d06a22ecc1c48bc109ae135426885a70b3a37f464c8315862a0c349064a338c9619243268a331b69347635581d703c60f3c05c864b0c92193406a80cf1af236d46e18dc519e2112c6d58a339b7e0d442d484d717611aae08a86ab1aa91b9e94f82408d5704541e78d712826354435580b91a8a023c0df80cb00d2192415d86e71aea17442af82630482)) (q (ReplayFast.packedGroup 6 0x383415f80c10196031c061864b0c92111498e83d51c91057e07292bd017201ec69280690c9619240b1815f1bbe07ac0eb81d91aae357c7068e55094e0afc62185a92561377e2d281e7257a169405b81e30c9634146e6c2bf188b355470e84a7188934162d281e3001601ec95492f1017234940df806901821a6c3d186af1ab608542538e428b4b062407292f1257a002c05c8d25037e01a47068e551b6a0afc0c5818d018234dc680869927824a243d88dd704fe199437192ca8a4302e4692827704f6080c6f58de70b52377a252d2f1257a01ec05c80cb018e030c3258649281e111498e83d51b2510ee6d5818b1a590d3e2ce85a7061d0856034811881cb02e469292f1037e01a495e923701821a743c987710d321ec43a186b90c9619043268d05281e505470f8c951c2e0f349b68dab27e208546f18e1d09ae10ec2898bb302d614542d2859b0a420d3c07284a5241908561e686990f621d0c33286970f5e1cbc34092f1001602e4692806903124f046e6804308a6384420f843507da020c0b082150035505695e8d05281e02e469292f1037e01a491b80c10d321ec43718351283609dc13f9414a8374af403d84010196031c0ff85fd0bea15e41285415a57a3414a078351017201ec69292f1037e01a491b80c10d3a1e4c38d84010016032c06385fd0bea15e412a82eb06160e841c1541387420baaa08c64b0c9a2ecc5d684d7094e35aaa07c0b92813373c9fed2f71b3d4fee2d4843aa7e336ac05c8d850cae195467c81b9031a4eb46f18e1ca7670de40f753ad8c96135c4e4536d837e075c0ed8d551c3a129c26b8514a46f0af4a1e4d05a5e24af405c807b1a4a06fc06580c7018601a43258649085e1114223844b1a0a387c70882c5263a0302682c03925e202e403d8d25037e032c0638069057a030491b931d1b2634141a8803f26da4cac0eb8db8a6db1934a188d62a63b1a6c3d18739078e00e4034841f284e102a91bc0b900f6349497881bf00d20af4060869b0f461ce406580c7263a076ca139236a63b02e469292f1037e01a415e80c10d2e1ebc340931d26da36e298ec2bd25e202e46928069263a07946ce8e61275a344a98ec2bd25e202e46928069263a358c6758d45275b0114995531d817201ec69292f1037e01a415e80c10d361e8c35786970f5e1a0406580c7263a4e066c9936d808a107c040531da7ce4c5e185824ea5e34af4230845f1bc639e295ec5d300154a1e2228e169aaf0e9472981d91b85262e9548e42862f4aa46ad400b80f602e40df80cb00d219240058d87062e388c0f181e7015e355c71685d11a9a03842af8e27084a117c25381192466103a18bc07b0016381c05c8d870196195c32a864d06a20c5c9828e2f1a9a389c212845f08b238b471481db089636b40dc8cfb031a262a732c5a9086d3536324944088670af41a88017003205bc219827c862f02e4692800b1c0e0af40df806901821a743c9871b0172002c6c3807b037e032c06380c3062e378c71643179c0e0af41a8864b0c9219345d9838909ae0c2c7148445022b00e4127400b817201ec69281bf0196192408a800b0ba2157c2ba8317056e4a1c0eb81db1a9a399494bc26b084a2aba732c0b91a4a0adc0df806901821a643d886b91b2a39ac70a8d6706a20384135816f2522135c14193491ccd353605c86570c9a35346ca8e6b1c2a116c1a88e672692112c2238283055639642158aa49a9b02e432b864d08be11646a68e1d1ce20d44212844b1a260aac7325287862e0adc32480cb001601ec2e885750abe045405c8d25037e195c3268d791b5636f41a8826b084a2abc22c8dbf08960aac6788e6585062a92557c069262d0c5e005807b019619242e885750abe045405c8d25037e01a41d283171b5636d46de8dc30566078c212845f1a92030425393fa862f04541d2800b00f6032c32485d10aea157c05c8d25037e01a40eb81d91abe0f3c7258e53084a129c22f8677081d002e08a80b900f634940df8069015e0f3c94b831700f602bc1e781150172195c3268e65155e002c6bc8dab07864a0e1a88b9a955f1174557400b817201ec69280af079e06fc03480c10d3a1e4c38d8317070e0c2c1c286970f5e1a040eb81151cca002ca1a804304ca01fa005c0b900f634940df83511b9e09bca1693b30015399605c807b1a4a06fc0348dc51c3e4ffc0ed8e79250e030434b869d0f5e1e4c379871b07064a0c132828105b90c5e03d80af079e045405c8d25037e030c034864b0c924c7418b8d9f1b8a4ffc0eb81db1aea39e4070928701821a6434d87b10f461ae439c816f09ae39cc91d84451cde0f1c1ea84a70812107c732431780d202e403d8115015e0f3c98e8d25037e030c325864927024bc42ce85a90b4e2abc060869b0f461ce418b8d791a9a365c0eb923b088a35146ca83c707aa129c9d68408a46f030c034864b0c9239c491d84451cd60f1c1ea92bc955f192c324923708c64db218bc3510c9a192c5d98115017201ec69281bf00d2190406086990d361a743d887a30f261ae439c871b07120c2c9f88aaf03ae0c5c070816909ee0c3c2358bac955f195c326942d1b460a9c1408aae862f01eca158d6a861f0c5c187920ca7e3030c2f6864b0bfa1924326860f19322eeca16844507e6156a978cd25037e19043268dab1b0a325497881d703b6) (q (ReplayFast.packedGroup 6 0x57c325864917fa114c2158e48882b04540af80c70c9638545ff841307a610ac70841f79a9a174c713415f822a03940ed800b019e076418b934902be343c0b083510c9a2e8c229842b1cb9057e08a80e503b6002c06b80cf082a12940b081d9062e0d4426b85a90016076c0678d130c9219345d084530856398208ac0e503b607640eb800b019e192c3268433022a07dc350815e8a2739e42538d7482bf192c3248e531abe395468084a70896057c62141f78c96311208ac0e503b6075c0ec800b019e035c13685130b4a0d4450381f709ae04547164a07940e28ce2258d12940f1934a1841f7a82239c208ac00b019e03940ed826d03b216941a881d70a26038421980b30172349406583cd09ae39e468985a9022a379c9e081f7278916967298d0109ae3432289cd39089633aa136ce1d19f2135c136443381ca076c0eb81d90016035c325864d140e10cc2e993f31c5a129c5d444338016035c07281db019e10562e98cfb1c5a112c64940e58016035c06a807b1b5a03949548db081cb002c06a80cf19e2112c6df80e50796114c6dc40e5801603540678cf1089636fc03d8dab01ca37142d480d71b5a02cc05c8d251b6a28cc1a88dc303ca352407081151b46081c1508414822b01a40218203277609f2072c00b01aa4fa2005c07b0172032c325864901ca002c6ca923b1a9a503a005c0e5001602e403d8d25037e032c03481150a26075c0ec81db1a0a169406086990d3a1ec43c986b90dc61d0c3b88dcd1a9a19243258dcd247632546de843301c205bc1a88d569b7b35d46de8e54992b192c3208649192a38343358d551c3a387c9cc8c6c9b9b359c70a8e4b1b7b03841a8816e92d3001c04044339abe35ac21993fa8a27378c03d8513257a032c0728d05016e0afc00592a91c15144e95e807b001603942d28115017234940df80690182144c95480b71b7a382c324864b247602e469281bf00d2030434c87b10e8604544b493fb1c7925a606389689b7b039471c45138d3a1e4c3b886990f621d0c37186b91a4a06fc325864903d2144c0b6816b002e358c1a88e4b1caa48ec9fd8e4c9ac71a643d88743086a19aa289c1bf0c9619241a785131a7e392c91d8d578872393269fc64b0c9a1a861a88bb28a27371472a928b06a209fc0b7801504ed0d3e3258dab0876387428981ed276e2f5213dc6a101810456072800b017201ec69281bf0196031c06180690c96192413d81d703b2076c18b8d0502c216941a880c10d321a743d887930d721b8c3a1871b257a045491d84a51a720d3c0708168869f0d4432084f705ae39c464c84d5244a0d3c1c44d399ae2135c6b544a59cf2135c252411582c20d4432586491cd6135c7338389088a0c2c08a4d059a0a0af415f8e4b1a9a3952682ce0d1c2a353491b4969878e104a290d237259509ee6f1827a85af10cc732427b81ca002c05c807b1a4a06fc034864d02c2169416b81e912d202dc15f80c10d2e1a6c3d787a30d961abc13d85211ae237ac6e1452184f601ec072816101720b5c0f48969016e0afc00585a51a4a06fc325864909ae148491d8dbf257e35aa290c0e5017234940df8dbd257e359a13dc0b900f6349400580e50b4a06fc034816105ae07a44b480b7057e030434c87b10dc6192c324818902c6148413d8e6a8a43058c0c480b900f6349400580e50b4a06fc034816105ae07a44b480b7057e030434d87a30e721a643d886e30c96192426b8d05247636fc6b5818b031a34e468793c1251209fc2904d0589ae36f4733818d269125a6005807b017207a495480e50196353471c42d780f6002c07285a502c202e469281bf00d2078c18b8351057a030416b86990f621ae43718169002a09dc13f80b91a4a06fc03480c10d3a1e4c38d800b0196504c1c245a58c9619242e994211cd6510c99a42d7831203940b081e3062e0af41a880b91a4a06fc034864b0c92030434c869d0f621e4c371871b257a0b5c7358e7904f7370c91d818b031a39c469f8d130b524a2413f827a85af0c5c15e83510c96192426b84a5070a0b5c6de923b14650b5e32682d6894b192c3249284862f192c3248e4b1ca648ec26b8e4c82c319ac26b8e1c81cb02e469281bf00d24af497880e51b3e361425282bf0181057e2d48e4c81cb192c072815f0c9a2ecc6f180e512d24bc495e80b91a4a06fc03481e9016e058406082bf256203846aa416182c203946b1416181ca25a497892bd02c216940f392b11a0903964b480e5257a192c32481eb03b2355c7068e551bbe357c2538e4d0b52135c621415f82be25a407292f1257a02e469281bf00d239dc18b80c12602192c0f48dcd016d0c5e4b480e5001602e403d8d25037e1a643d886b902d6038418b8d5e9cef057c4b480e525e24af405c8d25037e01a40b38e7701824ac4980c1e72597383415f8e54a56302e40df80c300d2192c32481e9016e0afc6aa8e1d094e135c10a8e170d6211143c983c707aa1cec204841f1c2139de32585171ac71a6c3d186af0d2e1ebc3658969001601ec05c81bf00d219340f492a91b62358c6f5c1ef1cee4f9a6b1c96925e201ec06580c70186192c3248d7109ae35ac222931d07aa358a4b4c0e525e24af405c8d25037e01a408981e312d2383472a82bf01821a643d887431bbe4c047264ddf817201ec69292f1037e01a407292bd1caa) (ReplayFast.packedGroup 6 0x1a4060869b0f461ce464a82c90ace1bec2b58766992b03941f68069062e37d494f8e48861f192c32482b10bea48ec2fe85832842073404780690c9a0d4418780c1019e4d2497f8bbf0ad64cea187c2b10bea17f42c181cd0c9a1a743c9871b061e0e245df8a2d0472158c6fd430f8d3a1e4c38d85f50bfa160c1878e048ecf1d9c6f9456787da392c6fd86631c4d135613884d180162ea2187c64d177e0e2411c8a2c84570394005864d04560c3c0b08e0d059a0e7c1cd80af06160cd41d083b71aaa36ac07084a727a2058c5d643ed816e3952187c22b0c92192c138923b01ca50840e6808f00d2387c6f68e0d05860fb426a931b061d0fb60728e1f1bda0b0c1158e0d04e202643258649059211141ea8566861f1abc005864d073e0c2c96b8d5526fe382a115c27101320394a1081cd011e01a432b864b0c9213441588445007200941e383d5061e0b1c0b08e111c0e011420f80d704da030404d869705561ebc346872f01460fb467a85490455169e2258bfc861f039470f84d5061d1346138809901ca50840e6808f00d2192c32484d509a201d40b092370182111c708931d08891356067826c89a303941878e1e882b00fc051430f81ca508404781cd06ee347403480c10d3e1dcc3ca81611bda15ac2e4427189ae0394a1081cd011e39cc1388e17061e393416682c9082a3252187c4d71c2e09c415880e51ce6326426884d52842073404780690c8219243268351178216742d38c97058e38a406b80c10d3a1e4c38d8389070a0e8c6df8e3d061e04cc69c4c9781ca135c7398e1706a209c41589421039a023c0348dfd062a030406a8dbf19d60c4c64b8d3899d70ddc30085f50c9a2d7c45fc33f02660ce218ac4d71bfa192432683511782169c2ce8c9909a213540e686410d3a1e4c38d831507111586060869f0ee61e542e4427181ca135c73984d109aa50840e6808f001601a43268e17057e22fc726839f0616105406086990d361a743d887a30f261b8c35786d90e361584138441581aa035c20a8dbe917f385c3268351118622fc0664c97826638f2649ce730bfa17d43268c92992b37f4714866384be198a649c583267e2efa138c2bf001619346fe8c931c9a0e7c1cd830b04e1324e6fe8205057e32640e6808f0c820d4413b827d071216f42d3831484e301a494c825f1c7a0ecc71440e5811e002c034864b0c9203941388c93013248ec2228e6b1c3a0f547308045083e112c68980cf17520ac416582cf1c5a3804141820504be09dc041935b0dc9324e13880e5011e01a47388c9305620b2c16782d11c5a38047298e1d01ae081412f81cb192a39ac64b84312449325e03480c10dce1a5c2af87af24421a049c58e60992b11642b486e6992709c473880e5011e002c32685d31c5a09ac70e8c9325c201cc40880cc99270acc13580d70c9217442af8069188a39ac6a68e01040a4c3c37386d908621e8c372827c988b035c22c92969887097c64b9298940f0ecc7214561866a4f9c69c4271811e073413882b105960b3c1688561062e388c5e98df48ac309c426884d509ae0734072808f0c9619242b0923b088e281c212842b1cb11bee034845f26361bea5fec0d7019e33ea37dc0690e721b64205841f1bee3894102825f0481159e26b81cd011e01a41368e070cd637b470880cf007e117c12f86fa8ac30b3c16582b100d2190464c8e171c5237f406b820504be173c5e98e6724423974022842b01061a043d786d50dc24c3c11f82770ace158418692d297a7035c22f8569252d1bee20f807b80f60302138c4d7039a023c00580690c92193413885d10ba6157c5d48e4d1c2e38a41cd80d7056609ac1d082e30dee1bec3d187730db21a7c98780c11bfa117c6a68e669753192c3248ba8940f19345d146aba48a0ecc93f4415876e38a2138c4d701ca002c32586490ba2157c20a8ba90016174c3268e2904d609c440780cc84e338a432b864d04e1105626b81cd011e19ac1368d2108be033c15b929684e3025468782ab0506210a0b3cd0f0556059614186aa81cb058c0b3827101ca059416884151ca505966b8800b0c9a1054729839f07360c2c1d093d11b864ae472140e582c60594047806901ca281c15882cb05a2169470693611c46033c01f82832652027a503c00b0c9619245038ba98132111401680cc940f19242e8855f0ba6039426b827102ce058c0b2808f0016193469c8e4d1c520e7c1cd80d706160e849e88dbf2682353470b8e670566117c94b443385020b6a072c4d70c9619241a880e5004e00b4943427184e2105472982d126fe390a20ac3511c3909c6039800b00d2192c324864d09ae0394138831705a20e7c1cd830b066a0e8421985d12476174c2af8dfd04c638a406b82b517a509c603980e509ae059c0b18165011e002c034864b0c92100422f84150866169472680cf007e026422283c701421a4434787a30f6219a434c801b04e20302219c5fd0bea192432682d1073e174419a857e882b01cc0058e171c1a057e04c811585a20332072c35102c20d4426b816302ca023c005806908be385c1368099019e00fc06680a105624ca205cc57f0ba101ee34d935b0105002e05c800b01ae033c03d8d8719de112c2e9940e80f7057c325864d176603940ec80cb00f6002c06b811503ee10541a88e55019e4d2472685a91a02))))) (q (q (q (ReplayFast.packedGroup 6 0x37aa37cc7350df12b6e05c843908be0394716484f87461be23b3c64b0c92213a11ad3051c5d07de05c82350cd6116c0fb423588be07de0728e1c817310e405981f7017208d405787670c96299a11ac0b903ee02cc00580790c961934168839f046a01d419192eb103e033211ac0b905a210e4005864d03ee08d41598adb07360e842e08377011e01a46758e0104d60734a0b4adb83ee08d4159800b0172199e326851585a20e7c185839b07420cd60348c42846b002c05c864d05a20e7c1858069175208d46a68335261238542128dde846b07dc005843901720b4413586490ba2157c5d48e170c9a0e7c18585c106ee023c0ae80691bda33ac9c18adb0cce4b8a05cc0b90872175205cc235011e07dc21c80b9079e19241678515192a17442d2855f252e392a64ac2cf00ea22fe059800b0c9619341a888af0199145616786490ba216942af92971c2902e628a8235011e01a405c8d1d01821a7c3b98795117e38146fd80771c4922fe0fb80b30d57192c12f8a668a2b08d4047806901723474060869b0f461b640fb85150d560d446fa83ed04be15ac98746ab816636c228ac0b3017217d42fe84010b0608d404780691a3a030434e87930ee2192c35580e50a2a3802355c0b3017217d42fe84010b06192c6828e1e817308d40fb8439011e01a405c88bf2816030434b87af0d021aac7258df504be081426a92212716392245fce0d046a07dc059808f00d218042fa82b701821a5c3d786f31bda097c17193b50e6a22fc6d542358396070464a8bae817302e421c940b03ee02cc04780690c96193406086990f621ae43718dcd1bea0d44457816f02da00540c4823504ed373634d87a30db201a412f87198ad24c3a05cc40103ee02e470681cb084a378a0fbc4390166192c3248dcd03ee38bc6f38df70e32381a6f3c0af1bcd388622582aa83ef37341bb8439011e002c03486490c9a1704168839f0ba2381c185855f1c4207dc6f78ceb04c60aec71681cd15b5388600582d10c921744326839f0bfa17d4200857f06463882712c5c90abe105a6e6c439016637347034e1186a20c4c5aa4df78c961924981476784be1d9a6f5d3091c59379e20085f50bfa160c3258def1a0a38ba6f1c08f00d2030434d87a30db21a643d886b90d2e1ebc3798681016637b4706825f0106000c002816f047e0de41714ddf8802387470b8d55079a4b5c25386b50e7e10226e6cd3f1c4536f69c182bb1bdd10e621c82c700ea02cc005864b123603326dcc3cd27f536c6325864d176534862538118975f072c0e68e528d5702cc69f443988721934164800b073602cc325891b0d552b6e97680c092230aec94c44398166002c32586491a4210e42e9938f121e4d2a21ccd210016192c21c87438a3e394a21ccd210166023c00580690c9619240e685d31a3a0fb406086990f621d0c4878e4b247610e4726490f87da37d432585fd0bea192432684010ad6160c487891118d22ebc0668e0d05ca09bc56d4d218166192c3268d2117660d446f64d218ba6348403b85d30bfa17d493c4da3831a4eb2690c0b30c9617f42fa85831a423414059864b0c9a1a8470f45158a2a31ac2038bfe9abf1cdc6abc7b10e853486325864d17660d4470a443988723832686c5831a0b15ac6354ceb87da0b44005864d0736192c32b921d26ee0f1264cc0c125de046264bc0c10d2e1a6c3d787a30d021ce40408007081132563258a32817317f42fa8649056202e2519d21d1b69281e32586492549262e2d48bc092d30c4c45cc5a916b51bee03a93d4861f17f42fa8649061d0b5e35c86e30e860b5a2d2c2cf1a99159e1d18b9889ab01a42af936485af072c04782d6861f0b2c05c40b381ca02ca138c313254d08ae15b82c11bdd0396325800b0a3d02ce325864901ca08ac059923b1cd622e426a82711ca60c3c97081c126210c3e73c85a5057e11840478069040a0c3c2b586fb0dcd09c626a808f039609c226ac0cf146509c673c82bf0c92192c91d8e6b08c201a406086970f5e1a341388e2d0896135468942718c92192c91d82711cf239ac23082bf00d2030434b87af0d021a6c3d187390ace39e4735846100d238042b58969081522e61158e1c8df7097c71642718c92192c91d8e6b083e111c73040b381ca08ac73c808f001619243268e7104e2035406b80cf1b8638b468983b7012a394c70e85a906a222e49ea80b28b4f158c5de40b39c3a02cc73c8e01040a09f437287a30db2159405980690c921934987807d174113462b58bbc84e303941158e791ce209c47298e1d0b5213442d2ce01131602ba268c22b0c920c3c716825f15050c3e005864d0592281c1cd427181ca08ac73c845d011e01a40e582c501821a643d886b90dc61d0c16b8e1c84570394005827104560c3c26885a7019e16941668ba88b4f08ac0728271061e13441f682bf28420734047806901821a5c3d7868d0b4e02bc71184d50b49169e138830f0acf002c1638ba889a30734047835109a20b1c2d380990c961924268844500720b1c15e942100d203042b3869d0d3e1e4c3b9871b0f2a0e242e4830b00ea157c1294567a8420af403480c10d2e1ebc3468e2f25fe13561418414861f08ac13880e509aa0c3c2b380cf0b4a0b242d3456781ca09c411584d5061e0fb404c864b0c9211141ea83c7056248eca1081cd011e) (ReplayFast.packedGroup 6 0x16a41f682cf0e861c640e881c31466394a38cc0690e3203023a1c4590b4a392a38cc0690d361e8c3579317022d144e049807d01ca4e9c6c7864b0c9a025c005818701d234dc96181890d562ff49c38e23258a1a0c3d8868f0a26070c6da92d901423402289c6ab01ca388c03e8d8f0c96193404b800b030e03a469b8bfd258a1a043d78697056a024c03480c108b61d0a072c6ab00fa002c32580e50a260f3c38c8d2d0c92192c91d809900fa002c3268de70c92192c04c800b0c9a2a8c222807d001601a43258d871a8a34946cf80d708c2030434d87a30e72281c1e383d51b26107c20484a70a3e3672551c07d00d24a546c38d251b3e035c23080c10d2e1ebc3408a0707aa4e0238cc075059e25aa289c6ab0a260392222c187006e1112289c22b099f1924325923b00fa002c0348a07006e0f549398d931b0e36546c08d85008a107c06b825f01061a043d786d50e31039603e8dcf099e378c94a8d0d099e03946f1864b0c9a025c0058187006e144c5518ba91ccd310e28f8e70975301d42094aa3899e03946f1864b0c9a025c005818701d200dc3558bfd00fa373c26a92370a2601a40498aa30182116c22e927c954701f46e78075154616a42098e1495471a5c3d7868100d23504020826b00fd039603e800b0c9634b435584cf0a2634746f18bfd252a03946e68df681cb133c68e8de318d20394621473584fe0b7a289c4cf0d5601f46e78de3252a2ff4686864b001648dc28d85128b470e8c0f745139bc6192c32680970016061c06d929508022a8c03e8dcf00d2168c04980c10d361e8c35785ab0e6a16a428981188e6b01a46908e1c8b5732546ba45a380d2385c6b58e710122129c64c44d59c52381c2d48e2e899f01f40058ba9099e01d416785a51b2a134e04b80cc899f3724005864b0a3e1aac2678bfd045601a42698def1bda34a470080912502030434b826b2575134e3558ba9099e025c94a800b17fa192c3268187005200dc11584d304be168c2d5841909aa09c46b545ab84e2359a26ac205012201a42af84d5261e116c36e8d710ee60c4c97d44d38d5638a4713809309a610622d1c2711aa9134e7038735040a1352267c22b00fa002c3258d971b02147c03e8d85040a373c2d185ab0126361c12f80d7192201a432586410c9a07dc6ce92fd0dce030434d87a30db24a4494c826f0c4a0c345d984d3099e48325d4c00b0c9619345d48097030e00a468c8deb859e033268ccba9252a37243558bfd045634647148dcd9bfa35ac12f82709b9301f40058d2f8c9634b628f81f697fb002c06a80d7260e2ff268cc3cd08b2024c115864b0c9a025c005818701b64a5403480c10d2e1a6434d87af0f621e8c34086650d5e1b646228d191aa24d5408c4d198c96193404b800b030e03a406d929500d2081400d80411a5e346412f831325313116325864d012e002c0c380e91c0e34b49628dec97531aac03e864b0c92361c6cb82b701262ea416785d10abe31140e281f7243a35e25d4c6ab00fa361c005864b0a3e01f46c08093056e07dc5e98d9c879f502c1e78e068d5701f46e7800b0c96192432685d30d56363c1f68097030e00dc6e48e0d0d57174c00586ab058e10e45d446ab80fa002c32586490c9a1aac6e680992476379e2228d95006e061a6e6c6ab0ba63474005864b0c0217d46f1929508720cfc28f864d252a01f46e781f7188631a43358dfd1ad60c4c5af826f05ca2a82634c64b0c9a025c005818701b64a5403e8dcf00d2024c22e85a91bda355418981170d621e4c34e80c101aa033c6d592d919f1310e03e81f70c96193404b800b030e036c94a80691c3e39e4634809128421ac43c9869d18860302355c00b0c96147c2fa85d30bfa10042c18d1d00fa002c034864b0c9207dc355842f0132111401b83c707aa49cc6c98d9f266e107c230840b127e1ce43d1869b0182033c2258cee8d5717d42e985fd0802160c68e807d1b9e18045518de3252a0cfc35580911bce16a499f8e711b9a35aa6f3c64b0c9a025c005818701b64a5403e81f71aea144c702831326b2310e06a80cf188510e6325864d0871378e03e94089bbf35549e88daa975301f46e7800b1b3e2ea497b4dcd894e315a355c5f50bfa10042c18a250d553536189866e98d301a46ba8c691c0934360e78d751ad632562d48d5498d30c4c08b4c439b8a4b6468a4a259c3e15ac6f646ab9bda35541898b8e8d430b046f64439812e061c19ac029019908d6966868083ef073c0e98d71252a3672059cdf507da192c2fe85f50c92160c725856b18d102be099833e80fb02cc3258a67015e02cc325807d17fd02e632585fd0bea100468640af816610e405c81f7066a02dc05782350d564d7a19ac1f7017210e4059800b00f2195c325864d0b820b441cd839f07420c2c3508ba9066a01d419183c5243a033439a92eb103d0cd61bb80bf19d61cd419a92811c011cd6714845b1c591a8616885c106ee002c5d48e1708b633ac70e41f78166192c32681f70d421cd245fc3a3172d1cd605c873528420394729473583ee02e4005873500ea16941678ba9117e392c22c8e4c8e6b02e4005864b0e6a4d843a1473580164c24621864d0c9602cc0fb83510e6a380412f8a24988702e439a928104be07dc1a8864d0166192c5124adb85062a9a39ac4390172002c56d8df708b6)) (q (ReplayFast.packedGroup 6 0xc3c70b44a582c2002c28a8cd4880303449954161817205840ed86010bea129419f85d3018e144c93a84008b4f01b4a0344018c0217d419f85130cae1954324864d037210041a885a70b524e544c78b9927724df22d3c64d1c0a371468a8d750626160e0c68982880337b467c8d551b560c4c0c6898882c318042fa84a5067e174c059840102c11346005864b197632949118313170105860b083510d42160a0b0cded1aaa0c4c0b044a58ba602cc20080b903ae0794222932309a2014425244d1818e0222252c4d106a234fc324864d09ae12946e18d130b5206344c745838c9619243268b5b16aa16a425244d199f236ac6d18e1c888b002c9118d3f197d0c56189830f8c9a19c2059c0b9061e0c5472683ed252617d46fa830f07da392c2b5800b198e17f42c186570caa192432680b3177a135c0b18e5313b638cc0ed8319828606da18ac315061e324c1a88e16862b0c3c2fa8601088a0cfc26885f50bfa160c324864d062a0c646fd8ded06a216a42d344d18bea17f42c1864d1c0a35d473783130ad24ffc5ac44458bea02e418786570c02075c0f28445026e0ce41e0807d0df10c66189831909a10c56324864d062a1ae61a888b88a27002c65f83510a251aae015866380460222222c5f50bfa160c005864b1976338466892231a090d3e99480a2817302e41a78d2f1b1d0d3e9848bae8173002c32580b90ba6170c1a784450cc6331c72683ed0b5238cc0a4851f062f002c663840100ee192c32483170112014c028931f26fa2712331c6010bea0cfc32683510cc637f46b5831316bd198e1a886010bea0cfc32586490c9a198c3558bb10b5616a41898e048d57198c325851f0ccd1a8669f866789ae34e41898e008cc70d4432586490c9a2d545ad84d70b5249f2222c34f0ba6170c2fa800b0bfa19243268583088a331c7268df51c960fb4038856b0b5202cc5de816313b64c7c04444458bea174c2fe8583069e170c30080b9067e19341a884451bfa35ac739933f06262d62222c34f0ba611142e144d18c9219341898d671aea16ac2684513801619243268cbb194a25a4670434f8ba6170c30085f501720cfc3258e0d1bda355418983150802147c0b0c64b02c22e0218ac5fd0bea38542c18a25171d039630085f5067e002c325864d1976329466392231c2102e605c85d30b86144c09880b90ba6170c33193090802144c072864b0c920c547268db5062e0fb42d49323069e27140c68d00862b4c2420085c31a4a199c3508dfd1b7e1d9c03694211a7e0c54060834f01a2343a350c3512612192c324864d08ba16a445b8bb109ae0b5c6e187b10d320304068834f1a25199e9848401094a34fa331c513026217d42fe85830a26195c32a86490c9a198c7268df51c960fb4487856b0b522ef40b1932113b5198e1a88c93088b192c28f83510c9219344c584451cf1170e9fe86788a2b04dc71e45138016192c324864d198e335467083510b522ec49849222899f04dc721444586a2135c6d840b9801632fc0988e170ba6387c22e8ded00da002c65f8d8501ca34946d580b90182034467c834f80a201cc04440b98c96147c34e87930ee21a643d886b91c3e11746f68e1d09ae0d3c0b580b9002e358a072c0e5057a0aec6fa40e58d42383205bce3d00fb135c721400b816e039403e800b154502de07286ab00fb002c32586490c9a145404c844500fa3614289807d1b0e360412f86490c96145491d842f01ca373c2fe85f5099e02dc2c19337256a27b422592ce899f133c05880bb01ca002c33345158c96193428a80970016061c0108035252a144c072807d1b9e170c05b84d50cc64b6496782db044e33d2354c7930d51198e267807d1b9e4dcc2d493748b87039400592950c961934168839b073e4d041d0830b0a3e192c32680970016061c06d92c303124a5426785c327a207446e145c39a92071c6b845158a2601f46c08d8700fa133c05880bb01ca002c3268de30a2a3612267c4cf1752002c0728663099f170c04c800b0c96192432684450b86144c03e8d811b0e0ad426745c381ca170c00582cd00ea134c5194ba980160394551c2cd087128ce07285c30d57002c331c64d059a0e7c191807d1b15170e07286010bea170c331929517fa19ae9ee938d07660cf2331c0d701aa039403e93bf1af1170e072800b0c9618042fa864d0b860ac41cd839f07420c2c3318097252a4b0c0c39341067a062406d83b31b7a377a331c64d01ca002c158839b00fa360415a93971b0d170e331851301ca01f46e7806900f2193435580b709aa118422e935f0b8619ac12f8a2d04de4cb2355c64b0c9a1aac04b800b030e00a408a80e48cc7198c04880931c2d198e03e8dcf0a2603943558a3305a2135405b806901821a5c3d78681188a16a43318dfc9467192c32680970016061c06d92c303124a54072806907360e7c9a083a10616377c04880c10d2e1a6c3d787a30d961abc0f781171a911aae28980e506ee01f46c38d971b021aac22d845d19d63672355c25f00fa365c04980e5001601a432680c10d36378c6c287a305a21b6499c839e8a27039403e800b0c0217d432682c907360e7c1d993a30679039603e800b0c96192432680e51b1e025c0c38037273e01f407293a71b1e192c32680970016061c06d8029006a1aac5fe8dcf0126144c6fa8e0d079e) (q (ReplayFast.packedGroup 6 0x18042fa8165040e058412782510676157c0f981390816104425a8d9a82cb361c6c286571afa0a9c140826713c905862d28d9500de0b3c0058ca900ea081c1278143026e0c2c9b840b7817202ce0598e33016605840b240b382ca059c0598149026218042fa833b0df24c3405b40b382ca059c059884082cf0594986844482cb02bc69280750016195c324816502ce331c7268e231c1a09b41f685a90112014c02a8051263e0a9c67a937d12e109b67118db501b207040058cc7079e192416785a50e86392c03783cd01821a6c3d187390ba2157c205841d24ee39220b3c65702ca0f0c32681671c5236fc70b83a3250508de03a808882cf02bc0b286570786059c03a80890caa014402b845682cf002c3268cbf198232c4267835102ce0e8c2d28cd108a62e5420e8cca82cb02bc03a800b0bfa17d416385d30166059466340b38ba602bc1638075001617f42fa80b319aa05961368164816702bc2e980b300ea09b4163823684db02240128412846f01d42fe85f502cb15e43318250816714841638075001617b42fe86490c9a338465f845d0b520d4416b87b10f1e02cc66885c50abe094491082071996155c65a8551177102ce22e85630b8902be05980af01cb362c0058149195102ce0578d970166363c1158d870cae0f0c6bc8d8f1b0219e40728431109d039604980d9038a01b41d192e71b0a002c6548071050649d467740af815e0c3c07241618016052466340e5815e02cc726808f1b6a0704072938f1c66388c6da80d91bea01b415a80c10d321ec437183ed1c1a0ad40058cc70cae195410285a904f209fc1418d0106324c92072ce231b6a03646fa82b500da002c663864901ca058497c8dd704024c2406585d10abe090436a87af0de61bd416f41618016331c0388259011201546eb40e59b6a07040478e5308b6002c6638e2301b201b415a807104c208dc02a8088815f192c136921d04da02bc0058164815f039413680b3001602bc45b8cdc815f18042fa84d702c202bc37c40e584da02cc0058657077e03940a48cd481cb02cc32b83bf01ca02cc32b83bf04da18042fa81d704ed039613686010bea039413bc33f02921342072c277012a039405982d300e6033213bc27704db0394059822b0cae18042fa83c3074a09b46fe8e291b7e01b41d180d9062e39c40f2833f0a2635aa136c3a50166039413681e50c0217d419f8657078608ac324864d094a13546d38dab1b8a352418986b889ab1be40e5808f074603649ce84310b5601ac060869d0f261c6c26a85a91bda144e1898b6a89ab072c7028e1f06264f1a252c6490c9a13549f99402874b195c05983c301ca08ac32585151bfa38a46df806d0746036462183179b7e072c047864b0c9a50840608bd517361a5c0b187af0d9607ba18ac0950199059e00586490c9a338465f8cb10b520d442b341658ee23352072c0b30c0217d418b80e51bfa385c0b281d7067e0c546b54165801633540638657078636fc93a816681cb0c5c30085f50c9a05940eb81db067e09dc1d2835101ca052c31b81f90df2135c3338e7516ba48045a943a5818e002c93a8cbe84ef02cc35084a50749059618b80c70166195c30085f5078609b40f2833f02ca09dc1a892750016193465d8cc1196232941d18313169d09de0f2851282cb195c05983c30c0217d418b86490196174413681e5067e1be42af822b0396023c32a864d055606e428983510b0609dc6d3816519ed09de036827704c24c3a13bc20500da1b7436c87730f461a7c372827d04ee10c4141937b0181160e30085f5067e19346f78dad2556160c67d45138456381c6f68dab1aaa01b41d180d9062609846ea44cf8cae0aac0058cbf099e3302136c65701660f0c289826d1c02135c33843178166002c18b8cd50ece1dc60a48e3c8ecf385c1a88e290cae0f0c6df83a32711059e70b8e290cae19340b34317816614543b38771062e192c90e84d7116f052472148418cae05241df47718c964874059800b01ca488c0998160894b0d44059822b0396023c32b864b0c9219341558771094a0a0c0698aa710822aac26b84311c02030410294008ee3002c325864d24462b6c64e43a58c9648740058cc1074a38b23b3c64b243a1a8670e84d702c2002c9a245158166195c325864d078614546f68def1b4e0d441d18b9709ae4d4a28ac64b0a3e09b2267c00b0c9a32c40b28c9c84db01b432b80b3078608ac0e5808f0c921934289851504da0d44350867109ae370c1d180d9173210c4060869d0f261c6c9e384cf0ccd19c632b83c30c0217d433846a18c0217d471684d70ce3058433886f884db026c32b83c31c0e36ac136884e8ce304dc19f45158cae195432682ab037214541a886710d42135c6e181651a251a86325864d172e2a9c1d1828319e119c6325864d1b5a33ec716818d09ae263228ac64b1c0e33e46d58e1d031a0e8c26b89948a27002c325864d197e3304658922306a222fa252cd13074b135c18bc14902c3195c30085f506720efc37c40b3816602e62e985c28167058470681610ba64e3c1f68d1d017237d497a8e4d0016331c05981bf018e16a418b84a5074a49d4036800b198e023c68080d101821a643d886e3011209e402a82871bad0c5e0eb81e5062d12960f4830f8016331c0a48e3282c318042fa81611bfa129419f8d6b0626) (ReplayFast.packedGroup 6 0x1c52350c72d0e0d1a7e39686f08d3b1cb4364469b8efa1dea34cc77d0ed51a5e3be875c8d1f1df43a946858efa1b1a33cc7990f1119d63cc87828bdb1f042f646718e3e1e5a336c71f0ec519ae3b987948cd31e4c3b046678f261b422dbc7b10b6d19963d887308cc71ec436946538f7e194a330c7bd0ca518f63da86528c771eec32946398f72194a2f4c7a10bd117b63cd85e8803719d400d45c38cda006a2dcc669003516de332801a8b6b198400d45b386a2072c15e83828b5701b448845a581c201ac96d431583820c522c1c0752725159e30993908abb19149f1455b8c2a18f22acc6170ab1093e03a824e8aaf19242da425780ea095a129c07504a5094603a825084ab01d412a43618c9a0d82248c619092113a632584e88a6b19242dc44eb8c9613aa276c64b09d9139e32584e6824f01cc09340ad812a02b2290c6170ab9145630b855a892f186424b44938c32124a247c619091d125630c84948a2719242db44ef8c9216ca26ac6150c710d9e326836686bf19341af4181812e06020bfc09702fd061604b818489a3192c277441780ee105a03ec42f00f9133e0059342894b18a431b446f87b648b2222c00b19c110ee0058cdc8873002c66c44318016335220cc00b19a1104e0058cca87db002c66043cf801632fa1d2c00b19750e660058cb486a7002c65243198016327218bc00b198d0a1612f80d90382081404782b500da037c0c58041258a1a0434186850f5e1ec43d186610d6e1b5437086a50d9e006c18a816b261e4a6413c810103e214d423783530c4a0a1427c920c862b023c06f818b02d10b8638182d78f321bb2169c6850f461bdc9da427781ae4b120dac36f054d06ce0da865d036509b615b80d907460b7211bc6e50f461abc115c1cb00da0c4c9f341f787460b820f9c0770831061e0ed851c82cb4f3c35e40e5a5f603063b9871c81734fdc36e40af8cba0efa03ec0890c0217d403e92950cd501f605c867901120b2405793b10c96192463680890c9a0e7c0f3807c8173022405793b11b1602bc04480b9276219341cb8e0b05d2192c6d8826f15bd02e604482c90c9a0e7c0f393b100f902be05780b9011217d4300833d24fe02240f182c9062902e604485f50c0202bc19e81e3261202e432b865501120edc0dc80e50c9a0b242fa8601015e0cf40f1839b0c96059406081871b85030632b86550372192c060818789ae1f9c095937c818338740608d1282cb02242fa8601015e0cf40f1927f24d9058638f874a81cb02bc18740c1831a0ba496387cc815f193404482c907660e6c06380af24ea022416483b305d6195c97c82ac815f02bc044864d05920ecc1cd81e7076e002c65d92230182002c325864914ca4f1412e8cb48183002c65886790cae19543258649037232740c689c481671ebc35b40af8c9a022416483b307360edc05781e7016616a42e983988167195c32a864b1b0a36ac70e84d7029e050c70d81b70876148c4e140af801602ca044c2371c7a022411b8e32811302bc94a823701ca07540ae86010bea0cec0c180890c96193404b8187005200d412782cf04ed0226057815d0c0217d494a82370676060c0448657077e1be421880e503e6192c326809703aa061c06d92d9012617b40b08165045648740a581f70c76356c08b86b10f261a74060826d01a633fa136ce2d1c56126c5b68b7c846f0224057800b01ca052466a8cc703e7024c0ea92c3033e062496c92950016192c6608ca526ce327465082b700d6073c0238167013e1a3c3d886990182116c90e8cdc82cf002c1418cbe81cb03940f980af0016059c66341f381ca01d405781f300160c6466a41f381ca02bc044865707860f3c0f9816782ce08da0f9c093252a002c6609347194a32c403581cf074609b465080dd05a6078466e845b01821a5c34d87af0f461b2c35781f3022e0464185850d0df10b4e0059295194a01ac049864b258606240f786d10f261a74060845b0a3e3372136c00b197e330432b9385193a0aac1418ab881cb02bc00582d3015e002c072826d19a903960578089252a18042fa833f0cae0f0c13686f902ba060c218809304564a540b080970016192c3268cbb19824d1c6528cb10626073c1d180c10d2e1a6c3d787a30d961abc05b8ca101d24fb40c240b781ba045a044c0e5058e02bc04481d50871022607280af01123934719800b198e01d47068db502ba4e9c163814f1ca2174c16b83ed1ca616a49d7408981ca01d4057929502ba18042fa80b70676022205bc0e500ea02bc0ae83170113060c9c98023011202da18bc0e500ea02bc18b831982ce022218bc30b01ca02bc94a800b19aa32c46528cbf0126071403582bd0ba6338422e85a906824f4c13f85c70f221e5c3d1871f0d5e1bac9e142d7812e078406640e5815e039494a86010bea0cfc325864d012e07540c3802102ba060c16b921f061d05960b28d5a861f002c66242d7829202da169c26d198d09de70585a91c89039605792950c0217d419f80e504db487c0b3c053012e195c32a864b0c9a4ef20b2c3131be50586035806d1aa103960ae8183016f002c66a80b38ba633842d48cbe815f02bc0598d970b8616946ca8459079a02dc0728d251b1e35e40e285a51b2a01bc6c282bd1b0e0364060869b0f461abc39c86970f5e1b2c1d1865707860b3c0058ca900ea)))) (q (q (ReplayFast.packedGroup 6 0x63c7d24dbd8e1e1c2a6cecd9d215936e6017801f0221225604c85bd0b7e225444d4db585e2493a6d8c02f003e18640884dada1b6445c0c68fe0912b1e7c44a4dab91da12f44914da783f60f026d1c88b097a224a648cc910c71367e66384809b3b40140c88f9a9b37062c0c68f769b2f10ac134855114853656a178d93a51a045a6c7c2c71af9362e30986ff0c7a0a4c1844d878b7a09bc3d98d85a69e0d526c0d203096e143438687770a4d35f610382509af301b410085b49aeb0ef4175440f8ad6103a6b8c0e1193135ae049845b0d71359e06980d91d01358e0ec80cc8e4b0ea439187250dfe1e9c90445538a62154a519ca330811006e0b0801a9ab7135c21a4d558506027c9e493d69aa316a421b4d49839203840b44d4585920e526a0c2c905d534fe34d86609a73033c01f81fd031202823c1c04f0f05171e2d485c69a6f155c91d4d2f888e3df2696c2cd049d3496214847f1a4a0202694c0dd01c23da2692d363020132660358c989a4303740c78d1d839205a4a0281189a330a0c10293d69a2b018c01d4d1384060a1c9eb45418a82343e31686089a1b0f2c1e491b684f30acc101828104f134162308563081534060ee80ef024d33fe923872499f70e2c17b835e99ef142405581bc99eb0b241cf4cf188ce12bc2414cef81d205fa675c471091d33861ed81f299bb185490a4cd98bfa197a66ac6370bee1562669c75519a30bbc665c6a10605331e3478660998b13fc2388490998311c424a4cbf8c92197a65dc3f7092932d631d86790b6132c61fb8514995317cc32f4ca58a0211042734c958a063252650c6850cc132763bb8524992b05dc2744c938a7a00ea648c751090531a63d28632988b14f429d803a973313ec5cc4c43897a120c07c81bd03d614aa5fec47109cd2f5617280cc97a70dac32f473d89ea1cf25dec4ad0c651a7e07e819a85371a7c14d4bb9896618ca5d8c147036d175e32985d70c652ebe29c855886b31ecc178934f06b12ea617883589703024c0488b8097232e443194b9b83d60f0a5ccc08f011a2e5e0f68198970314c42d8473d88d21372008c06d0e7a4c549509319002209025b6c021044d2dae2848371019a02540dc4b5f8382038426b800c96b71404276438986a20e225accb5b03922d625adcb5b20a6074486e4b5b839e072c0e9905696b307340e5909296ab09ac5a9c3cd084a020e205823501052d3e0ed80cc95bb011c03580d1155602dc56dc2310d192aae0c8809e954f185c1164aa3808a035c135842b010528ce11a8080944b28948dc84292365289620f8423236927b64f68ef1019e3ea24f6c0d501a23a4a4e2c1dd01de05fa4cac609041600ec29d822e931f073c1898116931b03a40ea819f02fd262e669865e92d3133428c456d8ada15c4304491184b616aa1efc3df07ba1822487c4250ad20214568824084570c4c11592af047d22fe18980dd0b564abc08b46c98d921da426c48b9a5ba1a4c05048b784025034568823e8f371e6c121484f80e6078c06648418772197a3e0c539247d1efe1cd839d06da1eda3dec2cb05d51a56374869508291eee1a881cb02d11ee6151865e8f6f0bdc91a438f871e03323dac2c903ce03323d8c1e702291ebe29f85348f53078c03981148f4707c4050933d0d990cde19b83310c111e8615a85650b891e7e29c85348f374c4c20747998d4e1a423cbc69101411d869ad86a725e61d840404795807208b23c9c2a50cbd1e4630a865e8f1f0ad42b2923904811e3608c82310d451e26253811c8f0711fc08047818056089a3bed2e505c51dee282865e8e731ce43724773835a02b23b8c2d107391a5e34b85e88ed7115432f476781c20704348868d0d264bcc0598667022e05a40f7830b06960e841ca476387a60ffa3b0c101096204623aec6530d5e0ea23adc3d907ae18223a9c07f251a1692384c7090df91d2e159828104062b7413c47438cc21a6c29247418d064cf40504739a6d216aa398c5090e5b06b432f472b8b561b6c91885a48e3f091438ed31308151c6603a87188e37118c2e44715839a4afa006c09300190d3e046834e8dcf01b43734707856a2f4a339c06f0ce51be60e192de8deb02449f246f1856e4ed2376c0931b711b8e037936a8dc3116c98540b7838602da36ec077019908560e182148db3070c6ed4415811a105236ac64726a11b4e00592228da3017c113408380d2020a03fc06900fd02160348084810301a4040408780d2021a2d8c6430b6116be32185ae8b5b190c2d644d98c8a13622a9c60f0aa505a60478168847f01b411f40a3811a028a13cc09104f105ae047816a82df023c0b7440d80de1032205c06f0815027e046809e886f024c21b440980de1022208c06f0821103e037840e82db023c0b6424380da090a123c06d048d09060368240848b01b4122411d80d6047208cc06b0231046e035811a822f01ac08b4435812610d2050c08d0141029604680a4860f184c18343058c260c12184c6130611121e3088486890b184424244838c22120a181c613060509f6048827c86ab191c1aa44dd8c8a137226dc64509b50d66323835886af191c1ab44818c221202364c7a90f3d1b1e3d4875a8d7b1ea43c0463d8f6e18f22dcc7a30b711a9e3d186a68d731ebc95145b58f5e16d235bc7af0f191ac63d787408d5f1cb439546a58e5a) (ReplayFast.packedGroup 6 0x25404b83818a0e379a1bfc3c30c1a191c27d859f06fe225444587b31bde492444781630aba22321bfc59f09f60f0c30686470772375c1bf85bf0c7a1e941c0920b096e23921c0cdef070237bc48d8dd707720f0c2cf84fb0c1a191c1bf85bf0f6649242ae89088703058c48d437f8c4213ec30686470132025404580970ef6198431e869b0f4a18cc25b837f12021e7c47e437f85ea13ec1378d87219a41fc7e491a107020dfc04e818d1ae2116c294477b813202542de89350f3e23b428283f708ad167e27d83c30c1a191c1dc84bd0b3e228431086330f4a18f42df89348b3f13ec25e859f0d1e11f40c48647012a00bc00f877b01fa044424185db0c663dd46c587a48ef712f427d88a101321e7c306864724161e946ce863c8b3f183432387ab0cc2482c44a43c3877220fc1e188490ef61f3427e82f50c42191c2cf88548b43402c801818d1ee9167e3068099097a18cc3d2863d100a1e74296853510b6167c2d091a0900b026404b846508d22d6c428477b8c420dc442a877b08d221bc28188508ef712f427c8095012e18cc3d2874f090603e470543c38772031404a8031012e37bc428824f0a0a0f0c41f8dd7018a030c04b816320a24304189839f21a50f0e3e6837110210ee670a8dd7068e25341e1880d101220fc17a80c5003e00c404b824f100a0ee43bd87cd109a218c1d683bb044e20ec41180f9028636e41828def0dfa21449a7816306ae377c6ed90bf04ca3b42431c2f510c62152437c099012e119423484ed10a1218e3109269109212f4431484d85ea18844268505109121363e6886309662132431c83b01fa0c1435087ad0c651dee41f862106e2206442a884909f212f431987a50e9e07ec04a8097037206cc28180f91c0e21421dcc0c50062093c404883f0186009c04b83b3077235d43bd8b6b0f991dee0c488231b621dec6dc4843812a3722416c22d0559208e6e68d9b06a220b240fc095055520361e1884310130dbc6e247d985de0c121e1c347129a0f0c44287d906e222c440688190f4a20244534819812a025c2838811821606ea404c74f06e2202430684f9097a18f404a80970c8a177c45784830a0603e40dd47d99012204430680990fb222c427d880d0f4a18f432188bb0f3e164c459480da41612dc4564809813216f42df88bb0f3e22ca1e1c347129a375c6f688090786218c3e4880d10de3732406c7c9018a00c412783bd076a05244068163103e13fc6dc8819104605346d584bd1b7d218e018827f003e089c43b80c50062093c13f801f224e21ec431913490f7025c85980c50062093c1d98d7510f521de0628031049e09fc10b88771136244c1348f049227031404a825b1c223aec74383b31aea3c747738313031a1f5244dc149028637343e84877803e025c85e825b243e3b4a431c25f243e3be21e1c8091bae0d1c4a68ded018a00c4127827f013209bc1e183b31aea218c3cf85130b9621dc4138585105521de2c68593125d218e44d87f710c620b4437c5051b7120b604a80971baa366a1e1c8090cba0314061882d073e0f0a431c5011b8520b613f8095003e00c41da882d06a2218c1138876905b09fc00f8031122520266eb8347129a385400f803110de0ef41da81491012203470b8df5154e20b2406c0c50062093c04b904f217a432c8678ed306262032404cded1011384612d82591e31203612f880c9b570254811919d22b63f2c78e818f04be1f22431c28705023f5a416c3bb0cbd20261dd83b5077a0314018824f04fe026404a801f044e38444318dab06a220b43cf880910ed218e323860d101a224c44a886309f6386e10b8df7a45e159a6d5c27f003e00c41138e0d101233b630b865e90df375c6f68e1510dd21ee7068ced0fa920b6137882d1b56085c43d4dab9136370c3108def1b5618cc43d87a50dfe159a489ce17044e37d2437c913012a025c1dc8e1b10de37dc70bc095012e0a1c1408f9690df0eb41dc8e1102c621bc70b8dcc9c370eb41dc8e1104fe007c01882271bea058c676886f1c2f0d446cd4e1184fe007c0188227018a093c04a87d50f921f4410b8df51c1a0d4443bcfb505064502437c27f003e00c411383b9075a03141278db9028637bc447881f1c2221ba404c809042e087441348099012086443b4dcd9b9a385c0c6818f2011385e6e680951ee2062c7d04ced812a3ebc0c690ea9227026400f8031012e197c2f885ef1b622a9c27685351c3633b443789131c2e207a70dc01f00622a9c3e887c90fee385e10b826f1b9533b604a809702c633b468d81911aed385606280c301320e7c0444dc39b861fda708c2171bea38341a8912d1dfe097c8a04e0da272419418991269c1714240dd4e0788d2120a702c48308d2223a6f7c099012e13fc6f74ded8a1237b2700c4831bfb0c146fdc6a10ea937de7ca828d219537d604a80971f2242cc14190b49bdf11c42764ded86e2025404b8de783f606e26f1c01f0062089a6efd0b10626412a6edc3131d66096c8254dd59baa0c4c7f9904903223e126ebc0c3005e049a6eac095012e429c7ff81911f25373e55382ac8e2319e43884dcd812a025c7ca90a9032240025a9c45916a53726156801f006208b26e2c09527d5370e0b189129b3b20ec2de887a9b0f191c6c34d9b812a025c6cd8d9c9b7f02541a88fd1031e40926cdcd9b201a)) (q (ReplayFast.packedGroup 6 0x3322493c25910ed2476016801d1237186430b83fe886710cc1e748ed80ea01c40168a0711cf01f4218489789ea381a2c0c58111ce225c47684ab00e2246c0a388f1883a3cda476c4ab00ee051c493489791ce10940638071112e14747b148e791e212ac492807700e2247447688e7097e23a47ac842b23dd23b648e858100ee23b46778147124533be2c088ed00ee01c40a38f3891db24740638077112e47ec28288ed091d247647884ab124a247447384bf099633ba48ec8f1095624941fb8591123924ae2ee8304912f23c42558925097223e22c0c581084a01c444b48f180e224ac4788897912e3aba499c73b262a48c498c800f023124b62b4892d127123c6499892b00ee01c44788f39028e3d62478c4ab11e2368a6d5c41d1ea9368e6d1892b00e2051c44b8f629b4701c44958f3d0956107448d8f369b3b14dc2ac492d8b1616444964d9b805200742828509022135c604784009aab355c36b4cfb81261be267bc2c104e133be06380770a3a47ea495ccef125601dc212842d19ee051c09f911a99ef051c06a842b085a01dc03a918923de098c2298fe9007e01fc341933d014210540c48029003a044413f8077003a00ac1fb822f0ffe454a677c4250b012ee603381c325912dae37f83088b03031c03b851d207d15f62c085f70af92a9e01f92c8925701dc4958945884a40b2495c92b028201dc4974933895623c2497c42d084a474a495c07300e205642558077124f132c2468923885610948e4491f80ee01d41319170834f00a400e81a70221246e24684ca9227139c0c048cd83222332485c90b215e063c7d3490b8322062c7ce49038cbe06240d680a11fd1240628084da91fb110427748fb85460baa478c4c1096a240a476c4710a3123a625584ca9093357c21a474d879a10d226dc0c700520604424927086f711a4240874d24924d3c26d818b062a07bc1bd835491cb146c21d48d58f4a1bfc18148d3919e3a7c73d818d1d39233e4678e81031e3b3a467c191031639fa466c0a10f331e6408040838032001404148bb88ce499a459c36f05d20f12456c62b06861352453c4670901227e03b807500e23c3c897826522cd221e44388d1096223e2443c4af0976233a255c8970955204e03b80711eca15ac7ac477986e22202255c8a7068e12ac3bc8075232a01cc8508905113e229c06480c7068a098c4058313073a47aa3bcc4ab120a227c453807700ea01cc456907b2136108c1a28813110e12943bc48b18cca0faa456c8a7068e01d403b8905093a462c255889f114e03240638345115a202c189839d23c522b603a807704c6462a44fc07700e601c47b18ecb093a3d6a44bc0c70a392206325924c902f205c8c585632331205e2b4856523fd12ae25684c9114e18d41a28817113e12ac482862700ee01d440d857f0a5a14fc49388f1110224cc4a2861109f2119c1778896914f031c28e88a709aa18a448288db080e24f2453c07723a922861b980ab055d226e1b98cf6912f16ec321920c912b3b941308ee89127098c13590f6911b3a8c131901690cb37ec9d04821a4ae12023bcc23911a912ae41088d5124223ac47f889709f2119c31385250eee1de43a786c70902107425548219042163c46748218b1e234446684f90a4a119c3bb87790dfe1d3c363848124ce0f94443886505de0c0c109821b0a42234a40dc07700ea222a40bc07700ea208440d8813102e13e423385250eee1de43a786c7247a499c1f48829104a222e29b857e8d2f188c34b9266910b196c6e7487b856a004243bc2b50dcd19ce33982408423180c303821090e30f2420d840890df0b0c1204863804a00b4019803908ea124a42dc0df031e05aa42ad26b049d171621b85c50cd61d22428c351050621440b48003002a20ea428c6bf25ba1ba434986f5000a027a426c0ad10930db4907483f89ae05ba41dc2b31aa904760e480e10239208e1f1860890230aec123480d8dbe19c42e24809834e33ba2d6c63b0cf216b2402c36919f51ffe3ff8825042e21ca3ffc21d0432201a3b2c76503311fde32683690cbd176e2ed85dd1c011fbe29c85568fd30dcc05582aa853b16fc10c82d905391f9e3098df68fbf3c248b7841f22e11f568ac91730b5245e23e8c80905151f3631c924706050a4e30684c109f62e42145c8c305160a4c4a6477b851a3f222cfc50109d50a4e484829306e20ee406280c3073e369a1e1c62909a90a4e1dc80c3012e0a4c28c83c321b2246c0b187fe878724ac286891a870300c41274293877213540618099012e17e428e84d085170a4c4498dd707720f0c1498ded070237bc3f4890b0c1a031404a8031012e13dc0b182f50c8e43347cc90510516194c35283570626093c860438187860a4c6f687e9070223a42de84fd0c1a191c31e87a50c422ee447d438187860a4c6f687e90c1a191c04c88e9124613f43cf891f0b7e194c35087cd10e10dfe2f4868f09010a4e1e18095012e0dfc149859f06e20e022cfc3c306fe167c3bd82928f9b08742b3477b9bde1f9c279860d0c8e1dec31e87a50c4218cc26087dc8ef702642de85bf0fee1e7c3f742939bda0ee42cf86210c1a191c04a87df09f212f43e886330f4a1bfc31e856705260a247e4459f8c1a191c04a8097112a1f541b8859f1b46222c27c86610d1e07ec0dc81b30a0603e4702459f86e2) (q (ReplayFast.packedGroup 6 0x37e410a876b1f850856039807700ea41dc06e8df901aa0104038841903221a8c46686910d2611f497987610cce08548c481f1099612ac286865f110214243f241ef813e10ac0f78781013e069c06a804100ee01d40398067050a41dc7e180dd03221a8c46681f10d2213e49ad86a725e601fc07f8215016e09a41778303062337ec91e428583de027c0d380d5008201dc131807f0d064cf43518fe5088e0354020807700e6019c03f86810d0608c496a933d0d463e346858d071fce3f3406e8215016e10b415d8887265e0c446b5846d07a21a5a0f7c09f034e035402084530896160442086870cce07bc1d0804101aa210434084530896160407c807700ea007401588a9113e1f143e3889b06da06a44008227101e23ec142915d050244ba142c647100e184c03b87ff217644ec13782848fff14843ff48fb80ee01d40399167211246cc8a180dd1a1a35e244fc65d0cb601dc03884190f26227a454c0c911f5227e6df8077113e096c8a148418cba196c03b80710832032403f891f0f2622a442088fa915336fc03b8d9a8f03027c0d380d500821b3c9ad807f0d9a4cf403b80710832196c32e88a9155609fc48f88f50f0236fc6cdc89f281a450a3c0c01d0f0123d6064884105d522a603b807504c63f0a2c0c189003a02b40c580d50082031c03b807500e6019c01482a506d605fc87090bb21a2437c86290550796503406e88870d05027e038807700e63b140d38f390b02027c77781c301ba0464356807100ee3bbc4548047009e3a442298f4c91534cf4038807700e63b1406e80751e1e019c3518e9108a63d3422588a91ead1a8e0c886a291530f2c78f8887812208142db478d808e1a8e06880a0813f01dc038809f029a3d6204fc88700e201dc03984ad01f2031c0148d9b013e3a443518edb030206840a946a380e201dc07c8d9b013e3a446678419003a1a8c05687e108aa23d40b18bd311511a8e038807700e6027c74884ad01f2054c0388077199e1064398409f80e201dc0398ec501ba027c76d81c90f1a33ea04fc04700e201dc0398ec501ba032406380290302062408086a30d4e08c434881190162070c04f8eef1e3e09fc1418d751e59366e2568cc511c133ee023818f02012ee6080893d8d4e1aea419c0c70052068c1ad817e8f4706443d14793803a00ac3c98226904b011c409c0d11199160603880771e7201cc76285811eb2204c2658833104924e691f882f8c061252412c82f0b22162c4128829124b0fdc11e483380ee01c403a8f0f0b2e163c13089391e5a206e2e9857c902701dc03880731d8a16047ac86350992204c40d88330b1e24f2409c07500ee01c4787802d003a00ac1ff822d1e9a3c0412e85511049160624d84b5097212ac49241a780ee01c440981a70b0233ec5dc8071083a051c7534cfb8b02069c03b807111e23ce25dcc1471d51245615a8914925f142c063807300e200b4014864b06a6281c93984a70da623d248ac2bb1e3121ee28484948b0310ac2c046d986261b62051c28d0145160603b81a7084a47244098147206d08f629b923e834f069c40981470b0208f40d38813084a21ea486c0c910821ee4175487b80e2117c063807500e6019c0148e9b1d42114422384531d560f342b486e10e6e355c21a84cd09ae3a7440e8181029a06f240ec0c7005249c4405c36d030108f640985810a16069c03b8147088e40ec22d823d123a114424484e709920fdc405890d0b222452405c07700e2106426b84db200d08f60388077028e3aa42298f7b019e00fc046802d003a0ffc2658635103601c403b8ea900ea407413180731ff205341a2900f1052202c11e8bb8834f24742c0807700e20c3c228887b088e24bc81681a700e201dc79c891f23a2142c86b84eb09ae20724a2c6a1061124be43d845100e216042128ea500e2111c79d891d079a01c40398ebf00ea3c2422f830f00ce15a437087371aae10d426b8ed5034f069c32f487b80e2204c03b848d128a3a92409c81310f624bc228807700e233ec79c8429239133ee211841b1e6d24be43d881300ee01c479e91d308a2107c8e648ef8c3e18ca43dc81300e601c422885050a1223bc497887b02a60d1c914492f80ee01c4756903d083e40e2477cd9b102521ee44388ef11c1204e409858110f61094216807700ea01cc03391b9213246246e680d703a2097c15a844708a647dc7f48d6b007e23fe340807e90f701dc0388dd5125e204c2c0887b027e108403b807300e223fa43dc07700ea01cc03880671e623d647648f1308be074420e856904c23d4422384531ebe3a5437080d310f533be03b80710832197a497c07700e233ba409c07700e2204c4978cef9d521084756492f9026109403b842d2079204e2c08cef00ee204c497802b1b8604fc2e9842500ee01d40398dcd088e10b48a9911b213246248fe91f708c60b0c12d8cfa902701dc03980711bb604fc2e988131eb223fe7628eef0936148c47c481380ea01dc2be807300e210847648f131026129c47f4ddb80ee01c46eacf3908423cf26e6c42b085a47ba677c0771b9a247467784251b9f39a42148e569b9b23b432f4dc9840a1b9a689c2bb1a25371615d932e9b870a7c36848b784b622da477c4b9096223ba6dfc2d504be227a6dcc1cf04e136c61b5817e9b470e547a14cef80ee01c466b8ccf0836) (ReplayFast.packedGroup 6 0xacc1bd4405813601c403380c91dd23bc46b382b5079a08540e888e8842b019c0648047011a0374038821508090326023808d01ba070c06880c90d45100e0a683ad81ba031c03a807100ce114c7498e811d0a024c22c83cd03860eb474480d9056a1e0420284a71aae3a5c4b48434875b0f3422c807100ea114c74285d30ad23a6416185c50b523a1a151c44700190326348933d25e6101408c80bf080608ea006c27707060a140a681a701ba027c03a807100ce0a8c236800d0e6a070c225841d1e1a3cac74782b501b206443c6933d0809003604f838304ee11b41518285029a069c06e807500e2019c00680c908b210747868eed1e563d0415a81c301b2353210ac8871dcd0326038841d1e9d003604f838304ee11b41518285029a069c06e807500e2019c0068ef11e223d3c79781c30792013c06c82b5080a221c790400d850a1d8404f838304ee11b4151814d034e037406480c700e2019c1e684ab0cb619741d68797042a003402787c5072a0c2c3c985b70d5a02dc2d28ece8b6f01d403880670b6e1f1c10282031ded1f1e03a80711e0a080477c47c58cb600741b5884c801b116406e80c700ea01c47868eed1e563b640e180d9056a062c0068b5f099a14647a947978cba115a3c0c1c301b2326226dc2270a2912ae04f82850ec20e0c13b814d034e01c43c084570cb21424280850509b6233c3cb84ab094e1f823cbc4cb07051e0622a865f0ecf186430a84ca8ec303240639377011111b6038802d012611b4503843088db1d84236809300e21154225898a8ec311b4049808d00e2326c18c8e930b87112432f446d811a02440388e87011e024c038821508963b72202c6ad27ea101408c42a384ee0e0c142809f034e23b40a6807700ea01c43b085d30afa36ac151865d1102136c2848455119e158c3f842a380e21d842e9807500ee15f40a688ed01f2197c15184c90956170c253846d11ea226c07e87e0854723b4038876111ea031c038802906e60a8c1b5817f119e1f1c2cb87f88ec31074664473580e21074776469588c211648c945c391c2101c475446d90d6101c43c43bb88f618221c1c2770706027c24e89048707069c07c807300e2054c0388cd700ea3c4c21c8285034e0e0c1da83bb1e8e197c189834103f6141444487d301fa21821c1c071013e031c0d381fd070611b474a808d008e06240f58cd700ea3c4c21c80dd00ce1a547b1921d099a197c0d18edf0392216c79186bb25ba081497985c30806046234ac1a7008e037404f84a703de23e446286ad267a25b4050810101a613e42c0c3ab0a561a6c394446d80e2335c21c872c87cf17e4303833e87a310e432f4285813e01c4142827711e10a160d3807100e609dc75f80dd00ea3c24661830f013e019c2298e8b008e111c2288f3b08b20f3411d8eeb07a21ab44c782851e6a072476a88330cbd0f4603a80711e12019c4438f1a850b09dc0388067034e01d478480731d7e330c2298e8b013e111c79d8459079a08ec77580dd131e046479a849d094e3cf479f84ab243a132c2388b5b1066220211dc047011a03740e186a301a21a4434692f30b721ae411d811684ef109404f41ef83a206b62538118813f01dc04f81ad1246027c0d38077035a01d48b88e3703de0104063802904c611442298fdb019e01fc341933d014206240c7922921ae1fdc0bf41ad83de027c03b828507ce06b421691b8835b0f9c0d681ef034e027c229807708da10b4063807700ea46241e88277076a1a0c99e8d3888db10b47f443e7829a07ba0d6c1ef013e06b40d3439b87d212c48f741ad850a06b41da807700ea01cc0a68a2501ae0f442149095230a0e6c8ee43d181ae01dc03a8073213246248f0839b84be0ad46dc41ad850a010403b8075029a289406b8dcf035a462413b8683267a01dc038841924520e0c48141ad81ae010403b8071083201d4214918504ee1a0c99e92290706062432f80a1035a3f92142c285077a0e0c03b80710832031c32f81fd06e603246ba4383818e14240fe428580ee247414241ef813e069c03b81ef22260e6c886838300ee36ec038841908aa24321c1c07700823e9c06783830f2e01dc7d380cf00ea43ec020935b04c601fa1c1c0771f4e01cc82f80dd00ea43ec06480c700520624485817f06960f9c88a81cf05820c4c4c786b301820e0c1d083d087cf00a4063817f0696032403b83b307a34414a0c807500ee43ec10282bb019e1a549eb439b834e01dc0f7807521f6027c063802904ee0ad4340936f073606241e88fa7121605fc882834b1a310f460d3809f03de01dc1cd818900ea43ec13b868925ca0ad412f80d7003a1cd4056439b80ee01cc82f80dd00ea43ec13b868312da4cf406b804100ce04041cd911907ce221c882439b80ee114c0508fa6842b031c014801d035236c405641ef8192031c03b807303de070c0e081c5211a41548478215075a0d6c1cd421583de070c03980770382415403980771aca01c420c89010cbd07be04f81a701aa01040638077005207bc10a83d108da33bc284850108a20604485842b0192031c03b80731fca425486f86a301ba1d9c34891dd25e6263a236c0f900ee01cc30b8659123a359472b8d09037a03740c888cd07d21faa1e8c07708a6115467782858c32185472b8429099639a210ac09f00ee01c420c81a700ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb541d58d1d83da2cf2686c81d1a1a20145834d0d968a34342dd8d1d0c5a342c27e861116262cec0f684058976101268ecb470b12282a686cb3d0c2213f42dd84bd1021342e1a284d49a1318444ee89d10c3a259a683c2ef060533ee23f855299e3140c3cbc36d0f2d208e1f08822928b25143294cef8c9a2acc57483690f213346232815d09d1331e10e830887c700e401283e2996b17c432f4caf99a2194a64ec36905ee0e2c1b043e387c60f5426d4851897a03f42ed478790a21e1c617485189f213f44e8478789f626d23aec1ed0eb91e163c287870d421a3c64e83068bb7176c4284cab8426148264ec5e70909325e23c817d09d1243e10d890e8bbf1c14350868f0ca6177c242484d909a121262cc6131721310e32682f70a812d265a1884116912d962248b64983f0bdc1c9835e96cb2d941b58c1f03be310a60fc36b183e0d7a5b2c36b16ca310e91a8c1f8be62f4a5b2c01d16ca060200ec501003a185c5e948d1801a2342416cbd5183e088c153401d86d6310c225801d005620b246ac2ef11a9310e1b580990a021e4c0bd8bd51c41307e5ea803b01520aaa2d6c6430a6216ec2d64875908221d2539c5970b1629ca482c9050c652fe6282861917a719345e94beb98a636046334be787aa2e025d4c36f0f212e06264848e96d718343078b4296cf192c282861917a5236e00688da91af003446b48138c3e204a5b2c03725491c363868c9c96c702ac1b98509113606e407c815d060a179c26e4b5f85aa0eaa5aac4b3188d1eae25e87ab0c66187c6294b0b82ba1cf2555cc850b262a0a519c791191928960fa80cc933f14241b9864d19d9262e1f192a48f5714243d287ab0e9e1a6c621497b8c8e184c6da496d83ba03bc0c04967897a2e42428c6330f4a1bfc3a78850929f37ec241492fa406492c3e5492d8a6e2472493c1ed0339248e663848492431ecc924920318b1247e5f189df187e23a462c491d8c5215e2487d2470611243625b84c117cd24165b587a491f32c1c47c8b3c91f703f447d490388d21cf49258480920314348fd48f99666260459588f9169923ee0f687d919fe0eaa3bad2490ee923e60f68d8091eb009411648f186920542476cba924a2159a475c0fd0f9523a625780fd03da08543e548e5897612bc5fb48e18eaa1a843ec48cf87f623361128514918b491c18248bf8c1a184458f48b58c8632d2454c4bb097a303244fc0fd1113121c6fd83089083183c420488783da065a43cc4b5183d21be90f815090d712ec2578b0a90c3132c0a9485b897612f42578bf890b307540fe48418c8616ec4204851890621362f3830486b3191c1ac48418a6232d241fcb430b762d2241dc3491c7d20ce25d84bd162520763218b4a902712dc5c8481183da10122e2c45d0b89203e15b8850900f11645aa480184c6243a064c0d101911ffe069883a87130af41c447f9839e22fa115c2c104551e3e130878e8feb18141b34401812a1002051c0df19f5012602480a28fe3073441f440f88c2103a3f6c2c91ac51fae0708d1c8fcb011c55546f5857a1bd2378c0d90de11bb622c86ec8dc70afc37146e180de1b821cfc4ff073d1f860f082f28d47011c35145538b76154a3e9c0d71acd1dc60f387708f9713e467847c783b607f205bc06b016d105606784148f8b192c3268185006e192496092a503be022220cc0c700e201dc20c864b125e239214dc08d01221fd43e5829b0fd91e8e2b580828f2f05dc3c9c4e90c0e48d23c6c08f01222ea21cfc177073d1e2e103824e85372e0410e829b0f151e062fc86368ec30b1c12a4735806a00841164695992e00040098a32877b0ef40fe46738c0a15fa2dbc3c9081909b6140826c8107020c339459b840a2042255c05f022111b6904898088072c3c5f580fd133d10060388114875b4abc08d439f88e213a21c1c6090eb6150c01d437b873e0e741a9c36924690bce272851a85470a8c1798967043625ba179c217043225ea151c94f12ba08744a8428596ca2d9c2578b62813f0b1c12840678ad621ba006c09f001a019c212807300e210847644067813e1094006807300e2019c04f828508a21074761428580e201cc65182f2834f14240de4067813e1074142814d00e601c4006809f034e01d403384251d723ad41518ec308a6111c73e8ec7008e11641e686a30d1a1ac421a84cd103a3acc20082bb1d750bce1a9865e854701cc03880911d7509de27a8469090108563a787770a55032602387a2805b0804493400d8706069c142809f04ee0034151814d05e600b400e83ff09920eb400e802d07fe11f406e807500e2011c06488131dc9032604d80c700e2019c0648ef1079a0dec2018ee91ace08540e8851d1de5100e03b80750ba615f4496437b856a0b0c77485d31de90bce2018761123a0f940a684ad00ee01d4038806708a20fdc1bd85d30cbe15f417980c9195e32ac7788ef508b20f342b482c311d624842e284f90b36101669f852a85e701d403b857d008e023406e807100ce32dc7728f110d2a3c5c0e1819101a21a8c1e685630f461fc446686910d1a0dcc1b684f90b721ac435c885910f222d41798437058a361a1bdc047011a12b406e807500e2019c2028ee51e0e3c440e1819101a21a8c22c83cd0f462334348868d0d2613e435392f30b7202cc35886b90cce03fc0f782f3086a) (ReplayFast.packedGroup 6 0x267e07d8c36930b11ac610487d81f62c822e4c21d0436279211dc4fd10f908be036823a81f703ec2e4822f0c2a267a2e4c0fb045e00742e489850c2e267e92d89de930b3214420c8410c2231b45a58af1191a31f432285bf043a12f490345c98b9203ec4a8caab1919210627a84f918bd03ee07d822f003a21044a786150c62496c4ec895112e6261443ec4f509f2270a420c0fb0c2a2f4c2848b648f27018c1ff40fb803a03ec3c9894e8f6f187462c47938b9203ea2edc46912cd17264cf8b648b5b0bbc3ce8c68890b07ec0db40fb890a08bc00e842f0bb61e4c49886430c2203ec4f08c8715e60db42dd821d0c721ecc92392491a0e1cf43db8b9281f711a449886430c220d2c43e85bb0b5a210457f87b3057e03ec92484d90e7a118c0e681690d7e19ac2c285c890fb190c30889d915d631d41b685bd097a1ecc62c92490c421cf45c687b782ba1eda3c9c9310c8618446318c6f18ce2b7c25e85bb043a481a2edc9310c8618444c0829316662d341b687930f660bdc9248a9a890b121417487e916c912163218611003a10bc242893116ca176c3f48c8717ca31bc16a85bb0c7218f43d992470e46492443e8b62926313d427c8c628bb70dac00e8b6501560ab410985db18ea1eae2c98a708bb7184425e85db0b76190c90345db98ce11a43d54485968a2a345a6422f803a12144a7822f09fa00742428b4b01fa176a497c93117b9176e3088c6d190a2bc4322821d0b7e2512242c18916c908be0c48b65003a253c0c48b6514a603f400e892f01fa190c27e81890c2248ec326842f0b7616b431c92470ea24a9401c8037004a0f84088822f090a08742ed8d23060e404c1f482ed05de158c5ba85411829121607e84fd090924be2178c6718ea24bc6294aff8c86184457f4ab985ee48d460f818094a7062400e8a5316ca2ae41d084491ae92b5e2f585ef0af12ae64a78b45085e13f432186110b5a34e45834a9b961648d2529ca53151b164458a4a53831200745b28b45129f0f8c9524845894e3e023cbc6130f991e1610b8a528cf337f424345db81fa13f43c285528b63086c4f944058046160a149c5bb0b7a2a3200ec405003a14043cb89b4803b101428085db0c2e1fdc00e8c9705262f3455c84ad1642184c2d88c3f185e190c2de84fb102116c604c843d108a13041098ac503da13ec55c84ad088e14ac91f87770bee1bfc26a8d07068a2a6a149c5010bb6185c3fb8405179a101400e842f0526253a260c5210ab20fec64942938c2630fc5678c2f18822fcc32185bd09f607b426086530c7618e414986af0d4219e43d385d9075616c41409208929f101459045db880a140400e85da903b12dc58b45db964230fc5678c37185e184c32185bb043a13ec31d86750aa611b462086150fee2fcc5e68427102111b62c98a5a880b207400e85db19e210144a7846c957318dc2fb8aa1888e48fa4a7c61112e627444ef85bd09f2190c32986610d421a3c4e884f9134e2704677923d13120f946558d0688db00742ed8cf1080a18444b989d1134e27844ef84f90976190c2de86530c72342435087a71b3a084c236481d99e22604202c01d0a02176c30b87f7080a03f440e894e91c323843e5494f89fa18445f18ab917b6190c2de86610d1e1f2c5e8481d880a007428085db085e207248fc46711d3253c3ec481d81fa13f430b87f70c22207463e8ae50c8616f432986a10fb22e2417b8b54903b207447484bb095e2fea474c1ed01fa23a427e8189123d23a627e86110c8616f432986610d3a1a3c0cb8cd10905207656b84fd11d1101628085db0c2e1fdc583801d103a13f43088a95167a2d2c58a81ed0b7a1012519c4b3097e2fd24b3c6111b3d176e55085db0a0219344b389df06da28ca4b3caa10bb6140400e8b9b19e225444b98967130b08742dd86430c22194c31d86a10cea341c2a983e9134a2614677c62b1a1525464ba859512a12e6e32689d906da1e4464348d591aa482a550c5db0a021e5c2808aa115cf16442c9895495431e5c4ec496789f227423c9c61115f22cf431084f912cd176e00e87930bb63214578821d0b7e03f418480fd09fa18442ef83e9182d24c65738c7103da29d410b93a519fe0c222edc643003a1e4c07e84fd0c22176c4988b9b0b7618e49238cc701fa1f645504b9b9262190c07e84fd0c222bac2de8639248e1f645c649318c8603f427e8611085e24c42dd8639248e20145cd8cc713ca16545584b9b8c86184427e85bb0c721d4492382f701fa2d54242c309060a086c2f389e707d21212498c64301fa13f430885010c9a02646868cef0b7a18e432992470d3a35341b48c9d07161e440ae817b1262065c9228b9a9a9b28d410b83089a1b0bdc2178aeb16ab190c30884fd0b7a194c34e8639248e03f418483050bca22d414382810d3e486c0ae837706cd176e3c9864301fa13f430885db15ff16ec31c92470ea20c2418285e70aa212122edc79301fa13f44288b550bb51e4e3c98b4a90fb07ac1d54793903a10bc6868d4d168a16ec27e86110a02193404c842f1aca16b431c85c10ea22bfc1b487910f2621f40bd92450ba92bfe27e8afd07d248f457f4d75960e2d346b3c6150fed359627e85bb0c2218e43d3859115ea482c25e8b3c9a9b2d1427e86111a7216b269fc60706cd34e630884fd0b76194c35785c10baa)) (q (ReplayFast.packedGroup 6 0x243e10b830291f348b42bf48d183ce0d8a462c61724b522d6264839e910f1914636487381f207ac0db47db842e341a2edc6450bb51ece31e877f8e460eaa0c9c1ed107e067207dc28d0611007630f8c58801b03ec006801d0c3210bc28287db03261dfc5978b3916822dac3d98bd315211ece27986450b7e1ecc9249203164d1dfe3bf8bf900391dfe0c9800d01f6184c2178c6d18fa22d432284f312410e7e08584968327007407d85050c32267a07dc00d16961dfc00e84ff073e003430c8bd301f6064c4e689d512e2087426489a3094a33844ed89bd045212d420391528327064c27f847109d218645e9815d18fa21cc46285bf110e2adc41686c5121e27ba462c887125d22d657885bf190921ce27d861317c62bc4642821d110e21cc416488781f2132466248738d8a1a7492386530bc20c1a41fc6130d8a1a7492386530bc20c12416c4fb110d1dfe006801d0efe2542408c9d50b7e25c23bfc3f7047a323460b858b19110036006801d0efe1f6e28292a507c22f9a3bfc01d001a111c3bf47ab8c561324932477f89fe11c45c0461d8b9e15f40cdc2c70ba903ee27f847107ee2e02006c01d0a0a18645e980fb03362cec0068643152616f459884f3085e253c5b587b32492480c594419b803a186492d819a8a8718b42a186088337007407d800d0c3a2fe40cd87030c2616ec32186390d7a1dfc1f285530f4f087410d89f08eff064c282848f095a1c0c32187b3249210bc5f28c7f1022271c90189be8c3b00745fc861c8e071c0c63084f7139d1c0e27984fb138d187630980fb001a190c217894f18ca31cc57484f30b7a1ecc924920318a10e0e30c925a832f0bdc55c80e9246903ee00e800d01f6141422392a507c2179207dc0fb001a10bc00e819311f2065c4bc84f71659065e27984fb12ed03ee00e80fb0327186428287f681f7064c00e800d01f6186492d801d17f2065c32185bb0c1a18e43d3924710e60e0c4e8419793a213cc4e44193803a2fe400681930c1a190c21789e518ea319c57585bd0f6649249018c528327064c27981968bcb042c24a419793ca319a0c9c9e518e903ee00e8193001a03ec2dd86430a0a066c2238196833711cc95241978c1a18e4923848f092a12b407c892b18b1064e006801d0c3214145e98192832b18141af419381f610bc4a78bdf18ea07b45f540fb89ee13ec631400d803a186427f87f7001a2d3400e847109fe13a421e800d01f6325c04c819311ae1c0a0c9c193073e2f944f084ff07ee11c424a861301f213a40ae864318fe221c34e86530b7a2bca0c9c39f18fe13ec4f0400d81f6007423884ff09d2325c1cf8099032a10f40cd800d09fe0fdc238849501f2123c256823d073e064c27d85e50f4a065c31945e58dfe0c244b9821712c9064e11e85e50f4a064c31945e58dfe0c24572821714e1003638188d109f600320cac0fb003a190c2f2861d0c86183431c87a707ee08f423884ff032a123a381c17b06d620b230ec01d08e213fc1fb849501f2123c256860d0c3a316431c85dd1189187600e83f7047a11c427f849501f20e7c274860d02ba1984342861d110e25d42c5897c8c3b2cdc2c58b0c8bcb007407d83f7047a2aac2de829d9582162c57641978c3a27720cacbe10c3a2ef20c9c61d18f103ee00e80fb03260e7c4f04193803a2aac07d847109fe0e7c27481970bca1eac27d8ae317b208743bf872309f6064c9d28a6e8327087427d8193032a0c2438182d7053a29ba3d5c39f13ae13ec63945e5803a0e7c555847109fe13a407d81970f5617944d2859512c517965f284ff08e213a40ae87db15c608742dd861309fe11c43218639248e1af42f247db8b76184c32186610d0a221c07c8491095a20423d5c0fb190d065e0ae842f15261f6c4bf8b43160a20fc5b58643167618e43308b4903da1af43428197033203e4143849507ca154a07dc01d073e03ec573839f13b103ee07d84fb0f5622d23bfc4ff08e21dfa45ac8b501f525be10b8a68916b13ec63a477f8efe1bfc2f2c553158a0c220cdc39f130213ec59e40fb9556007407d819b003a0e7c2ec847109fe18343218639248e1e9c35e89d910e612b424783e50546154a2ecc5bb0b7a25ba0cdc19b17be16445e4419b8c1a11c427f84e902ba190c2178af70c72198492387a70d7a1a140cd85d9095a123c66283e501f2154c4438591043a2aea2ecd209043a1644560419b8c1a11c427f84e902ba066c07c8491095a17620cdc6430cc21a1431c92470336221c184830515c2179414388b48bb3190c306863d0e4619843428c5915d631d42ec81ed172e22d414183aa95ef16ec546c5bd15d521ce904821d12e50a4e10e8ae481f700741cf898115560a4c00e8b07167a183432186610d0a18e43d3847109fe13a40ae8c970c32026444380f90922125425683f924162a343268873161e2bdc2c582f701f62cfa562c3e501f212523edcb3b09f625fa006c00d0fb52b0e17b839106bd2aae5b3801c870712dc4e040fb8c5a0e0a00ec0fb003a30fa54dc6150c9a0bdc315860894a717ec2bf49ab958613cc56246998d3213cc27b89ac8d33309427d89aa803b007434c89e58c2e11244cfd2a517a60f8a43ec58b17e51a6607d887d003a1a644cf49c385ee0d9a34ccc27085e1a642798c2e8d3316ec3218c2f0c26198434c92031845) (q (ReplayFast.packedGroup 6 0x264220821307ca155c2e6893115fe240c07c815d144a06ca2b8d19b0ef644da1eac09907a9150e0f38360853b2cc428486d1036e185c46d829d047a367429b83f307f62ca41048227040e2cfc93b897710262c24113820700622ca44ca85430ae2132c1a488069027195c0448439256e204a59fc44704790a76550829c886713e452d439987da02242198398954314e4550879e967303141754b3196722cc414e4b39847a36741f983fb044e081c2e989768f6f011c400429d853a1edc59bc5970b1629fa35ec1750d792cce28e84ea96631b44597c53905d60b2c2ab4b2d8a722c5e2e58556961f018c91f49bd8b1a290216dc0cb05d5059e0b382da8da30dc40db8617162e142432f86d105d24b3a368c1fb06e206e40de8b0f0da10826302820913792cae0ef9270965300d45b64b27a31e3d7c12f91bc962f0dc40db86170a12197c2fe851503f6106620c81b9037a025c58780e926f2018404483d587aa00ea481cc41120631ba380c00f0d71121606e8118876b0ba415741b7836e185c1b884850a0e197c94e830f162e0ed438085ff0a0e069465d4b178c2e0dc4283865f08960222242c1b7090a14241b8929d0c2e197c2fe830f07321454227808907660fb42278089015610ca242c1b706e24a7430b84850362197c18781470e1a10e2242c1b70a12016c1b886170cbe12140558226890b0dc42428b0f807200d495b8773940e02220dbc1b708a62c3c3b985070c2e336428a45e588e21792587c1b70a0e114c0d789388cf719ec18148bf8c2622fa577c33902760cfa482c2cd04a10e2606f87bb27f20e220dbc1b70ee7016c0558453044e14f491f44db97860de45c941b78a12185c22985150bfa029c055853d09b64a7404a865f035e1dcc26581b715de00ea26dc0ab08a6136a0dbc07302a5041e482810706da05cc07b8135036d2c2e5248a59097629ba584c5f911f12c1e31682f90c112c1658a88d516e92bfe5a6888918812bde020808095e30f342b185c58b5217123dbcbf3182e30546048b1509f2190c2de87b718312b9e60a858d14952b3650d8a2d06f228ea476c21711d92aae10b856692632aac498429d853a2bca17cc2f915cd2afe55f8ae309762b32577c15b06922bb6090815295cf0bec01d4adfa2ce129c8384acb959645ac1358f14959709841318f32951b0b3c1284a5d8a3a28ce06585d0930b05d427648079fba46b48ec917523a63cf40698569007e201a435c86b162e12d458449058a0e11d401d8107092123462c589fa918b06f40dd81f524e121ce09181529083181c19c43598c260d6225ec4bf097a302234ac06f0d2903ae07580ed0c1119d633a916304c63c9a409c1b9028206ea3e6c50309cd1ece17882ef16ad1c9630b83730c92483a36cca6f047231da35ec47909d119d6130826b1e110e3e1c6838e8c7705dc276460d9dfa41a4895913f228a1b6487745db88ce29722ebc2c9073916b666587548aa707ac3d9446d8d1e229a1c1c469130900761c1846d0aa6231400e8c2909ea1c9462e401d88da154c462801d24ba31cc62384b91801007623688c50aa631c43218ae10b7a49746398b35003a311a2a9c8c508da321423688c50aa613cc2d685db18cd16b627c846d118a30da2a9c63b0c8611b44628a8d18a6183440945318c1e1f32236cae7070611b463e85310aa611b448245318a62154c420846d0bad14c633a88d108ca154c2368177193a14c432188410c1e164c2d68a148ceb11b442085530cea175e2dd86430c1e30bc57289310c72491c35e85d68ceb154c420846d06da05dc1b0837710e619d2482c59314a212cc52f4873946630ba33ac50315ca2f6c627821d0c3e19d2420c46d16791c9656588d08ceb1c94439890488db0e0c236463b8706154a2edc47111a111b62a9860d24ba2bb42ee8aab08da21042dd86530c761a8433a859115be176c58a4adf95be175c5994aed86da05dc91a45538aa649744628c868aa749742a98c7e959717c492d4553a4ba2bcc92e8c8d24ba2b2c576860f12fe13e431d8675169a08742a983e918312bb62df85bb15dd2b9e2f9925a9597497462045d78c1e16fc10e8cc719f6175a2edc4bd09f2183c2eb85510bb52b16358868c8b5b18842d64abb8b7e16ec56545e98c4e0bbc2f44931926230ba55cc0a7034d2ade2818ab68b6308742d84ab786da19343c84aab89f213cc61345b18b622a52548c3471b4d27be3148d0a93cb14243c849db89f226aa4ebc10b09921242468c17706da3254468851c93ab12ec1f482769047208c95247cd843a1f324e6c3df03e5271e1678854937b48fc0318226934701740dd499f806a00e423d4981829a2ec24bfc643191925d6167824e921b0bbc3d648878a6e145243ec6170a6e343a2eec643110d175e2eb86a1060617842ee8b9090b721f45f6859714a920ce16c83a6903b20745898b3b09762c7a40ec85b1066207242dcb0d097e2c62386c97510b62434386490389ea240a4bcc95106bd25d64bc8a3312e925e660d8c2d09722fa24bbd22d0af91576279855c92eb301c2588c4c8e1b308425a8bf089b700e4012853b09b515762ae850d0e1925ce599850d165525c604b836292a30bf417f803a8f5b184c92745d78f5a175a4a7d2a508ad24be264892b868e18fa45ac50711692486286870d240512262fc84890c6d) (ReplayFast.packedGroup 6 0x5600a876f803e487a00ac0151282205449a4749868e13521a9c0c50062095c06180971e0a3b441a985d1077218141bd8f0b06ce1d1e1a888c286a70314018825701323c441a98f170ac6144c49b46e196da1dba0b6c5f70bf60314061809706f605b44a483b9813214d20b6cdd7018a00c412b85990ba205b41a9856912810d4e78285a91e2d05b6062803104ae02647a28ec71e2231641898898802b03140618097002a05b42fd862d06f505b600a80c50186025c0b6860506f60cbe685894c82db005406280310afe0cbc2bf8015077213544a6409d831a07c200ac35300de026404a808b012e25344f78dd70dc221245ac877b1d6639f475d8ecb1d8e135c22f83cd086a0af426b83510e921d1c0b086e925ba09ec3f8816d013a005437a477b93de0f0c6eb86e1039e157c0378099012a022c04b89091ec23a5c7708f2508b20d4415e877b0e6e4c5496893191a9203440c78ef3027e3aba3bdc0991ec20f3422c8033003e1044205849d083a1dec7a984c907fd242625389088dc3157c04c80971e8a3b5c4248ec10dc23d22424c0c30a391b861e6845909ae21243704cbb8fa2209e04b88269963025c1b58362904f0da41b14353904e0d4c4a6482b86a23d0a1dcc0c50186025c191837a86a718a426a83450c52157c0628031012e093c2bf860510560d4c1dc482b818a00c41278f0f003e32c478f825d10564ccc6e2482b9e3e081404b8edb012a3a4406280c3050e344c37a834b1b45209e4158827102b16242c38814904f031400f80311976209a662cf5d0aca3c3a415c82b018a007c0188cbb84a23c3c12e8cb1845a3c02655c0c5094a174264ecc891e3e02647ab8f5d0b52250c4968936992f00e401b8300905f14141fb882e97bb2d6c5ee84e699270dac164923503be0332644c0990f3d23361fe88cc98ef14f41118cb098e347cc21391fc985b185c6164c6d826a0cea59ac4e52439090e100825b04852b8630a86190e192a2e4588682940730d410d8a5892df280c59a821915151e56031879507fd0a4e149896f15c130b6150822898530644151475fa59a1d7a58cc6170c3230a4528821b163108d611a8b96964b4cf43514b13839e121255fcc6d1649273e30a861917e22c4c07e89a49153273c07e8c2c903b185430c881d0c2e2afc10e8c35115231ca3b1c6170c321d8a636c0fd137528fe25f8a3e98d303f44ad49fb93f603f44aa4b6d9aae10d23d6c04f16d91d865de87610ba9138627e87ac87c30f8427092a498cb03ac01d432f865e093a630c50507ee123a2a1c1e10a852d5e11c8b56984b01a461243998cae0a9c1cc4c2580d601bc76242dd807200c4015802306da25e2132cbeb04ca0b72554c6190c9613fc32f4a8795522a1c10d89e28eaf229c2338756962f14fc58b4a0998c2282461240ed81d203b42744c618322309262fd1c10ad245b2122c2c1048921062fc88408e3f15a4160871e8f4711843d14b498c4a08e45a44721a40a0de43904c5d98ba099c12e916298bb44fc130912a98b331648c38563232531662b4856523f1313e6278f7a98a348b4012921e989f403c0c69006984b3e8c0c58f989413063c85549f194ee282410e89f09687085c10c8b4287030e040664beb80862faa60fc0430101306e0708118980f03840b542dda6ba0b72600c44709cd2fae132807e97cf098c2b4808297c700fc040435785ea0d5a5eec1e102fd004e048808f1f290046008840b002600643734bc188822d6a5dec2cf04a91c263848d069767018c1ea44d383aa134a052c3cd08b201bc04981c904f64fd40b09331267a10d49eb8163014901ee034807a9763074424d84849737117c43843db87b648ec69b853f03e52e5e22c83cd08112e4606f81c102d52e060208d2487630ec432f478983a21e225b6c3c9083611fc1f54adb8d462b6c05b470f8e1e1c8a5b5d3a116cf37ec3e54b6381aa1a524c0c50302ee0db44c0471d88c2080438e470f8e1e2d8a5b2c0fd0fb12d8e178835696af0bd418d4b5589fa121a5a7c64705e217b25a4c2f506f20c6a5a0c2e90ba92cfe1b5835e905f20bc28a4b31832a155a4ebc575151918ee281863a8d33141c4eb423b84761a62200c1e708012c261b582a68093034c02447e581a21f9235ec5030d792bfe27f8cea932b184c5b5471b858a1c6a337c06b0cdd1c560478714926701ac499471d8ad61c740334977838612123bfc05524bd03ee07d82918c9e0a446c5877e81f718f431c8723248e03ec1d5492181fa4e82481c2cb169d204e04a809908ad203e04b809909d91dee8fd84251ec5136e1938608876f17e42fd80f6873f14ec1fa923e853b034c40741b7876e0222083c951020d042e14e8373036e0e7c1fb810b055a4be418783730a0e33b2085c507021606f40a68496820f141c23a810700750f8e29e82230ab10bee17d927087a3136c5f2439f853a06dc1cf861725f214241b984cb0e1a0f421cfc37305590c66187813f11890a5e1378296853b0a7425685090e1a0fdc1cf416787da059c18c429d853a14240db88130ef60f8a46bc6470c862f02409c5390ef648fa403c4f312411dee1fb829c8bcb19143238bb287c7115c1f185e5129d1b4604b9234853b0a7445f86d1003a25fc6468b4d15e6310463f8a85178616f427c8e1a8da30a7446b81b70a721e7c2ac923f085e)))) (q (q (ReplayFast.packedGroup 6 0x169406a92310d0e01745f18d9519e6114c6ec45b5806e008430b861907fe205402182e90c2a0cec1a4830b023e04fc07480e70c2e1cd42da885d04d217c22dac0d50b69217640a86171b2d17c66c887531ac116d630b8da11b2e36da19dc029005e2f5408f80e71ab203a46c486170e6a374440a8029005e00d432c85f105ca0cec0f387ed1c8213a46d780d510fe38d442e85b50d0208041188df10b4a0c2c2c1487f806e008448d45b5902a00a401782e5006a047c07386170e6a37440748d8906761fb46d780d51ab2023c021806901b600dc42e8681046216d40f783cb1c6e38ec0f98b172475217602e8c1e867735642f585f3067638c41278df104b60804115411f902a01e430b873501b617cc30a85f105d221740df811f01ee07540a88349061621fc6918d4b1b42010408b889381aa223e9188687111b0174040487f85ca00d442e85f30be2047c07b81df0bd60ba430a881500f207540a88349067e09442af830b03c2036c02185d300ba21fc340888584d2021243fc1bf04621adc08b8d731aba1c6c6b7485d805200bc5ea40bb861602ec05881cf116e393c1918dfe9077185441d48158042487c40a434f8c2a186442e834f095e12dc58f434f90ba18541a78b1890bb185c30a885d163212cc639821b14dd217630b86150c3212bc25b8a029063077c07b4827904e15942b48e6c904f380c2b18df8902b017430b87351966008401b861907fe33242a88c0e8f2718541a48cc2869f12cc59d425793f628f202ec2e9104e017412b85ef0bd617cc32d85d30af20d3c72b8421084a397c664814f253a04e420a833c869f017493b86150c32132c1a747638c2e196c30c82ad10421e4a20acd8f05590d3e30a86190e1a39a42128cd684af18541a48e371c6a109493b8cc280bb209c2f785eb0c2a0b9417485d300ba0d2471a87632442008c12b405d98a2209c30b85ef0c2a174c1a782a100ba155c7078dd91992398c23782691cb616a453a859115010d3e6288827069e4f2c664434f8616209c9e5846f1a06396c1a7842d05ca005436e8827109e077c40a8415279616946c8434f85ca174c413827f069e4f2c731434f807e033c03480150dba06fc22e834f058a4f2c72348278856209a415c4630df1209e20e865b104e333c97c929d0559209e21386150c3231442658cd6904300e40128884902b1d9c6b64415885a185430c827f082a205402e84cb1cbd1056356933d082920563b38d1080bb01743b145c7857e171a2c0c4fb0b01005e64c8933002e10223fdc7fb04c6097477e47fba25609a478447f586ca077c1af47f38fe63a241308e848fe7098c1358fbc89bf078426f92c08fa3224c44a47c9841208a23aec14f01491d1e3a390e904c63b8a3a3c26904ba3b92197c51b065e0332384c5170a3a0784270c44117820ece301853484eb223413a82611d41029627080a5076613840528efa8cef2de45d38379179919ce5d68b7f06f22f422cfc9f90b9228d2270c26704d2097478343b384c23bda1cac647174505a607086910d1a1a4c97980b30cce16949d98168802b20dc00a859711bd0e0607e84e086a714141fb8812865f030c04c809716650a2e27c881307ca208213ac26304d6405a00ac033245a00520dcc095005e007c04b8111027e06e212bc24f0af5022e2fd86050af1009e27d875c802b00544a68cef106e009c06180c50702095c00f8031073a022c65882eb044e0292045c0c30a3a026404b859f04ae009c06180c50702098c13a839d0132025c04590bd22be456c26b88af118e0de4447408b84ae009c06180c50702098c13a8dd7012e0e745ac806901320254045828b218e43147c9904d2186116c21280cf094e0af433b8b968517375c12b80c501860e741318027070202643a3917d20ea45ec26b84a711ed09d606280c3073a025c8b091810e8e432212bc8ad0fa2030c06288ad012e209c1bd85fb0e910296131826b04d244a200ac01519de02920b6c09705ee0d92052c831014a24ec2c788d8814b0054316832e802b005405280c50186009c1c0888b0c522532052c0a5002a05b4062801f0062025c1758cbb0fa20ebc91a82270c0a15620b6c0a50ede025c0b687d119620d941d983530bf6135449d416d802a1dbc64480c504ae09d40b685d106a6327213ac095012e18dc26a8147029a06cc46987c884af025444e893b10620d2443f86250472095c1778cb106d60ddc156831b04261c2212bc0c501860e540188257113a232445e893b06f2317a052c76f014909ce4858c4e814b09cc05280c50186025c1ce837b06a617ec3a4893a84e702940628031049e031406180970ce60dea052c0151912026404a809705161dbc40a889d128623243fd87f31bae22f441583791dae3c747468f451e523b04139826f04ea034c05247f3818a1fcc3fa47fb802a32244a18643119222740628031012e24ec12b8899118622f41b38363196221fc30386050cba0db442e880f0ab21fec2de8917042613dc65748c390560de42b48f0a913333342b48cb6902b005464480c5102a17442ea4353818a005464485d10062095c1a98cc4902b031440a482b812e3c7c4158eda86a715a41a948158a6e18a42bf87f38f1636723e4c7c90fe6163c3ee428b812a209c145836f055519ce2fd86728feb025c1b387f514a51dee7b685511ef1) (ReplayFast.packedGroup 6 0x11642308f7d1f06026406682cb1ee23dcc102825f047e2b44043454b8eb63452254c2b31ee1105609a8f7e881f1ec4422434d90e20d32202c3291ee9100e202921e877b11bc7bd434f8b4a3da21a6d2771ef10cfe0488dc8867b06fc0e3833b8a3a3e02192c1491ee9080612c825f04023db2033c56b08c24c549b4840b0032019a150cf7f04e3053c7ba4257888e3de210fc0b10aca09846e286df0ce2095c2d4821f1ef9095e3d0824388c211747bd822188de3df210fc56504c23dc41028dc50f1e4b5414086811eda111c7bc8aa304034be473d41b9810e39ea0d5c2711ecd069e1b681a6834b3dd40b2c137027639ec2118f7e827f04dc7ba412d9412168208fcbe1177e0de45c740e7971a2f7c1bc8bba816f0dac3fa407b86a209f202ec05d226a0adc89c405d85660af48a0405980b2017405b8cad01ce053403d40e780b2330c05bc05d016e05240a78ae11b8102de02e8daf15c2052c71f405d80b20ba402e830b0f264f34174805d061618541a481eb0cb2196c69880b7037a095a05bc2e900ba0c2c02c80b680bb1d9c02e805900f72b8466b405d80ba17bc2f5865b0ba631442bc929d082901e64eb8575007207ca02ec05900ba32e403c8ae11bfd01e60a78df080bb017403c807305d201643c98123067501e602e8139026e2b8471f405d84fe01e402e807b01ce053c6ac8add028a053c69840e7829e33f203dc05d00f20ba413f8ae100f502ee0e1849d023501ee2f585f3107602ec0a1833c80bb01ec03c80590bd617cc174827f0f26328c6678c9b067a070c56e8c9f028e335c24e811b0d6a1cfc2e9805d081e337a03dc07900b219642f585f30cb6185430c82e904fe01ec1a4833f01ce328c64d8add193e06e40a38cd700ee17bc2f585d30f6a15ec66f8cdb0aca126c2918c4881cf17ac2f785d30af6038e90f802503e502ee6888d6d15ba34ea03dc0590bd617cc174827f067a1e4c67e8d5915ba4f34698407980b217ac2f982e900f201ec19e80b7a53a1e4a03dc5f30542025402c85eb0c2a0b941748349067e01ec36e81df253a328c65e8ca704ba1caa03dd29d196501e62e9805d0bd617bc2bf876280b301ec06a816505d218541a48079064a0c8c1858403023e010c073827f00ba307c340868304624b5433180590486096c2af82010b5608842b485511c26488470740598c32353c05b85a51a4e35fc0d2805880f705941748615069201e419180bb0616047c0218da91b4a096c2d592d50d0217c203cc0bb05d218540b283490616047c02180790276051c03d8db31a3e351c0e780dd022e48c4343805d110901ee09681650c2a0ba403c813b01c6357415e81c501aa047c10180910be617ac1a4833f00ea100c021827f00ba307c13486810d0601ec9b786630dea088419d8d430aa207846b08d6f089e116c6b440e381aa047c09682030be617ac174861502ca0d2403c813b067e01d40a3830b0086182c13f81c30356323c69a813f057a346c02e8c1f04d21a04341936f0462198c9eb81170236087c110833b069a038c9d0854b03c21bf469e84a90bd906ae06a811f05d218540b283490616010c44780b6825b0ba430a8165069201e409d814701760c2c08f80431aa634ac6d48893016d01e605d82e90c2a05941a4830b0806047c021807901ce18641de812d02a601640d281ab04d217120d5c40300f2185417481650176047c1a483bd025a054c30c80e700b20694185827f040606ac06a834e835736cc6a381ab1aed0d3e20180790c2a0ba40b280bb023e0d241de812d02a618640738059034a0c2c021834f1aba36341348752869f047c101840300f2185417481650176054c30c80e700b206941a4830b04fe0d3c6b68d99035706ac2d2434f823e080c20180790176054c30c80e700b20694021827f069e350c37a86e526b622321a7c1c5023e0ba430a816506920c2c021834f111e046a096c30b025a0ca468f8d2b1a6a349c06a82bd116d0ef605d82e90c2a05941a4807901f2054c4398073067504fe101830b0b4a1ab4359933125421bd43df40bb82ca18541748133029a04fc1a4830b0806047c13f80bb1a7634ac68b834f04060ef40c481a11a3616943f586b306a24a843dfcd350646244469343bd877a21640df81d91a36046c69a81ab8d5a4cc437a40bb82ca18541748133029a0d241858403023e09fc5708e191ada080c06e80bb022e1ab499880ab077a21640ec8d990dea393a0b2c61901ce100c40a81ab023e0b94174827f1c12080c6988821031206840fa8d8901be1efc71886f502ca1eea410c61901ce100c40a81ab1a62095e02e8256835706ac02c4815823e09a46d780d5023e100c7048203008609fc03f86830cc608842a884531c6917c602e80848b8b360c6a98da901aa1d4a201c65b023e084c156405980b2044212bc6170c32273c201859304ad16d60308110823f047c2e985ef0bd616d42af85790c2e48b401c8025045a37646f4865b055a372c15f844b1bc20f2c2e245b580ba174c30b861505ca16d46c782511bd200e40f98ddd0ac617c22dac05d0ba60b9417485b5278a20840f987638c2e185441385f1982629142c98c0a8b6b37a46e3856504c6291219dc6170cb6210c5ea411f88a61d8a073c6170c2a0ba406d8735102a047c07380e906760d2409f830b0b6a352c6bd8da10392)) (q (ReplayFast.packedGroup 6 0x70c24e804308c23e0c1678f6f1ee20aa412c800e808724cc204401798a23dec7bc841b09520c947b580d9012611647ba81371ece070c24e8016801f0a044f3400586260eb4122400180023dbc0028e7b065a003a008c13f1cf5003e0028e7b24ee487c97c8f790ef600942908a43083a001e9168f7a800b00047b78263002203547b581d703aa07647b38f691eee0c4c003822b0d6648c400292a10d0e003c2af824480330c4c1318569084a129c38f80190f35004603c80011ede098c0df807b1ef615a4212801105823ddc021928d010d01ee2378f7d012600047b7826300f63e0403c81bf043e3e0c03f942f01774f2c7bc407f80023dbc03681bf0d0235ac15a81e880f300047b78263016a01ec7c0845b1efa01e4215825680f302d403d8f8108be3dec03c8681010d01ee0008f6f037e07940f38f6719ee3dda03cd2d500023dbc03c855f1b8a3dc203cc0b500023dbc0df807b1eee01e47c081e519ee3d9a03dc1e71f0201e622d8ce11ef9015606c80d71ed60c9473d4043837e078c0ef81e71ece34a40d68f8080570ae4171400f810a10ac2128f7924423dea003c1d703aa0d3c7b340018002001c73d840501c9001e003800103ae3dac06a806903ca3e040f18f7700aa06fc065807f0d124d6c972800f049e081c7b88f6d04da02fc7b984630ba63e0a007c4050001001e00080cb018e030c6748ce5008601147b68f79040e0944127862d066604942a54001801e3d9c0008006801f09c405d40079ed607647bb81db1f0207547b480550196003c128824f000e157c1858f830b4a1acc335871a801f3dac0ec8f7703aa3da402a80cb018e030c6718ce7041a081c7b68f7106ce0d4451281f9144e254c50e84fb033a1a7434286530e520a244f18b5f0551000673d805501aa00047c18007040e3db4021807f0d0208c403c81bf03be00ac6948118800339ec06a8055037e090c03d800f0002000c089400f80aa01ec06a81bf023601fc0078d92823701a402a81bf01aa01ec3a992c91ed20b140ef8f76817703941928ce919ca055418f832b0aa20c940aa8f7f1ece03941858f6b1ef6127405d86b50e7e046c7c0845f0699046e072831f064601540f08f691eee3dc41b383511445039606586ab049d015608d805501c9046e065824f0046487c07240558236092c02a8f7304ce15ea08dc0cb0d560942089c5eb0cdd039673d81bf019633a4672811304d23e047b68f750f1635f41948323063e0c2c1958f671eee01e47b581d51ed234a42d28b171ee21ab41a892d10fe205bc7be84cd1045001e4eb8f7b000e0392089c1e503ce076c7b380791ed5001e065824f02463d9c00384a71f02079c0ed8f6b04e201e2003c0cb049e048c7b3830b04a2157c0df811b0d6a48c439f868704e239ec2128085000e1032072c0cb04a2275c7bd824f0616157c0df8f7f0842048c7b3849d02361ad4918873f0d0e10342db80071ef2021493b8e7a80f70c2c065824f040e3dc47b68091057e01ec2ab86ab1cf501ee18580cb049e008c90f80799cf603547bb81bf019603947c1811300f209a47b6878b1b1e103c185855f1ef610941078f8103c23da469485a51b2a1ad49188f790e7e1a1c0408007081611646974079822603947c18e7b01aa3ddc0df80cb00d233a4672807906164f7c7b68043177a093c03f855f0ae615d40ff8f710d024d6c9358f7b057a02fc9b78b5308be3df47c083e103c2166403d8f6880f303947c18e7b01aa06fc1328f6d00861d4c03f8f690d0207841188f810236129c03c8f7a84cb03947c18e7b01aa3ddc2078f7b084a083c0438f810d020784118834e822739ec06a8f77037e032c7b982b7074609ac089830b0efa4bea089ce7b1eee0e8c15b80d50f163db413282811ee1039673d80d51eee06fc06585eb02263dcc13580e50de20c2c37b878b26b62fac7b641139cf603540898f6903c23e0423185eb1eee06fc06580c7018601a46748ce5070e09a47b68f75040e1e2c1078d8f06160cac18f8f7b0ade182407a854b1ef250bc6ca87010d010e1e7c084630b820c2c9ef83868be302447b845c19eee3e0423180d5037e4bec335871b0abe363c1c3c8350df23db2072c0d5074609ac0728386881f032c2ba8d7c841f03540df8425094e117c34a82c5056e3e0c0f4c5d31ee5044e2f581bf1cf6023c0898f7b0ac611842128aaf0be209a41038f6c822707ac089815d03d2023c2f585c11cf633a4672860b0072083c1038f6d03e609a42bb86f924d611742078f7c8c1717ac73d85f10443117411045f181c2023c0df80cb0e3117ae15f8f70843f01a416185650dce1ae400288fe822b01dc00a80cd059a0b247b88f6f1ee60244102811501ae087c43b455783b2079c7b5882b1f01103e2ab83e0805700c401585eb0aea103a2f5c039006200ac0f9840f881e3dea02bc1e3024d01561638251243e3dd402b8f79029e3dfc2138055110e1dec607447b80ea0ccc304875b01e611d423d45c58856091e0f983d31ef1045600a8565022a3e0a08ec247255e04722d5c2b305020b7a2d0cf7d19c23dea2bdd2f91ed90cb697c825d1ed90c860e282b70d7102fe04882bd263101ce05f807302b704cc7ba40bf82763dd2039c12300e60c2c7bf8ce919ca04fc73d815b06520cb41908f6f017e3dec2a8c3df245902fe05a80bf0846) (q (ReplayFast.packedGroup 6 0xb600883bc800f00447bd800704423e0a003c0431f02000c0158f6f056a01540078e7b04be001c0168f7700223dec03b80150f61010e001802b1ede0ad402a800f1cf6097c003802d1eee00447bd80770002118c22d8f8302be3df2003c0070002019a008c0110085019e0398126808700ac7b78569001e39ec001825f056a010c02a808308463dfc19e8f6b026a3d9c0e881871f01010e001802b1ede0ad40078e7b04be0154021855f010a004622f80108087000c0158f6f001e39ec2b4893f0e0e00460088f808057010c7b882cf1f06000c02a800f1cf609ac0158f6d0e9616ac2d486f71efa4d6c2238aa31ef100ae0018043059e3e0c0078e7b04d60b347bb8f71056201d402a8007040e019c5d98f7908562a8c03d868900f24b9401586f105be0e847b5827f04de287c006801d0f8d01ee58b8ce1148a158c7bd4079801e39ec13584471ef210ac5234067840e000c0078e7b04d6010c7b882cf1f06031403a80071efa16a40338aa31ef2018c01d83d307b23dec2778425148d010e03a8001002a0332001cf73002a02e40018015000215942b48f831ef60b2c36e4003801e39ec00180751ede098c414800300ee01d440d4003802a003c73d80010006098c0724003808600540078e7b0002027c03c8f6f0afa03347b880031b8a4b543408087001e01ec73d4079802a01e204fc015013e02e603c8f6e813f010c7c18015001e39ec00082c3019a3dc40018dc525aa1a0404f8f7b08c2021204fc00f1cf6171400781b8810b10940414043802a010a03fc2b9263101e600086fa805b3d9c0e781aa800739ec02a8f7305960b1c7c18f6f1ee215941318dc50dbe1cfc0018f7b00f20f341e4802c800739ec06a8f6b02b63d9c02a8f73058e3dbc1648f770626098c1658f830aca3dc46e292d50d021b6c91880b1022e000c042807b885602ea03cc4251a09019e00080751ee21a0435b8015019a0b3c7c1845d0b8d00a60e38d6a8023000428e400780ce3dec0088f69000e117c22c8f810fc23df2003c07b1ede00a47c080671ef600040038055018e3dcc06082cb0a323e0c7b8856b0b36355403c4007800e3d9c0148f8100fe070c0c38f6a80ff01ec7b780671ef601fc7bb80c705920b447b98f711f060244102856b040221da03fc0071ece01ec7b7831300523e040088f69000201fc04982f31ef901fe00381151ecd01ee0148f81018e3dc41678f83012201fc1638f7300aa001c7b3806b059a3ddc0e7827b02c201e4000851880f300447b480671ef6133427286ed1ef900b612b8f7c805300a47b7802d00aa3dcc16380c6805301e47b980671ef600a47c1856b018e019c7bd80071ece036c1648f711eee0c4c05c8788805301e40148f7280f30154016c5f1000e3d9c03f81d100ce3dec25380db1931004601680111ee500b60168f83005300a401780438002010a008c0c700aa00b47c180791ede001c7b381c900ce3dec03f80db00020b447bb8f7106260d44008811902de117c26680be805b01e47b780071ece072404780671ef601fc2b58461018e01ec7b98055005a027c73d831302263dda03dc0c700ce3dec03c8f6f000e3d9c0e480db00020b247b88f77040a0d44189807b0dc63e0436b92d112d205ba04fc06702363dea03cc03501ee01e402a809f1ee501e607b811d006a01e408c411d80ce3dec014802f000211846f58f828237118408cc0071ece023c0e4811581b601fc33740f7800e019c0ae80f7059e031a07bc3b7011615e430180f682270b247b98f7100aa097c19f40e58df63dba060c0071ece00a401780010f6a3ddc37d83131edd02e6957859a80f30c2c1294067806e48b2008c6bf01821ba435d9369040a0c4c37a823f05b216ca003c03700ce046406380071f060b2c7b982cf1ede00441688f7700aa01fc7ba81371cf60594099808705a63daa008c25f0021019e06380071f060b3c7b78f71040a0b2c7b9805505a23ddc0778f6901e603c403f8ce919ca157c2b68f7b04c2046c05c8240800f031c0038f73058e3dc47b780670dae01e42af8dc5027e098c73d407980ce031c0038f73058e3dbc03680ef1ed20454047807f02264fd409f8f751cf6035403c406781de3da406380071ee60b247bb8f7106a20b1c7b78205022a01fc06d803726624b4413e816f0b3216a426692a51ef9001e07980f1006e33a467280071ede019c7bd80e503e5019e0038f6f00aa04fc73d846104d63dd40778f69022a023c03f80350652094c2af8165155d001e1008006805b01542b5802d0af5001e01b806708c2001a033c055022a01b40778f69011e01fc98c8037245a3dec0d28066822b031c0778f6900fe00a401780b1017a07340e081cb1f023dac7bb87b1064a1fb41668f831cf63dcc7b7825f022a3dec3d184230829045600081148237072c03f80db006e08141a8833f1b8a05bc22c86d7099a3df499892a50b3209f208cc1f31ef5044e230845d0b4103962b785770c11031e014802f0002033205fc51f1f0101fe000802f05620cd203dc2c3094e15ac08e407982663daa021c2cb0199005e06a8080801f0a846288f7b00e2000497c8f6d001e3dcc93b876f1ef2033437d83c908360b2c7b78f83065a1c72007d27725f231447bd807100023de41e4841b002e3df404c80cd1eea12a41928f6b01b20b547b681371ece) (ReplayFast.packedGroup 6 0x73605d823d07e618b429b88f904963674031801500760be431883f70e1a132c97c843910fa03d430b80eb075a11ec0ab832315da07ac232810b0476145c10983e50616114c12b840d042a30bc61181cd184d085608e8481042a274212bd1ab208a439c7f791eb031e095a121c2430766090c2c68a428b4b05549e681588b2331a4528416791ce059a25bc61908ea169224bca4d096e29421c8c391072603321f8c50507f2124424783f102090fe6282847308ea04141fc8496854f14740f084ec845b0a9c11682aa817702ec2cb859114f117ae0f380cc80f70e2c03d40f188ce03f407884828bbf0dac59845738ae6177c4cd45198a1214622efc57309f62fa208cc5c716c2171c08c8b948b8f2e8c1bc8b748b8b07841b345c18aa215f2063c379018d16362c68c0a89bb1d9426e45b386e64f62202c8db08090eb646d83ac8713236c1c4405f91b6017a082c8db02090cce46d83328247236c091408391b6020a2d7c8db12d5152e46d854a8057236c01545ab91b6324a2d2c8db160d168646d8c44865f236c197459b91b625e2269c8db09a5164e46d8902820f236c08343d591b60f521c7c8db071d0be646d82f88b03236c4a844c191b613022bdc8db17a915e646d87b08aef236c3da457591b64912066c8db019900ee46d803a88eb236c23a45538c72491c68387d9042603e4450889b05aa154a0e6c50d039915ce27e84f91339031e13780c68a33236c05585188adf0e9c16a87e88adb0dc44f243b38b26161452243958c86305c3228bff08820ecc3218c170c8a2ffc46f839511b62f040bd84410106144a2b0c8db194a11043d88512832b065429a45578a022f4a295c1ed0a4f19f4295451f87e2067215cc7390571146644d84d3037514461e483ea89df119c0af44db88ce099226cc4ff1981130e3e881910fe5006622f80188967460c2b491e489530f6484940b18162020224ac3d92121122e03089a2890f32a41b2447988f2121c64085951825121e2c78589181911e65248a770b0e29f2045c6050bf61804303857f138e022a23bc3f70a0a24e212fc25f060a17842f3892288bb132466a42078a7a081c2ac441985e21bfc2b3879d042614b42ac4415852625ba207c18d053910364b98b3c85030a047d941ad835a03f4078440b80fe49c2204c091011a024c7e7440588ea12521f7d1b1093a46ba1efc49d093646ea1ecc3d9094e126c8f043d9a3c612748f543bd877a416c0698f86877b03640688f8a876f0edc84b845b21350ede22f8459213d0ed623f804f07dd0eb63258609071311e423b803a870f12cc51f437f893a32621abc48b245508b602d822c86ab191c5e1407f80fe0d9a1a7cb6f170a101c5bd42c18582264a1a6c50d17f50cfe1b4835e833f00340cf433da28e09748b7407180e2014c632433b8b62282c10c821b15290cd60009025050640a2199c2f909b50cb691981c886570a846af8b96865320b427d8ca0864b126424d908e863f02ac4a743078a66099217dc2130acd0b4e0ae82d285e712d4235850d0d2d0b8e6fd8896839f073c6de8b48856f07849604049856e01249749326859b0b34588859714090b7e4d0858d12a90b4e38783a8859b163446842c788a60aa2088c037004a0442160c2c113310b0e5da84fb1321073e1bc8356800b073c00242c186f2262215ec6110c2627f215dc2c1057a4562078cdfb060d015e0788056821b189c5c94105820a043401d409d8382027215cc2b51a310a5e2de8296855b13f434f429d83960a72150c4590e9908ae2f7822a82cf4b3c0b34289819e2f8a0dac2e9036909f624c8b9a84f7062c5c8419f89fe2ff205fc19f017d004e046801284e3077494d426d80e21dfa132c61106fd097e30885de84af072c1c442478cae1062122c36f0769090e2c88a7284830f4c1ee849480bf017c92f409d81a202720e4c1c9183508fe27292a4846f074c2b0422b8bee18142fe89cc844307b42c0421f8a0a2f4a107d2190d3108361fb88b4840318945ab41e9868e0f0a0e6d24111dd06e6314892d11163674167878a80ef0dbc03b41ad81fa2d520d5c501087a0fcc22b41a5811a01a40678aa6833b14142474185965212aa0b7cc9707bd05968ac835122d9057e3088c9082b7191c17a879c827f14e4016413382fe06140f084e6800f1174003412581360a0c2b84123806a00e426083fe823b13f444f411b88be148c24c84090ebe130a05ac7370d06102405a808082330de45e4411588b6148c288411381be2e0207bc45b1ab5039610282370de9031e2d7871106a9030633f835e817f03a40ea81808177292c2c98c0e8173149c3ba84d88097012c068818d117205aa04fc36b0559021e2828790810b44cc1318f0281071734066407f90160d7a03dc369078101e617b82fa80ef0ba41df4075811a0acc1419290800701d4001407385760cfa033c4fd01fa21942434055852a0b841814043a45e1f6a016c4410a6900ae1688d6280234f0428492432789003e06c807e800f0f2c6a84003840e152a000c00700223dec001802b1ede0ad40078e7b04be01540348f710122000498c833f26b6157c5518246800300b40088f7b00ee000400a80cd05a2010a016c0111ef6019c0168f7d1f063dc42d4802b1ede001c00182b5001e39ec12f880d1b89019e2af841680873ddc00081d30675))))) (q (q (q (ReplayFast.packedGroup 6 0x487c1f68261149519ae2c193ef049d08ce2fe85f5046609842bf866b07d918ae5a88a1f04722e7a03dc62b068601ec93041b9847a4f2c0dc42e185b20a5a063c5bd018d0a5e10b829705c22aaa3dfcb150ace2e8a3dac4070f51088e112822300751ec679a826322d91e662c08366870f0dd43e4836686471f441c3832313e51c1e8bf8f4723c247ac38391b089871f4426182750fe6011c3cc87e48f531ea413582611e1d1ea6796826322cd0f7e1ef91b88f4b462424d90768f471e8c135826322c91e8e79482611e151e8697c92770a29167e037809308b24c6210cc2190b3e2c0410b8ab28f0b2b1c3c28b1a8f3b3cec79f84d71da91a7e34f8c528dc70dac29c87ef119e10fc25f858105a21b8a3cdc613128912a606b82b50be1082e4cf820a87bf0f7c845849921110fbe1f79086864b0c9425447938c9a0e5c044842f062e1bdc26747398e7229e233ec0210cf91e3e8c082631e911e063c084928f1745c422f91768f134f6c155477f8a02111c599477d920a0d7a3bdc65d054a115a082c48f07ea04123bac3e30076089412b44758c06233423a476f8c9614045d44765815a008402d82568ec7085c078422b8456488491f475f93b22d1407e8c368ebb18443098b1a8173143405c47538a3a139a3a6ca6f09f6258a3a5cc3d09f231ea39cc58714fd147e070804a891726745fa8b0d173a147c5f4410f8a0e043c245887a8e5731fc27c8c4089ef11ac27b471f967613e458f438b89620cba03dc2f7071631b403d410986e207ec084471d85ee2cfa2e6c05b01590cbe233862304c905c647e8bc1194a17340b8832e886710cc538471b95ca13e45674549967a13e459042198a92086238cc059242d1b260a681471135072e284864906da32d40e543c1a55a0f0231dc2e90fd104260848ab88397110431d40a9807223d204fc36b1612027c21f8095015216040e584be8ac30bbc0784545888214d40ca86030ac1147e17880f082f300840bc451986e6146221fc545087d11ce239851e89ef191436444dd89ee1372179c64505e508de1628236852319441484179818605e2078c4fd01e1012e0e0804a802330b4008471184de3612387c2ef05e228322a1c5430a3916c62d88b14877f0da42ba838f077d1c0604b809909d51bee01182528c170dcc30543fd87aa0ff226cc10509b11be63238a2c8def19cc08c8407023d1bd62338958810b0214134825d1e291bb6131916880370f3400d82a08dd310bc3cf45db88aa0aaa234c4690bb50e1e1c38b0a8dcf05340a784c2863f142418f46e5984230e42038bf087771d6c1dd43ff80660ffc40943b98772180c40746e386be0e7436fc35f03be48d2210d1dd0842477a36ec41d237d1b6e36d8f41084a477236dc42b083a3d0a36bc41d23c113a61c484e88d7f47942128f4a8d6f15942b1917a8d67192c92c46ab976e2f6c1bc8b888d2f1a5c63c44d189d21124268469fa7c2319a21fc43f0a6902e623580b88d2f31ac2868c568d2b31fc637850d18b51a268d491f70b5247f2343c5d505a21ea441880cc8987130c13a467d806e0ffa338c6710aca15a48eb4671a2e2158c8bc466f832218cc3ff466b88de239a331d12b1f7e0a1c8ac465597fe0d361a68c088c67010401f80008c43475c2b491788c3f187c5fb8bef095e301230fc61f11ca12c4625461f90f230aa305c64b0a0633b2202c82f07ee31dc11284048b934a7478445b3935226c4203899a87f30d4c63b83f918c111ee10d8d06843317242cf8219151111e610985b28487184c5a74123848611e2086c61f021900c60188122832b0dac0ca435787ae0d5a123c655048d0cc629d847a80af0cc402b4601a63e00843e286570caa1934325805100a6231207dc61301f516ae03492c880eb034c03a40b989e602e20e5c0950b5505a60e5816885370be414d45f1884a2f9a092c2d50249048e0118122822b071c08a432181b20c822f7c75d18b9166e32387e6897f25c42cd44b9897212fc61145e798fa13e461f45d9986e13e463a45a183ce33d22cbc17b0af613ac30385428af705ec27640b7816e15ea2c6c00d09d5022e2f9808a8b17191c3218a288ae749dc290453d8c2e490a25bcbdb09f22f3211bc463046d0be62ec8810815f1754057802b07890b7e55d8ac70b7a30ca166c64313bd02ee166823b01750b3617c82cd096e0b7a27ac4fd01fa19e2166c2cd05f318c408580ba859b12dc16684b710b612dc0e685970b1612fc50c86210c661e9437f8b6512bd0b7e166885b0ae60b7c42889bd05f112f62108f42896f02ec49280bb1b3a084c25b853d17e6165c27a44b7897a02ec6ce8213039a12dc2cb8b04896f073425b8a1a8a7b073459088d516f113d625c8a4c89830b549d54179871205e45ad44b791aa282a24bc9db135613d456c447b87e648fa23bc53711160f4c47c43ad87ea0eb221cc3f7247d10363e689c487fb0e2427343b38c862a0a1c3c387092d0eb629b83fd096d055e2658156835b06b424042c7858e1482191d1071f560a0c88742518b4248fa0cdc251151a066a0d6c46908ce2c8c2f3846908ce06b44db42f9980626845f6885116210826302820884af14841f984c0841308242ac424b8a1a31e210ad2f902ad01de4598015168200ac03b41cd839a085211dc015073e0fdc23b923f0a7a041210acb3715cd) (ReplayFast.packedGroup 6 0x111c8b7804f001e012c78487df0165044e09e8447001e052c089846f0fbd044e030800f088e406408990c1031e052c784916f009e02ca089c08d001e018480c813520e6037459a917703a2134c158846f22e21e2c2538c99019e046a05ec0df03162ee418a400f827a02f487c814522ee003c3f090c0801f02f487c814522ee018480c819122ea05640f2800f0d4e06aa007c6cf001d02f68ba8061203202f478480cf035e43040c78113033906be05e842f035e2cd48bb40bd88de06748b89175026241cc20d80bc839704c483940bda2e20f24030901908fe12740e588710b6e02f424286ad0d6a199433683b50b0a13120e5c47f008e22c439b41c1976248cc13e414580c240648ba80d1038e064429181f1088e1b3c8b7931504fa05120d7cf09019e45cc8ba8f0900c240640208df11be6112c22484471f7e45bc214808101661a040c48191031e1c5c11890f921822ec4269885920e60ac41d083b1138a45b41a581d30709026e04d8662834f069c05f416980d6018480c8047014235c40b482b10bd645b20d3c0612032011c059416b92da069c138409d80c240640c8804720e603740e1809d02d61a9c08086a301921a3425786b10aba0a84628917082d7018480c86910d450276030901912ee2c94356404b885e111c225816b22de3efc3488693267a023406892f30cce012c860846f035d012e0309019095a037c04e804b100e07240e541af8fc206ba0d8c97720e506be8b8806f00c240648bb878b038e04a49fa8485056241cc0ee85ae8357018480c818b01be45d43c1819c82d7018480c844b02cb1a8c7df400f8b5e018480c86bb062a003c8b182c902c9003e030901901be070435d816b099a16bc0d59179001e0f6c8b8400f8382023c0378461001d06ae16582d122c605048b6419d888e45ba0acc1eb00c212b40aa414588de45c20a0c0d90b4504a624c84a7039645d208dc14b1e1101160228016817f49dc78440b38512033c3a04061823601840a090f880c304a408d81451e120354030916f008a02fc088812f20e6070c91691710fbe02045fd8681094e02cc35891770a3a145c0f084cd2182301c150818d22e604f62258fbe825304a408d8df3028a3c2406a813d035e06c43c8413d80c245bc08d81451e1201140c48fbf01421a449ad942e8253046c05f84ca823745d405f870d033a45dc318917500c245bc08d90f90a4608cc252841722e1046e09e81291e1241cc214849b17f5018603093cb22e205648ba81ab22ee126408d41ab82b2067628e818703ca16920acc0bf0996111c0ac84d50bf206720acc12f20e6051478493cb02b245c20cec5170a3a07845ad4159a2ee129c2128bfa8257111c5ad411b97f6108c90f8f08817f091c05f9171279637c46f9819d0bf2181c2a840bf848e11cc8ba80bf22de2bfc13740bf817e43e4123917508fa111c8b983cd02b204ac7848423023606ac8bb4235884608d20acc0bf048e49dc0ac40bf848e45d405f8453088e3efc8b9813d02523c248398423093a08d611a8288817f45d48b78aff243a02fc0949177218241cc24d832d04f9091e246916f028a3c2423e814121f210ac123426fa45a45c420d8bfb093a1264839917703ca146a123c0d5008a020434186650a220fac8b883c7245908762e99162840f4f2c8b841f58386072e09c907282eb081c4ba417182ea1e1c13f81cb003a05c2063c2f504de14cc39084c1018d072e0e5893108821e7c2ec41cb926211043d781cb0b1210ca0e5cc7909f230ea0b8c17102ea179c25b84330a920b845db84f9174d05c605d817103961c7a0b8c4f10f0e24c4325853d02e207d40e5c787126206ee325856c82e305d410e84f112621e1c909921102e213c43c383711262192c3c886b302ea09fc0db81bb0e9609bc1148dca82eb05d40e541f5986a13e463941cb81761caa0ddcba509f22ed201dc389130a00ea0dbc1cb003906ae0f2851c82eb18540ba81ab0f0e13c466e864b126106ae3c386b3092d029e05383fb08ad05d63c383730e35059e25888ba8037024c00d41038bfa233c2ac923f08a6487c223808902ce4acc18740998c2e02ac04c92170bfa091c91f40998e4a06ac04c81030ee9026628483730c2e026440f81b70cbd040e0d5810b03ea18ec055850906e6040c0dd817302ea1e2418f844701121e420d5c0ab0a120dcc30b803707e614ec0d5851525f2197c3268318862f0dcc65f42d392421bf492486e90e790b3e177831a84bf0de412f80f927421bfc391856e84bf14240558373113606ec0f582d2849f184412f4237864a1252119c499083609f439d8669098d060e307875c80fb355c150406d899a145a019c9f100662d0c3d38a9280730bc417a89f4806729dc5a18ae88017009401b803300721934325800b243e01f40c183a500da08cc044843111ce0e5c595809307da0e8448a839924f609fc2ea82d10af200ac427843b25c64d1c22d92e6800f05840034233804a00dc01c842f07aa133c20e84128307192c1298d2d0b06093c1e7855f062e02241f680cb059e0244217934d088a133c037851b046e10ea03ec025243e0c3c012921f0c9a00e433583a500fa287c119862a80fb009490f80390cd60e9432585fd0bea192432687e72762239c03e8317079e48ec267811906a215fc2b482e9030609bc55e47e7804a)) (q (ReplayFast.packedGroup 6 0x3efc8b184550e621ee40564041801e45cc22d803722de0f2c34086b1069a10d201bd3cb0011005e00390f9029649dc00390f90396005c030901922ea45bc23f800f22e60f2c027800721f20054213929d1f7e0fac397873304621aa45d880a322ee43040ed87c7077e137c22b4017801e001c87c8df11be6142439684568013005c00390f90012003c8b99171079a018480c81311e1204d40209175046a108c7df80b508a619943d6916e802f001c87c800903ae45c400b9175093214748bb4017800e43e409a8009a2e2001c87c90730012005c24e814b22e9005e004907322e200dc8bb800721f2018480c814b22ea070400b4037a2e2003c8b983cd08b241cc022841100961ab46ab84370b320a84266933d25a2157c004800721f2076c034915900d6013433f916d00a243040c082b7004200dc1b484be80a3018480c83511a423efc0288077015901ae8ac8061203203740c4806b21821eec937916c80d7062400390f900c2406404b81a10b263efc8b1804701a60282034d171001e45cc1e6845900961ab46ab87d5086d013600387c721f1012e007917322e241cc1e684590012018480c80dd00de024c0f781c9162645dc860916d25f244ac026804b086e1d142dc820322b1012e04b8579001e1f52022c061203203740079173079a116439b873b1aae48c421b81ef03922c4c8bb90c122da025c2bc87d4801341cc8b8800f22e6018480c8f09008201140258009172d012e784842522e101168399171000e43e42538029830e45da004c73b0e7e48c434580b10909001e022806b000e071c007917300c2406404a804b1f7e034435180c90d221a3428692f3005225dc034800920e5012e022806b0096001c0e3800f22e6018480c809b22e2046c2cf808125e601e43ef409b813602fa040c06b00c24064025916f009e001c0e3800f22e6046c2cf931526b6020204ac0bf001e45cc025916f0796018480c800708b6037c7df809b22e22db406a408181022e5c04a8f088137003c6f88df30135037e1e586a3158a10d204dd22d07ba009401b84550cbe06a404d40d580d6003c8b9800708b6071c049806f02364fd205fc00f22e6012c8b783cb000e018480c90c109ae09ec360816101ed026e0998bd3015901e609c8129036101160079173009645bc00381eb00c240646f88df322ea026c8608079099a01144b6827106da1dac0b54079a2ea018480c800f22e6001c025916f0136430422d83cb008a01e4370811480f30774285800f1be237cc24c8d0122e248b420b83dd0a82310c20680788137037c0c584d70f0624f413d40958252001a035c06b22c6456415f85d322f101ae15991588097045c93b8f09084a081a004c1391e11001e8bb804b001e45cc003845922e200248ba806120324f2c8b7847f008a079420b922d0ab600dc4318bf1039a049a022c06103d60552004d1752796109c8b74007809645d4003842d1e12002400bd27722dd00260259175084e001e003916d038a003c8b9809300c240640048f090082035415d8016801301148bc800722da026c00482bb01290026025917500c24064035800900de41cc8b893cb22de11fc080409b81b2087204ad177008a45e4003916d038a003c8b9809300c240649d486b925ca1b2c05f8fbf012a014404d8189031602b4860827f03c2033416581f722c5026e0e2800f22e6024c35c86cb013502fe0e280612032064404dc14104390116003916d038a003c8b9809300c24064162804522de04f47df804701a2026c05f801780d2005a04dc04522de012c8ba809b028a3c2204dc13d1f7e018480c80d1008a45bc003916d058a0714007917301264f2c8b8806f27ea4cf497c809b0fc9005e9478016827b0114229916e808b001c8b682c5038a012c8ba800f22e6024c030901908fe011478481590012209409e4101801e45cc1e580612032013c1f5872f0e661ac43548435020213340c4818b12da43020acc00f22e6024c0259175000e45b40e282c5008a3c240309019253a3efc0688b2527e90116034842901aa4a3c0224007809645d4007917300c240640ac916f009e11fc1e580071e1210a45458044800f018480c804b22ea05648b7847f22ee001c8bc84010af23efc04b882501be4302003c061203205648b7804f22ee45640f582bf000e15dc04b8095218206cc0968fbf0f8635c2003c00f22e645642d4916f22c64be48958279000e1baa0acc0bf009645d408b81458846081a08bc0612032114c7df8191034d027637883210de5012e08b9177009645c404e841d22dd04f694e8fbe813b45dc08b800f22e6012c8b88459095a018480c845108a63efc06881910d461a4435392f3027a07d409c80c920e602744bb84a302d20a2c051413d884a3c2208bd17700c2406408b813d1e12010406a80810d064cf42298164827b49dc08bc1170237034406a85c91f7d045e0079173009645c422c83cd22de046c36686ad0d06018480c804f00de024c0408f0903ea4fd4158813920e6037408b813d012a03342f581e122da43041be9356827b018480c916f009e003c8b9804b22e211641e6811b0d060204784813920e63efc22b8191013a14243ee81688237355c007917300da10d2025c0610095044e1538516809748b420b85170a0209041e184ca801f11bc2258fbf022643e403090190322) (q (ReplayFast.packedGroup 6 0x1b8a040c6d9170d01f61b7810319da0ba41b785da80f31ebc2e5853f08de247203ac615242d01ce1b582e5055501c6309855280df0cc43ba406b81fa30ba034c5050809019697c857280c7479c8d88f4723c245fc22c84a880c303f4127405d816e1752028cb0f0ab1013612e8e84807b2ddc52a8b1d0fb62b22014c11f0ce62b343da8118803f08dc383800517f5006e29d8514801f03142e84005885a12f2001c16305a50006028834b0a02192c266800f036e08a4594861719da04fc3fb80290e0200340cf858d09ce007c0c2817b06ba0d6c2fc83e500c60ff40018477244207fc93b8453019a07f420482b10002174c00d83e7184a00143d4804d00ba00f48c590fb22ce461c22d809c80bb0edc84d908321123e340e98074809b46bc8188f431fbe468c3379114807b0c4c50d4019895a18dc3864005800a2b2c53f85691f8a43fc8b0901f22d6064402387fe800b102400287a3003215a453f401988be406c0329074800b117c20481d3000a0064319842517f62b7c3e9826b0b55006622f8ea100ca3ae2002c1d308be10242b48019000a0ef475d8ebd04c201ca002c45f00ca129c13a8004803734046778aef0e1a006c19181c7039a1c1c5f28af307460cd47ec8f3122d21edc8dc40018bf200041f3884119de04ec38681cd007a1a24646403d839a322c2b18569232d006e7b1919523f6006631988008003049c4308637095a006c0008019208640fc8238af1204d006601e8eb11ffa408481a8019208100f6231803d03a2013480e8ea904c60692026c4a717f601342128ea0809b15ac02e8c55206616a4811403d9fee3fd47fc804d00b9006e204803d00c2006c231806900ca41bc578907880cb03740324069a1f6461c8ae8fc30b5206444ef406583a2129c0f78c990d5a01f44f6401b984a3f1c78b919320fa463401f80dd00350186612806100d2037403291e91fc63d2c8f2803f0035019606e898f00ca1ab4890807d223d01a61db8ecd1f1e427406785f080cb0c4c56d8fed00323a62030c06508c6159402e9103210246947e58061079a08ba032c4630aca01740308af113da17c47a24061a22a3d0c8478fdf04c6070c0d2405d971e277461d8b47061a13d201ec03d00c201a403291e3223a426c02e8fea80d3449485191ed00ba3fc2032c46115e23d844f685f080c342147e991a7221201761898ada807b46448cc916115e2462a014c00f00a2192c28081b7045233b401e86170fee044c2718028807b1404325800f00a206dc1148ced0c2e1fdc09f927b047e00a69318386803f173422b400f801e007c04b817d04ad007e00785590a42180c0954013867629e457582171689003e007808100de00f2007c0810c9600f4280800d087a08fc03081e713860f8406583670bf6215417e860505da014400e801f0f321fdc16d81db03ca06fc285834b099a112c223846f09b2003c1a48065094a28cc03480ad0026017401480d900d601c485c906b0a3e452a014d0b5005206347d8406b802603641d1807100d644f4706828480e33e447dd8fb71f123ee4070846106fd01ae1d1840f0506377c54b406980d2429487490f120b243b48758f9f05060392034c2a3082a08640358dad00d20882032c14f028e0192035c1710a521ddc37f81830c3e21ac321830524a603f416f4069a0c243f47d58069220d003e007806b00e20a8c85b9145226e44fc14e8fb280e304b405180710c1901ae88890ef220241748858fa300d30c4c12c82b8807b007c280803d019605ec03c85eb09d5007e280801e807b0204028801d0a02033401e806906d207f41b4865b0b9e00743258b3306ba01ac126862d0b8101ae035861d0c521542035c0bb069200cc03590ee80d3192c28080510f22197c5618095071a0d2405d80331ba100f63258501166600f42f9835d0cbd00f60348501019a026c01e839101420ce41a28122815b0a8c051c41503da0862050c249033501a61c7833e807b02043b0850100a2192c066809b16660ac400e84cd03fa048c30a87910c6e13541ad84ad029e273428e8d01028e1324273846504220e2401e80690546105410c81ed0e8e1ce4525406982e2060c05080b501460be41668069015a419483680b120c502b605f9013015a44ba05fc1830c721d442d984a702be120455f83e917f502d687a90e91dc643cc00c90588147071405191331dee44bc831913108b6129c2128b628147028c832906d01633adc102880081470c4c0519013015b3c0489d82630ff1028e2b4834f03da2da2050d14f22a2453477f906b094e1094195409b8bf21d4a04ac65f0be60d7a040c50108820ee4270851302f6020a00fc01f1bde0ffa03cc17b1a7e15ea030c65b00c101be28e800c80d305c417c8069059a18f43a18759135a26e40b389ca80d30e543a1899c80a301a4280836b0b2e1474028406b97ca31fc0f689e080d301441b585010c96139424340618be648d2028c5010e02151400685010c960dac65a84e6809b15a47fa404b937e101c4d24045a02a407c12d8eae8087113429a40418c26010a01bca6f17b231ec5718bb505c22cea014d0b5225244d48a085a720cd005e64583d118bd002600b85650c41001e00390f9006e00240144037806e45bc00b842b1e110026004922d004a018480c80171e12001c87c8df11be6010457b828901ae) (ReplayFast.packedGroup 6 0x58601c813d0252056402a88fb12b1056e0698b4682b300e4518405d8a6e0dac302805c826712b402a8129023a04cc4ac412982522cf20aad04522463fbc56e90a0828b4be40fe8150801f32240074141a53a091208dc7db19fe4e9206ac2d50262084c06a8bcd16062f3c08d8b690ac2265a06ac0d501a621ac59e40d585aa0504069c0d301a9050659e822112f904fe35b8a7e82773f041318e8c818b03145b48833153d03160b88627018a2c0c09d82ce818b0e9c4198267151e0314564403d8dfe1d3c453803c81bb162c01c80dd08ce2cf43d98a6d060e29aa09eca130072285209dc23905de2f145e78ab517960c4448741338072256a098cb7113422c445f68c0311f62f12020c12b026201045888abd052e2e7a098cab115fa0a5c5ca4041872a04c45a88afb00822a92098c1cf15320b8457a412b97422dcc60881cf178d04a601c89fe824b0bac2ea4055985e00e4526401f80aa007a082c475020a124208dcbcb09762f5a08bc61509aa01dc3bc85f90bee156491f8b29000214042238bdc821b2ffc533939b022e27bc0dc810d18cd045e635858f14cd04365ff859514cd04062b88125050e44fa049c26b0dd902465b38308811f15a48ea408d821608a203ac7190fd1015605d81011196024c02a8839012601544018075012601544298b990d8a1d444a5808d107a1eac42388eb10950236049805500ea214c5cc86c5248e252c6838b6508f6084c423845d10ad015641a8075011e023404882d900aa045c14c865103321a1439493a480ab015410b8d1d00e9015616c810d00ea023404882950dde1a145cc888300aa224208bc2d70e4e4e92086ccef12950156177808d01220b6410b805480eb01d43fe4093925201d43fe8101021a023c049808d1232232c0f684dd08d6241a086c883021a23041b581011196045c4948b9915521b14479875101fa1f2c483411780ea252c08687d70c2a155a086c0750ffa24a408b8b990d864d3c08641178202232a03ac94b24ba01d442f88c1011e024444188ed106901d6055808d012233e403a41158a0e3372086c78d1105040608089291296246449584c9068e1854047808d021a1db434e86a5022a1e3408b811b11c60ab492d87e28237143423583471256132408687690d8e12b41e1893f24ce237208ac10d0ed21b1c4368867022a21a208bc10d0ed21b1c45288ab114604562868167078624fa086c08f01261cf490188e28203252c08085011acd04060808709194a17e43a44101837624a4460864b0202043408a84f109f62ea414d87ce822b024c048811510ea2d2a08ac08f01220d62086c08f011a220c3fe878d0e261a1411d82ad11e504064a385bd0ede217a064c0c9167903de51c896303da29ba078cd311a66197a072c10d18b503868c482631eb1031e06389d0809b013474182631f590136134804c81bf085c10d8293150e2dac56340dd8c46189c50c40cf8436033a06bc3711521035662b8b8f1876277460a846709fa12c447440d393ba03f461d406b80d6272a068c00b0ee5033e10b8ad281934e845db40c78a1a272205fc331015101261a1830e807333bc2648171017e06e40248a4b045600e4505923f0bee13540a7813b057a14b43e084ad1436032406380d0819348fc29687c101a6148410982ef0c4e341c37e87050bda1a6c29284a1093e10ac7624039949606e425683e501922ebc2ac86030a5a17dc26a82bd01a2034c06389f5140a27f4313840707161d5c01c850b0a1a27dc64a8a00818f034c0dc8615018e286450880cf0715031e06984ad0c4e0bbc06a84db14aa0bcc52789810c16288406389e881ab29ec1978a5681a71914321858b156e2992068c2bd13f228bc5078a3708ce229c32180d081930f9425682130191034634785e8819f496c38740c99436296c50580c599a6229a024c4c902e202fc52d89651476012450540bf915a12b450d8a0b05de0d1c26484d514b617d42fb8559042603c42b68964809307b407e87cb0eaa1abc34e86a107560ea44938049061102ce17187d8815f1974057403f807e02ca053c509014d01a61a98068805f00bc34340b1828e1b9a056c7110df9027627d828d051e064a04dc2fd045902060dc8c7900fa2cf40408349082e027404d80bf02e230bc05686230c4a2dea056cbb7015a105c3d980c5072e032432386130a5a178c2ac923f0832084c1f2870b0ace02c41008705095a11b452f40c98192163c52f40c98c8e119c1c5824307ca1bf417d8520818b2edc056858f142902fe03e8081069202d626483f881630c7410083d914bd02b6323861316de29045fd8c030c4a080438586ff015a106204ecbb7013601f459e80810692184c384809d16de29045fd8c03180a189410085330e161bfc0ad80ad8ace119c109845d185d027603e809d0136019428b83e30db6111c28e80c3066205e43ba409d8ee2079c6a285d4813701f404d8521247e089429d809c8147176c676409d86ee1aac1b584be813701f459e808106920ddc355809b0ab2181459f409b8c2e1aac5e984f106d60f941bb8213044a2cfc25f82ed0bf60fd46178019023a16b43558277114e318c55b89b881030f8c12980070176020426a85fb0bee48fc04e822b0142026c59f86aa81430e5c1b5805d81821b4402e409d812a0e5c35592210137317c63c40959912)))) (q (q (ReplayFast.packedGroup 6 0xa605d8c18803f16c43df40198a120dcc055831700b20aaa00bc4fd00c1004603e8095002d003e17e9234801b15c408082811fa90016677800f001a1c2400281b90a3a032c5198124801f0d1c00681170a2d003600c892b003e04d44568d01125e00141a384d50bee1564594923f0bea0cc42b685b5001a0b9c0088117037207cc3b08007025a003c04780d312f9007e00c892f000a0d1c26a85f70ab22ca491f85f50ada16d46f1800d00ca0b9c0a881f9019900666778005001a0b540dc8761082e0064264801f0f7a00bc01880290072163c08f4039800a003416a81b90ec2105c00c84c9003e1ef401780310052000401c858f0d2d00e600680050372007c0008b39003a1d9410482db0bae1ef40928065244e00a43b0807f16521d1c026836701d2105c40b804503222772018c119003a00040988655102d00be014800d000a06e400f87bd003213240b884ad082e0b6c2eb80d100ca1d8459c82d50c2e1e3c0178655000249341ba81890d7a095c01c923f04a2180c02d803109a100e6229877f006304ec0ae803f0256010478e859d1e9500be0b886db0d7e0f9435b8c57007a1c2c39180c48053003400281b90f7a105c032876105b6175c5258029027e1afa014c019001a001400f84c905aa2b3400e816114e1007e0068005165d0066006800505b6335459481270c6e17dc0288227247e17ec0dc841700ca1d842eb8b390f7a111c00c801f0dee04641fb8acd0cee1aac25d80e0803f335493d82dd0f320d7c32e801e803308dc62b86b70965003e06389c0801b006400285d519de06e4007817504122a8400e867f1466003406083670cba007c25684c902e21d9400084570bba01fc1f2927716521564052852d14fe04a409e805505de011a00fccd50c6e2ca42fc89128033175467781b902ea00641a3892f1256045c26a8171095a17942fb861b247e49dc1f284470cea1e7c53f81291506015438785330085006667785d502ea105c00f84470f3e006200fc3970a424be401487a30db6292a00cc00511ae17545198cef072e00e40688ced06ea083420b800f041205d430b80a7243e00c41098b29044e094409383e50076007c3bf87cd02ba20240d185f902a60064014817119de0e5c2ea81750f4604a402a86d501ba288a00fc127072e102c1058b590c6a00bc00f403b872e19d45668c5f14fd00c60b883310baa003c677817519aa15642908031014a12b429683e5007629fc094813d00aa1c3c023c625008711a413240398a12114411d923f08aa14843e085f709aa18dc25685d5000a28cc0fe8b2902fe084c0c2841719de0e5c0ba92f90072010c52f8a6b010e122a017c6ab012619ca002c617000a00bc2fe9216805f011c0028539005e262c2fe82c70aaa1dec0514047800a17dc31b84d519de14e403e808b0a6e02d40a7802f07c6066c04082d502c2011c04286550b1e056a023ccef00fa00142fb85390c6e022c2e98081016a0b540b0802f0a7614dc0f983e30336035440b858f0ca900be00285fd0c2e4934305800507c614dc0cd85f709aa18dc29c86050c06020403e865d06d601cc38084e7088e053c225806900de1484076829f005e00e60b884d50c6e12b4677804300720564566852b12b1010e05882c10f4500161f18559247e014402180b70cba0dcc14f8063000a025c02383891801011e2ea844725821e7c67780cb03721742002c0630ab202dc14f85d5247e49dc9e582a506e6197432b804300fa0f94028808107c609fc05084470f3e02fc6778175008e32ac0828004808f17542ac821302ea10e40dc84ad0c2e05c4099867501621ea43f98635029a051c2d986090fa209d40d682ed0602011c3f2875501b61a4435086a7060603fa05fd2770baa0f942ac82130c2e17e4303848906ae18dc26a83bb02e233bc2568133029a036c0ba84c301621f443f98275035a1f9402387550d221a8435380ff0ace341c4c140a18e0213a2031c0b70e1201ca002c39724ee4f2c28b8447014219cc5fd800500c502de91f845102061e42050c39701261e8c03184af14b5024e5668677095e024c593810d1ec6135c76f4081808633bc04040438c2e2f4c021853900b9010e91f804300b9021e203827313a101a61cf810306a6021c1fb80690a42141403782a501da253a00bc05d07c601f405d8349002e094c0ba8d2d047a0f44223919f238e470c2d48c8c802f01f402e83490176022c30b839707a2471434a860b002e14dc03e834918321e8479a87b1085a1d345378a3901ee149a00bc39707a238cc00b862f02de0e5c0f98016811701cc30b88810a2d01ce32e80730ab214843018447022501ce14f85d500e614dc52e40738cba48fc2238113109208941f183890a2d017603e805d247e022c03984770bf618a4316834901760dac36880b7150a49dc33a407380ba156403980bf06d6014425f407380fa03ac02e8051247e156405f80a1073a114c03940a18186160405040eb80ba48fc2ac864d0c2e0bdc38e80eb073e0f5c3ad8a9b066e0c9c08584cb02220852075c39305ee05b402885590c9a01f430b822306ca05cc07a80ef01d20ccc0a2408b86d60f8c045825305ee1df2045c051247e0dac1f180eb1a5a0d7c25f83d3011503ae2ac92f9247e19341f1861702da0bdc316887d075a152c07580f501e60d9c95983c302ad) (q (ReplayFast.packedGroup 6 0x1462ef8cb10105013e00880f3162e03c4297803d0e3a2cfc17f803b032a32c4307864d013e17ec1768607085e002402880e7009d0046008803d0e39029648680b080d7014c03540a1818202b2022c00912f603ac022402b814203f4052401ba4f6006a007c36d1032141c015807d00d6003c087804f020d039e04380b701ca13da071c03101e50376004897a81b33a9400f902c8183028c07e8096810303040408629099218da060c3f7014f03cc02f80c6810302041fb81228103029c05e808114fd02f60028a78814f0014014805f1905008603e80210921025604a80810052285a04aca1900be2e2a043c0b50a1a02da00fc41f003d01fe211801e80ef109400f4075896a007a035c4ed0219014e220810c809f110c086402b82ee0432012c5030219008627f810c802b192c0864011800a0042004c0b509f6025a000c06b00a601ac6778009177a174c0028001029e007c97c8c5d0b0e29e2000c0050002007c2c7858714c10006000800d880e007a000c00524ee33bc03580e3001a00245de863f026e050c00080210ba6009400a8075046e0f7c1cb867f00560d2c04181df009e47ec8c4903d2236426487182b501b2062c38a850f14e1013e114804f093641b482f85230829013e81f911d23e2439423f804f017901d62bc80dc8043174c00a80210af20fbc130917a80030004014c58f003d00861ef82610f4a462a000ccef001a2b341bb863700d6038c00280210002043400f8407005212d448040218bf6171428e400999de01ac02980090c7e050c93b86370bf2124c2fd800d01c60094002801f243e008403a80a7010e00042ea82db00fd01d66a085d48013038c0a7921f0df60022035c4a5029e0f0a029ca7f003e16540028c82801b009467792771256053c00f921f25f24a741e1802301c6094c003800d0ce229fc19e825d083a4522006c0050ba617bc0068a7f0b0e27aa014c58714d100960128077029e24aa012c02506d633bc93b8029029e4be494e83c3055e038c3b085d30002145c3388697003e475420e91ce805300941b5864d19de49dc00284a50c6e18fc07187610bf217ec2fb8143092601d400080290a86007c29a81370182025402986971ff601ac25a91fb083a47d2035c06b1679025662b88170b0e1a7a029c817080e31c42b287a4804b33bc93b8005243e4be494e802500a648b415485d3080602543c080e6812b15f41cb814f012a19c408f40e7880615f41cb808701bb007c053c421084e1b5a04ac01f029e1b748e04087803e19cc37b86770736039a02ec2f105de029a01ecbf90c9a01d4000836b007a022413f808701e60174198879f175e322404a87c104460c2c0cb812124de113c38684cb01da0552043c01f010e021458b858701e1021e1bb85990002043406e8089010a190c02e8bf901e626542dd8639248e1d440438b3d185e02ec1f4884c810f265407989d5179a009c043409b86d6026a01ec1d901ee022401e81fc81ef03dc0ec808927b503de0ec80890fd207f2044c63b06de03d417482ab06de112c22a80490c961f14044810d24de1b4a07ad2f90281018e0f68062817702ec45440f38176321a023c0bb008d011605d804481cb02ec0724037817600da025c0bb009503c605d8c8a806702ec01940ef81761b92076c0bb0d2903ae05d835481d302ec1c140e1817625fa06ec0bb0e05036e05d8b7c81ab02ec5d540d381763132068c0bb12c5033605d8b1e818f02ec54240c581762bca061c0bb17c902fe05d8bc2816f02ec62d40b5817631fa058c0bb172502b605d8c40815702ec55640a781762d72052c0bb1749028e05d8b4c814302ec4c8409d817628aa04bc0bb13c1024e05d8ad4811f02ec4df408b81762962043c0bb1365021605d8c8c8103161c00f40579a02015c0f1837a80370fcc00d407d88e20432016c02d021901e64dd80fd183901ce3c280fd054501be6428aeb17762f7c1708b4480d307cc23787ae80cb0dcc024406380c203ec0c940618ca20a4449386c50d0a491c3948309013a0eaa02fc595003d016e8e791cb09ae435202cc4790acd00a601485c280ab00a44e640518052017a026c02904d90126014865e808f2d341788bc2808b2d74161890c80871404086404180521fda01fc0490c02487a01ec0290a12193490a403b8052496a01cc5bf0a6100c61f4801e805f2f4c014c03d007212b401d865b005200bc94e803d055e00c401cc02925f200a401786590c2e196c94e921f055e014c020814f029200e46f28d11007e3702020c02f0cb60abc01486590c2e38fc6e880f119fa052c6d7803f837a30a201cc029029e00e201ed2f9005100e60a18d3a8053185430c8039003e1d9c014870d084a39a2014c767003e00e49e5842d005100ee5708de48073185430c87670e1a335a018c01f0c3212e440e402f8ba6185c30a8123005e185c30a8ad718a202ec02c8229006632ca017c6190c2a007c01793cb085a132c014402f8c2e185409185d315ad00a62158e5e803f00a400f8345005e30541e18028803f00a401881e917922dd46048031005218541ca8b150c260bbc0028079181e305c2dd801f134e13ec01383810f2e171c5f9821f0b61007e014803100f2305c0148005181e2dd458a82ef0742185492d81191746097c56080ad003d00c660a802f8052001460785891495) (ReplayFast.packedGroup 6 0x2be407e8988805f08e40ad402384aa094c017802310dd00f65c1891f188d0006000806e80730004566403780021e4a017c001244d000e31f8002804f18dc001402180020e5a00fc54f006d006e00689ae802700344ab400f801a261a004c4c90005001600f8a5b001200144b280130c8a003c37c4013800600144b2801f14b6004c03e8698801f003c00e40138006007c52d84c914c629c4286806d09e600244f98a0b00ea476c1a28a1b05de00e405e40058006002400f8a5b14c629c42648505004e03e4010849100da14342fc85ff0c0e001425280130452015400d40278002007c52d8a3b14e2282c00489f30a0a07b427d806100c620fc32283b3105a01f40ae806a8013000451d8a71005e25940f68027003e296c5318837000613241f880750a8e002429a402f8006009c324801f022a296a013c003003e296c013820f12c9009e00080031506001453c85bb0766007c52d8a0b0c2629c451d8505004e00bc3d58acc803f000c505801f01fa00f4538800514c62dac0488a2d005e004a00fca6312ca00f45388467095e004400f86410df20db4024401f807a29e400f8a7109f2282c309815f0c7203e492380430026159c01d8a2c8087000451d8a71141613e43098639248e01c402c83730a32286c5618a2c807b00f4000804314e213e45058a3b03da298c257925511d5010e5318a710a1a010a01ec50912c9007e00185bf0b7627cc541864919b900360018001179a30bc0f6800b16f22c841778a5b02362b3c0028c3708f6086c37f867b0e460ddc33b83ab167e0b5404d400b99de000a000c003068e00045318001007a296c001800d000200f40b8800b003e0014022401f803e000400580410eaa1a845b28964801b000c00f8001007a05c4020892b095a012c006401f8006000401e8171125612b400f804d009630bc50a846700f6024a026c01f0002286c001804d000201ec0058041009e25944908a2c809f000401e8a5a809b002c000803d02e21c14347801114b601160018041125612b4022401f8006000401e800b008224ac2568959149a284c03d8a2300ce00c40088a60801b247c617400180060014001805f0066002c020892b095a00f402681b500a200041f292210cfa45242da9011009e00344e9811d18610006001804d0066000400f40518006010401e8217082a033c3c2805111c2037c03d8a9c80a3010401e8072809b00cc01e800b04521cd43ca80a901ea12ac0f9875f0099007e20b801e809f010401e80788097002c020803d0b21011e75280772059011645388eb0062257201fc0010005007e8a49147003e3bf200ac0310cf1002e00183710a1215b401f80d703f604241e2800305920d1c005921f00ae00540a84041800601040028b448083017c50540338786000a00ac003075e359c3c885a10066005450386d2807b24bc001402b8056016a01bc54d111100d612a8253019600d4093403383be26341e0402d84720142015c79d003e020a00dc00322aa455c03f80011e050066252800280230014001c0a70476000a004c42f0172014a001c01900120dc400d80a3003200ec0088009068201740758171117e02240018639248e0c0c10980330ab214b4027401b802a00940244019814200240088341016e00640048003008a01040218645003500660b880090112000c06680191679006e0b88003014900663e584af0eaa13bc35085e10146031448780c68023006c0b880a30032084c45f80030022002404480191bc60da402087c9015e1b7c2ba401b80320024044808c8033028c06380090112006410b80c4803300646e98171000602843cd401982e2000c01d859b017d004607586530d4200b2004c0a3002200240568171000622fc32386610d1e02dc45384af01690046008803b017d00460048003015a005c04b4009818602b4051800900220264071401180120f94001801101c600ec3e08036802300ec07584f907ca004402387968023084c29080328013000c0048011015a02d405180c5014200643cd8063042e034200cc5e1016e031c04b84af0ec50046056803d01d622fc05180090006004431c8751003200ac3e580d48033000c00480a3014225ea008c03d0146000c5db80a101b9000e00180f30b7e0314044803d017e02dc056800301e616ec04280110032025a008c0a301fa2dac05a4003800602142de801101320312008c0ad016a004405180b70ca212bc0568467013e025c07e8b6b017d004600180850b7a004404480c48023000c04285bd007a0312001c4cb0e1a042c0088003003601a40558087162e028c38680f101de0034025808b01fa201405980da810f021c03691fa800702b4008810b01461c3404e80d50006023a055c0530f3d0276051865108ce027c050809116d602ac10b809c813f02ec049c4831bf60322045c6510c9e034c049808f17a203f40314011965a004407880a30052026404e80d10006022a016c56700560c22001c539000600b2041d1d521ae135c8e840518496315a026c0d9205500f600880f3009a02142dd80e10c1e00ec01e815d17f2025c06180b501420ca201ecbf90076002400880f3009a02142dd803d01460dac1b082ed0c1e038432986a101420c12027c0e501d24832026c03d19620dac326871d167e0d8c30385fb05fe013c04f805103aa077421f804d11e1))) (q (ReplayFast.packedGroup 3 0x5a007c007006205c400c84ad0082190c2dd80170dea259a006c0290009002602f8004800f002428280270bf2020424740038d92002c019800d000600d409c8037025e002420b8011000a001c023800f004a019411487fa800f0014019800d000600d40038d01026a04bc09c8009082e004403680150366003c817802d01290056225845300550036019800d0a1200fc187806500761d840108011045200fc3fd8039082e3cd403b91c0801b000c004801102e200cc0118005012a005400689b4802b000c256802f05de010c47080150079010e0148c56805f2d1c2c48b44804700cc07c8023000a003e003802f001e) (q (ReplayFast.packedGroup 2 0x1c0058b170012000c00e80010009000e00580190006001a005c00d0012320a003c00f13b2002c003800f0036010407e84fd001a004c5c68b650e0a1a3c241846718a5004e25680191905003e0078007001a002c0ad400f800e003c02f8012801f001c0b88019095a2c5c020803100be003c4b080fd003e) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36746 : (runProg 6 (evenMask 217) (s36746,get4 s36746 0) p36746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s36746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u84 84),(R Z7056 u85 85),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5080 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R (R Z5687 u100 100) u112 112),Z1765,Z1765⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7229 u85 85),(R Z163 u12 12)⟩,⟨Z1077,(R Z5188 u84 84),Z1077,Z1077⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨Z3351,Z6716,Z3351,Z3351⟩⟩,⟨⟨(R Z462 u12 12),(R Z4608 u107 107),(R (R Z7424 u28 28) u85 85),(R Z462 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5346 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6068,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3566,Z6799,Z3566,Z3566⟩⟩,⟨⟨Z647,(R (R (R Z4951 u63 63) u90 90) u127 127),Z7602,Z647⟩,⟨Z1565,(R (R Z5487 u63 63) u127 127),Z1565,Z1565⟩,⟨(R Z2664 u116 116),Z6244,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3778,Z6898,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4162 u84 84) u112 112),Z7106,(R u65 Z21 65)⟩,⟨Z887,(R Z5105 u84 84),Z887,Z887⟩,⟨(R u52 Z1826 52),(R Z5759 u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z3022 57),(R Z6496 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4368 u63 63) u127 127),Z7287,(R Z269 u38 38)⟩,⟨Z1114,(R (R Z5221 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2202,Z5960,Z2202,Z2202⟩,⟨Z3390,Z6735,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z522 76),(R Z4654 u112 112),Z7478,(R u76 Z522 76)⟩,⟨Z1370,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1370,Z1370⟩,⟨Z2458,Z6112,Z2458,Z2458⟩,⟨Z3614,(R Z6823 u85 85),Z3614,Z3614⟩⟩,⟨⟨Z680,(R Z4997 u100 100),(R (R Z7646 u28 28) u85 85),Z680⟩,⟨Z1606,(R Z5528 u100 100),Z1606,Z1606⟩,⟨Z2726,Z6294,Z2726,Z2726⟩,⟨Z3840,(R Z6934 u85 85),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4197,Z7157,(R u1 Z37 1)⟩,⟨Z940,(R (R (R Z5131 u84 84) u100 100) u112 112),Z940,Z940⟩,⟨(R u102 Z1905 102),(R (R Z5788 u63 63) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3124,(R Z6558 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4419 u63 63) u127 127),(R Z7322 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z5988,Z2259,Z2259⟩,⟨Z3449,Z6755,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4708 u63 63) u127 127),Z7513,(R u76 Z585 76)⟩,⟨(R u76 Z1426 76),(R Z5404 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2547 121),Z6168,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3661,Z6848,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z7734 u28 28),(R u7 Z707 7)⟩,⟨(R Z1655 u128 128),(R (R Z5583 u63 63) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2825,Z6334,Z2825,Z2825⟩,⟨Z3881,Z6962,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4254 u90 90),Z7198,(R u65 Z70 65)⟩,⟨(R u52 Z977 52),(R (R Z5159 u84 84) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1996 7),(R Z5821 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,Z6620,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4554 u107 107),Z7377,(R u1 Z398 1)⟩,⟨(R Z1206 u56 56),(R Z5292 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2332,Z6028,Z2332,Z2332⟩,⟨Z3517,Z6776,Z3517,Z3517⟩⟩,⟨⟨Z606,(R Z4917 u84 84),(R Z7575 u85 85),Z606⟩,⟨Z1496,(R Z5431 u100 100),Z1496,Z1496⟩,⟨(R u52 Z2617 52),Z6202,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3729,Z6871,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5056 u63 63) u127 127),Z7778,(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2944 57),Z6378,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4086 u107 107),Z7005,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4128 u84 84) u90 90),(R Z7070 u85 85),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R (R Z5086 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2964 121),(R (R Z6454 u28 28) u85 85),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4330,Z7241,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1083,(R Z5195 u90 90),Z1083,Z1083⟩,⟨Z2164,(R (R Z5865 u63 63) u127 127),Z2164,Z2164⟩,⟨Z3357,Z6720,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4620 u63 63) u107 107) u127 127),(R Z7431 u85 85),(R u76 Z477 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5353 u90 90) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6074,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3572,(R Z6808 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z652,(R (R Z4965 u63 63) u127 127),Z7614,Z652⟩,⟨(R Z1579 u63 63),(R (R (R Z5493 u63 63) u112 112) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u52 Z2670 52),(R Z6254 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3806,Z6903,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4170 u84 84),Z7124,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5111 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R Z5768 u112 112),Z1833,Z1833⟩,⟨(R u121 Z3046 121),Z6512,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4386 u107 107),(R Z7295 u85 85),(R u102 Z292 102)⟩,⟨(R (R Z1125 u85 85) u118 118),Z5229,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2208,Z5968,Z2208,Z2208⟩,⟨Z3417,Z6741,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4671 u63 63) u112 112) u127 127),Z7490,(R u76 Z573 76)⟩,⟨Z1375,(R (R Z5388 u90 90) u107 107),Z1375,Z1375⟩,⟨(R (R Z2478 u40 40) u64 64),Z6120,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3618,Z6830,Z3618,Z3618⟩⟩,⟨⟨Z686,(R Z5012 u107 107),(R Z7669 u85 85),Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5551 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z6302 u85 85),Z2735,Z2735⟩,⟨Z3861,Z6940,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,Z7173,(R u1 Z41 1)⟩,⟨Z954,(R (R Z5136 u84 84) u100 100),Z954,Z954⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5797 u107 107) u112 112),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6572,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4464,Z7329,(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5272,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2284 76),Z5998,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3458,Z6760,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4720 u63 63) u127 127),(R Z7524 u28 28),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5413 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2560,Z6176,Z2560,Z2560⟩,⟨Z3668,Z6853,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u63 63) u127 127),(R Z7741 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6352,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨(R Z4052 u84 84),(R (R Z6972 u28 28) u85 85),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4275 u90 90),(R Z7205 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z986 52),(R (R Z5172 u84 84) u112 112),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u57 Z2089 57),Z5828,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6638,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),(R Z4564 u112 112),Z7398,(R u65 Z418 65)⟩,⟨(R u120 Z1223 120),Z5301,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2344,Z6032,Z2344,Z2344⟩,⟨Z3524,Z6782,Z3524,Z3524⟩⟩,⟨⟨Z620,(R Z4925 u100 100),Z7584,Z620⟩,⟨(R u126 Z1530 126),Z5438,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u52 Z2623 52),Z6210,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3737,Z6885,Z3737,Z3737⟩⟩,⟨⟨Z754,(R Z5063 u84 84),Z7786,Z754⟩,⟨Z1726,(R (R Z5665 u100 100) u112 112),Z1726,Z1726⟩,⟨(R u57 Z2948 57),Z6398,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4096 u112 112),Z7018,(R Z4096 u112 112),(R Z4096 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4136 u84 84),(R Z7085 u28 28),(R u1 Z13 1)⟩,⟨(R Z859 u85 85),(R Z5092 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1791,(R Z5698 u100 100),Z1791,Z1791⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6464 u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4343 u112 112),Z7261,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1092,(R Z5204 u90 90),Z1092,Z1092⟩,⟨Z2185,Z5890,Z2185,Z2185⟩,⟨Z3375,Z6724,Z3375,Z3375⟩⟩,⟨⟨(R Z491 u90 90),Z4632,(R Z7444 u28 28),(R Z491 u90 90)⟩,⟨Z1355,(R (R Z5358 u90 90) u100 100),Z1355,Z1355⟩,⟨Z2423,Z6086,Z2423,Z2423⟩,⟨Z3594,Z6812,Z3594,Z3594⟩⟩,⟨⟨Z663,Z4977,Z7620,Z663⟩,⟨Z1590,(R (R Z5505 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u52 Z2680 52),Z6262,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3821,Z6918,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),Z7138,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨Z3071,(R Z6534 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),(R Z4396 u112 112),Z7307,(R u7 Z304 7)⟩,⟨Z1129,(R Z5235 u100 100),Z1129,Z1129⟩,⟨Z2244,Z5972,Z2244,Z2244⟩,⟨Z3427,Z6747,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z577 76),Z4686,Z7495,(R u76 Z577 76)⟩,⟨Z1379,(R Z5395 u90 90),Z1379,Z1379⟩,⟨(R u57 Z2512 57),(R Z6130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z6835,Z3633,Z3633⟩⟩,⟨⟨Z696,Z5016,Z7701,Z696⟩,⟨Z1635,Z5562,Z1635,Z1635⟩,⟨Z2744,(R Z6312 u28 28),Z2744,Z2744⟩,⟨Z3868,Z6948,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4224,(R Z7178 u28 28),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R Z5150 u84 84) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5805 u107 107),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u62 Z3191 62),Z6588,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4486 u100 100) u112 112),(R Z7336 u85 85),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5277 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2299,Z6004,Z2299,Z2299⟩,⟨Z3472,Z6766,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4905 u84 84) u90 90),Z7536,(R u76 Z593 76)⟩,⟨Z1461,(R Z5419 u100 100),Z1461,Z1461⟩,⟨(R u52 Z2576 52),Z6184,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3710,Z6859,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5041 u63 63) u112 112) u127 127),(R Z7748 u28 28),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z6362 u28 28),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨(R Z4060 u90 90),(R Z6978 u85 85),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4288 u90 90) u112 112),Z7216,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),Z1034,Z1034⟩,⟨(R u121 Z2115 121),(R Z5839 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3325,Z6664,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4586 u63 63) u127 127),Z7402,(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5309 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2348,Z6044,Z2348,Z2348⟩,⟨Z3534,Z6787,Z3534,Z3534⟩⟩,⟨⟨Z629,Z4933,(R Z7590 u28 28),Z629⟩,⟨(R u126 Z1542 126),(R Z5449 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,Z6224,Z2656,Z2656⟩,⟨Z3754,(R Z6889 u85 85),Z3754,Z3754⟩⟩,⟨⟨(R Z780 u12 12),(R Z5071 u84 84),Z7800,(R Z780 u12 12)⟩,⟨(R u102 Z1743 102),(R Z5670 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2952 121),(R Z6410 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4102,Z7035,Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4152 u84 84),(R Z7097 u28 28),(R u1 Z17 1)⟩,⟨Z877,(R Z5097 u84 84),Z877,Z877⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5707 u63 63) u100 100) u127 127),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6478 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4352,Z7274,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5210 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2194,Z5930,Z2194,Z2194⟩,⟨Z3384,Z6730,Z3384,Z3384⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4647 u63 63) u127 127),Z7461,(R Z515 u12 12)⟩,⟨Z1361,(R (R Z5375 u90 90) u112 112),Z1361,Z1361⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6104,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3609,(R Z6818 u85 85),Z3609,Z3609⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4990 u63 63) u127 127),Z7631,(R Z676 u30 30)⟩,⟨(R Z1602 u127 127),Z5517,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2719,Z6278,Z2719,Z2719⟩,⟨Z3830,(R Z6922 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4191 u90 90),Z7148,(R u65 Z33 65)⟩,⟨Z926,(R Z5125 u84 84),Z926,Z926⟩,⟨(R Z1895 u38 38),Z5781,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6544 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4406,Z7311,(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z5978,Z2250,Z2250⟩,⟨Z3443,Z6751,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z581 76),Z4702,(R Z7503 u85 85),(R u76 Z581 76)⟩,⟨Z1389,(R (R Z5399 u90 90) u112 112),Z1389,Z1389⟩,⟨(R u121 Z2538 121),Z6148,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z6841 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z702,(R (R Z5022 u107 107) u112 112),Z7714,Z702⟩,⟨Z1643,Z5573,Z1643,Z1643⟩,⟨(R (R Z2770 u85 85) u118 118),Z6320,(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩,⟨Z3876,Z6955,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4234,Z7188,(R u65 Z66 65)⟩,⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),Z6604,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4508 u100 100),(R Z7359 u28 28),(R u7 Z342 7)⟩,⟨Z1193,(R Z5285 u112 112),Z1193,Z1193⟩,⟨Z2316,Z6016,Z2316,Z2316⟩,⟨Z3501,Z6771,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4912 u84 84) u107 107),(R (R Z7568 u28 28) u85 85),(R u76 Z597 76)⟩,⟨(R Z1472 u30 30),Z5426,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6194 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3718,Z6865,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5046 u63 63) u127 127),(R Z7755 u28 28),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5636 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2939 57),Z6370,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4068,Z6988,Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z141,(R Z4294 u90 90),Z7221,Z141⟩,⟨Z1046,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R u121 Z2128 121),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3331,Z6708,Z3331,Z3331⟩⟩,⟨⟨Z440,(R (R Z4594 u107 107) u112 112),(R Z7413 u28 28),Z440⟩,⟨(R u121 Z1276 121),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2360 62),(R Z6056 u85 85),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3548,(R Z6794 u85 85),Z3548,Z3548⟩⟩,⟨⟨Z638,(R (R Z4945 u90 90) u112 112),(R Z7596 u28 28),Z638⟩,⟨Z1554,(R (R Z5472 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2660 u116 116),Z6236,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3760,Z6893,Z3760,Z3760⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5075 u84 84) u90 90),Z7822,(R u76 Z790 76)⟩,⟨(R u102 Z1756 102),(R (R Z5678 u100 100) u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2956 121),Z6422,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4114,Z7046,Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R Z7058 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R (R Z5688 u100 100) u112 112),Z1767,Z1767⟩,⟨(R u121 Z2961 121),Z6446,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z164,(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7231 u85 85),Z164⟩,⟨Z1079,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨Z2159,(R (R Z5856 u63 63) u127 127),Z2159,Z2159⟩,⟨Z3352,Z6717,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z467 76),(R Z4614 u107 107),(R Z7425 u85 85),(R u76 Z467 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5347 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z6070,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,Z6803,Z3568,Z3568⟩⟩,⟨⟨Z649,Z4952,Z7604,Z649⟩,⟨Z1574,(R Z5488 u112 112),Z1574,Z1574⟩,⟨Z2665,(R Z6246 u85 85),Z2665,Z2665⟩,⟨Z3780,Z6900,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4164 u84 84) u112 112),(R Z7109 u85 85),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5106 u84 84) u107 107),Z897,Z897⟩,⟨Z1827,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1827,Z1827⟩,⟨(R u57 Z3032 57),Z6500,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4375 u100 100),Z7291,(R Z270 u38 38)⟩,⟨Z1116,Z5222,Z1116,Z1116⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z3412,Z6737,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z525 76),(R Z4660 u112 112),Z7483,(R u76 Z525 76)⟩,⟨Z1372,(R (R Z5382 u90 90) u107 107),Z1372,Z1372⟩,⟨Z2461,Z6114,Z2461,Z2461⟩,⟨Z3615,(R Z6825 u85 85),Z3615,Z3615⟩⟩,⟨⟨Z681,(R Z4998 u100 100),(R Z7653 u85 85),Z681⟩,⟨Z1614,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1614,Z1614⟩,⟨Z2729,Z6296,Z2729,Z2729⟩,⟨Z3854,(R Z6936 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4200,Z7160,(R u1 Z38 1)⟩,⟨Z941,(R (R Z5132 u84 84) u100 100),Z941,Z941⟩,⟨Z1914,(R Z5792 u107 107),Z1914,Z1914⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4420 u63 63) u127 127),Z7323,(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5269,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u12 12),(R Z5990 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3451,Z6756,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z586 76),Z4716,Z7515,(R u76 Z586 76)⟩,⟨Z1427,(R Z5406 u90 90),Z1427,Z1427⟩,⟨(R u121 Z2548 121),Z6170,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6849,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R Z5029 u112 112),(R Z7735 u28 28),(R u7 Z710 7)⟩,⟨(R Z1656 u128 128),(R (R Z5586 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2837,Z6340,Z2837,Z2837⟩,⟨Z3898,Z6964,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4256 u90 90),Z7202,(R u65 Z71 65)⟩,⟨(R u52 Z980 52),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1997 7),(R (R (R Z5822 u63 63) u112 112) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6626,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z402 1),(R Z4555 u107 107),Z7379,(R u1 Z402 1)⟩,⟨(R Z1207 u56 56),(R Z5296 u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2334,Z6029,Z2334,Z2334⟩,⟨Z3519,Z6779,Z3519,Z3519⟩⟩,⟨⟨Z609,(R Z4919 u84 84),(R Z7578 u28 28),Z609⟩,⟨(R Z1497 u85 85),Z5433,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u52 Z2619 52),Z6204,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3732,Z6878,Z3732,Z3732⟩⟩,⟨⟨(R u71 Z748 71),(R Z5059 u84 84),Z7779,(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5649 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4087 u107 107),Z7008,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4130 u84 84),(R Z7072 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z5693 u100 100),Z1788,Z1788⟩,⟨Z2965,(R (R Z6456 u28 28) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z194,Z4332,Z7245,Z194⟩,⟨Z1086,(R (R Z5201 u90 90) u112 112),Z1086,Z1086⟩,⟨Z2171,(R (R Z5868 u63 63) u127 127),Z2171,Z2171⟩,⟨Z3359,(R Z6721 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z479 76),(R Z4624 u112 112),(R Z7434 u28 28),(R u76 Z479 76)⟩,⟨Z1341,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1341,Z1341⟩,⟨Z2401,Z6075,Z2401,Z2401⟩,⟨Z3574,Z6809,Z3574,Z3574⟩⟩,⟨⟨Z653,(R Z4967 u100 100),Z7615,Z653⟩,⟨Z1580,Z5494,Z1580,Z1580⟩,⟨(R u52 Z2674 52),(R Z6256 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3809,Z6906,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4172 u84 84),(R Z7129 u28 28),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),(R Z5113 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1834 52),(R Z5770 u112 112),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z3048 121),Z6520,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4387 u107 107),(R Z7297 u28 28),(R u102 Z293 102)⟩,⟨(R (R Z1126 u85 85) u118 118),Z5231,(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨Z2210,Z5969,Z2210,Z2210⟩,⟨Z3422,Z6742,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4672 u63 63) u112 112) u127 127),(R Z7491 u28 28),(R u76 Z574 76)⟩,⟨Z1376,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1376,Z1376⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6122 u85 85),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3619,Z6831,Z3619,Z3619⟩⟩,⟨⟨Z689,Z5013,(R Z7682 u85 85),Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2738,(R Z6304 u85 85),Z2738,Z2738⟩,⟨Z3863,Z6942,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4219 u107 107),Z7174,(R u1 Z42 1)⟩,⟨Z958,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z958,Z958⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5798 u107 107) u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6576,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4467 u63 63) u127 127),(R Z7332 u85 85),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6000,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3469,Z6761,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4731 u63 63) u127 127),Z7531,(R u76 Z590 76)⟩,⟨Z1447,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1447,Z1447⟩,⟨(R u52 Z2564 52),Z6178,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3670,Z6855,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z719 7),(R Z5037 u112 112),(R Z7742 u28 28),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5612,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2852 120),(R Z6354 u85 85),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z4055,(R Z6973 u85 85),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4278 u90 90) u107 107),Z7206,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z989 52),(R (R Z5173 u84 84) u112 112),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u57 Z2095 57),(R (R Z5831 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,Z6644,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),Z4570,(R Z7399 u85 85),(R u65 Z421 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5302 u63 63) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2345,Z6036,Z2345,Z2345⟩,⟨Z3525,(R Z6783 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z621,Z4929,Z7585,Z621⟩,⟨(R u126 Z1535 126),(R (R Z5442 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,Z6212,Z2632,Z2632⟩,⟨Z3739,Z6886,Z3739,Z3739⟩⟩,⟨⟨Z758,(R Z5067 u84 84),Z7791,Z758⟩,⟨(R Z1734 u38 38),(R Z5666 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2949 121),Z6400,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4098,Z7019,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4142 u84 84) u100 100),Z7088,(R u1 Z14 1)⟩,⟨Z864,(R (R Z5093 u84 84) u107 107),Z864,Z864⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5700 u100 100),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6466 u85 85),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4344 u112 112),Z7262,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R Z5206 u90 90),Z1095,Z1095⟩,⟨Z2186,Z5902,Z2186,Z2186⟩,⟨Z3376,Z6725,Z3376,Z3376⟩⟩,⟨⟨Z493,Z4636,(R Z7446 u28 28),Z493⟩,⟨Z1358,(R (R Z5361 u90 90) u100 100),Z1358,Z1358⟩,⟨(R Z2425 u63 63),Z6092,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3595,Z6814,Z3595,Z3595⟩⟩,⟨⟨Z665,(R (R Z4978 u63 63) u127 127),Z7622,Z665⟩,⟨Z1591,(R (R Z5508 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u52 Z2681 52),Z6264,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3823,Z6919,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7139,(R u65 Z30 65)⟩,⟨Z917,(R Z5119 u84 84),Z917,Z917⟩,⟨Z1888,Z5775,Z1888,Z1888⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6536 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4400,(R Z7308 u85 85),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5241,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z5974,Z2245,Z2245⟩,⟨Z3428,Z6748,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4690 u63 63) u127 127),Z7498,(R u76 Z578 76)⟩,⟨Z1381,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1381,Z1381⟩,⟨(R u57 Z2518 57),(R Z6132 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,Z6836,Z3637,Z3637⟩⟩,⟨⟨Z699,Z5019,Z7705,Z699⟩,⟨Z1637,(R (R Z5565 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2766 u118 118),Z6314,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3873,(R Z6949 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4227 u112 112),Z7179,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R Z5151 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6592,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4490 u100 100),(R Z7353 u28 28),(R u7 Z337 7)⟩,⟨(R Z1177 u85 85),(R Z5279 u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2306,Z6006,Z2306,Z2306⟩,⟨Z3489,(R Z6767 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z594 76),(R Z4907 u84 84),Z7548,(R u76 Z594 76)⟩,⟨Z1464,(R Z5422 u107 107),Z1464,Z1464⟩,⟨Z2585,(R Z6186 u85 85),Z2585,Z2585⟩,⟨Z3713,Z6860,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),Z5042,(R Z7750 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5628,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6363 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4062,(R Z6979 u85 85),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4290 u90 90),(R Z7217 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R Z5178 u84 84),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z5841 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z6672,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4587 u63 63) u127 127),Z7404,(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z5312 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2351 62),Z6046,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3545,Z6790,Z3545,Z3545⟩⟩,⟨⟨Z631,(R (R Z4936 u63 63) u127 127),(R Z7591 u28 28),Z631⟩,⟨(R u126 Z1546 126),(R Z5450 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z6230,Z2657,Z2657⟩,⟨Z3756,Z6890,Z3756,Z3756⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5072 u63 63) u84 84) u127 127),Z7802,(R Z783 u12 12)⟩,⟨(R u102 Z1744 102),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2953 121),(R Z6412 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4104,Z7037,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4154 u84 84) u107 107),Z7098,(R u1 Z18 1)⟩,⟨Z879,(R (R (R Z5101 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1820,(R (R Z5754 u107 107) u112 112),Z1820,Z1820⟩,⟨Z3018,(R Z6480 u85 85),Z3018,Z3018⟩⟩,⟨⟨Z247,Z4356,Z7275,Z247⟩,⟨(R Z1101 u30 30),Z5212,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2196,Z5954,Z2196,Z2196⟩,⟨Z3385,Z6731,Z3385,Z3385⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4648 u63 63) u127 127),Z7470,(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5376 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6106,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3610,(R (R Z6819 u28 28) u85 85),Z3610,Z3610⟩⟩,⟨⟨(R Z677 u30 30),(R Z4992 u100 100),(R (R Z7633 u28 28) u85 85),(R Z677 u30 30)⟩,⟨(R Z1603 u127 127),(R (R Z5520 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2722,Z6280,Z2722,Z2722⟩,⟨Z3833,Z6923,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4192 u90 90),Z7152,(R u65 Z34 65)⟩,⟨Z928,(R (R (R Z5126 u63 63) u84 84) u127 127),Z928,Z928⟩,⟨Z1897,(R (R Z5782 u63 63) u127 127),Z1897,Z1897⟩,⟨(R Z3120 u128 128),(R Z6546 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4408,Z7313,(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5251 u100 100) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z5980,Z2253,Z2253⟩,⟨Z3445,(R Z6752 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z582 76),Z4704,(R Z7505 u85 85),(R u76 Z582 76)⟩,⟨Z1390,(R (R Z5401 u90 90) u112 112),Z1390,Z1390⟩,⟨(R u121 Z2541 121),Z6154,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z6842 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z703,(R Z5023 u107 107),Z7715,Z703⟩,⟨Z1644,(R (R Z5576 u63 63) u127 127),Z1644,Z1644⟩,⟨(R u62 Z2777 62),Z6322,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3877,Z6958,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4240,Z7191,(R u65 Z67 65)⟩,⟨Z973,(R (R (R Z5156 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨(R u7 Z1992 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3206 126),Z6606,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R (R (R Z4510 u63 63) u100 100) u127 127),Z7366,Z387⟩,⟨Z1199,Z5287,Z1199,Z1199⟩,⟨Z2318,Z6018,Z2318,Z2318⟩,⟨Z3503,Z6772,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4914 u84 84) u112 112),(R Z7569 u85 85),(R u76 Z598 76)⟩,⟨Z1476,Z5427,Z1476,Z1476⟩,⟨(R Z2611 u118 118),(R Z6196 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3719,Z6866,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z740 71),Z5047,(R Z7763 u28 28),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5637 u63 63) u112 112) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2940 57),Z6372,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4074 u100 100),(R Z6994 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨Z157,(R Z4300 u90 90),Z7224,Z157⟩,⟨Z1047,(R Z5183 u84 84),Z1047,Z1047⟩,⟨(R Z2131 u107 107),(R Z5848 u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3333,Z6713,Z3333,Z3333⟩⟩,⟨⟨Z450,(R (R Z4596 u107 107) u112 112),Z7416,Z450⟩,⟨(R u121 Z1277 121),(R (R Z5328 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2364 62),Z6060,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,Z6795,Z3550,Z3550⟩⟩,⟨⟨Z641,(R Z4946 u90 90),Z7598,Z641⟩,⟨Z1555,(R (R Z5474 u107 107) u112 112),Z1555,Z1555⟩,⟨(R Z2661 u116 116),Z6238,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3762,Z6894,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5076 u84 84) u90 90) u100 100),Z7827,(R u76 Z796 76)⟩,⟨(R u102 Z1757 102),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2957 121),Z6424,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4116,Z7050,Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u84 84),Z7059,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5083 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R (R Z5689 u100 100) u112 112),Z1770,Z1770⟩,⟨(R u121 Z2962 121),Z6448,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z165 u12 12),Z4316,(R Z7235 u85 85),(R Z165 u12 12)⟩,⟨Z1080,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1080,Z1080⟩,⟨Z2161,(R (R Z5859 u63 63) u127 127),Z2161,Z2161⟩,⟨Z3353,Z6718,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7427 u85 85),(R u76 Z470 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6072,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3569,(R Z6806 u85 85),Z3569,Z3569⟩⟩,⟨⟨Z650,(R Z4954 u100 100),Z7605,Z650⟩,⟨(R Z1577 u63 63),(R Z5489 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u52 Z2668 52),(R Z6248 u85 85),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3782,Z6901,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4166 u84 84),(R Z7114 u85 85),(R u65 Z23 65)⟩,⟨Z909,(R Z5107 u84 84),Z909,Z909⟩,⟨(R u52 Z1828 52),(R Z5761 u112 112),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3033 57),Z6504,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z271 u38 38),Z4383,Z7293,(R Z271 u38 38)⟩,⟨Z1119,(R Z5223 u100 100),Z1119,Z1119⟩,⟨Z2206,Z5964,Z2206,Z2206⟩,⟨Z3413,(R Z6738 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z531,(R Z4666 u112 112),Z7487,Z531⟩,⟨Z1373,(R (R Z5384 u90 90) u107 107),Z1373,Z1373⟩,⟨(R (R Z2475 u40 40) u64 64),Z6116,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3616,(R Z6826 u85 85),Z3616,Z3616⟩⟩,⟨⟨Z683,(R Z5000 u100 100),(R Z7654 u85 85),Z683⟩,⟨(R (R Z1627 u28 28) u30 30),Z5549,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2731,Z6298,Z2731,Z2731⟩,⟨Z3859,Z6937,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4214,Z7167,(R u1 Z39 1)⟩,⟨Z942,(R (R Z5133 u84 84) u100 100),Z942,Z942⟩,⟨(R Z1923 u103 103),(R (R (R Z5795 u63 63) u107 107) u127 127),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4434 u107 107),Z7325,(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5270 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2266 u12 12),(R Z5992 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3454,Z6757,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4718 u63 63) u127 127),(R Z7522 u28 28),(R u76 Z587 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2550 121),Z6172,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,Z6850,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z713 7),Z5032,(R Z7738 u28 28),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),(R Z5593 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2848 u56 56),Z6348,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z3903 u84 84),Z6968,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4266 u90 90) u100 100),(R Z7203 u85 85),Z87⟩,⟨Z982,(R Z5168 u84 84),Z982,Z982⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨Z3319,Z6628,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z405 1),(R Z4556 u107 107),Z7380,(R u1 Z405 1)⟩,⟨(R u120 Z1212 120),(R (R (R Z5297 u63 63) u112 112) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,Z6030,Z2336,Z2336⟩,⟨Z3521,Z6780,Z3521,Z3521⟩⟩,⟨⟨Z615,(R (R (R Z4920 u63 63) u84 84) u127 127),Z7579,Z615⟩,⟨(R Z1498 u85 85),(R Z5434 u107 107),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2620 52),Z6206,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3733,Z6880,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R Z5060 u84 84),Z7781,(R u71 Z749 71)⟩,⟨Z1712,(R (R Z5652 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2946 57),Z6386,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4090,Z7009,Z4090,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4132 u84 84),Z7073,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z5088 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5696 u100 100),Z1789,Z1789⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6460 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4336 u107 107),(R Z7250 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5202 u90 90),Z1088,Z1088⟩,⟨Z2177,(R (R Z5871 u63 63) u127 127),Z2177,Z2177⟩,⟨Z3372,Z6722,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z481 76),Z4626,Z7437,(R u76 Z481 76)⟩,⟨Z1352,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1352,Z1352⟩,⟨Z2402,Z6076,Z2402,Z2402⟩,⟨Z3589,Z6810,Z3589,Z3589⟩⟩,⟨⟨Z654,Z4971,Z7617,Z654⟩,⟨Z1581,(R (R Z5498 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u52 Z2675 52),Z6258,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3818,Z6910,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4176 u84 84),(R Z7130 u28 28),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1838 52),(R Z5772 u112 112),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z3059 121),Z6524,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4388 u107 107),Z7298,(R Z294 u72 72)⟩,⟨(R (R Z1127 u85 85) u118 118),Z5233,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨Z2242,Z5970,Z2242,Z2242⟩,⟨Z3424,Z6744,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z575 76),Z4674,Z7492,(R u76 Z575 76)⟩,⟨Z1377,(R (R Z5390 u90 90) u112 112),Z1377,Z1377⟩,⟨Z2507,(R Z6124 u85 85),Z2507,Z2507⟩,⟨Z3620,Z6832,Z3620,Z3620⟩⟩,⟨⟨Z692,(R Z5014 u112 112),(R Z7693 u28 28),Z692⟩,⟨Z1633,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1633,Z1633⟩,⟨Z2740,Z6308,Z2740,Z2740⟩,⟨Z3864,Z6946,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4220 u107 107),Z7175,(R u1 Z43 1)⟩,⟨Z961,(R (R Z5148 u84 84) u107 107),Z961,Z961⟩,⟨(R u102 Z1955 102),(R (R Z5800 u107 107) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6580,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R Z4474 u100 100),(R (R Z7333 u28 28) u85 85),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z6001,Z2295,Z2295⟩,⟨Z3470,Z6763,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4732 u63 63) u127 127),Z7532,(R u76 Z591 76)⟩,⟨Z1458,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1458,Z1458⟩,⟨(R u52 Z2572 52),Z6180,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3707,Z6856,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z720 7),(R Z5038 u112 112),(R Z7744 u28 28),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5616 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2855 120),(R Z6356 u85 85),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z4056,(R Z6975 u85 85),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4279 u90 90) u107 107),Z7208,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R (R Z5174 u84 84) u112 112),Z1027,Z1027⟩,⟨(R u57 Z2097 57),(R (R Z5834 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,Z6650,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),Z4576,Z7400,(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5306 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2346,Z6038,Z2346,Z2346⟩,⟨Z3531,Z6785,Z3531,Z3531⟩⟩,⟨⟨Z623,(R Z4930 u112 112),(R Z7588 u28 28),Z623⟩,⟨(R u126 Z1536 126),(R (R Z5445 u100 100) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2651,Z6218,Z2651,Z2651⟩,⟨Z3741,Z6887,Z3741,Z3741⟩⟩,⟨⟨Z774,(R Z5068 u84 84),Z7795,Z774⟩,⟨(R Z1735 u38 38),(R Z5667 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2950 121),(R Z6404 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4099,Z7021,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4144 u84 84) u100 100),Z7092,(R u1 Z15 1)⟩,⟨Z868,(R (R Z5095 u84 84) u112 112),Z868,Z868⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5701 u63 63) u100 100) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6468 u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4348,Z7265,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2187,(R Z5906 u85 85),Z2187,Z2187⟩,⟨Z3378,Z6727,Z3378,Z3378⟩⟩,⟨⟨Z509,Z4642,Z7454,Z509⟩,⟨Z1359,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z1359,Z1359⟩,⟨(R Z2427 u63 63),Z6100,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3596,Z6815,Z3596,Z3596⟩⟩,⟨⟨Z667,Z4983,Z7627,Z667⟩,⟨Z1600,(R Z5509 u100 100),Z1600,Z1600⟩,⟨(R u52 Z2682 52),Z6268,(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3824,(R Z6920 u85 85),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7144,(R u65 Z31 65)⟩,⟨Z919,(R Z5121 u84 84),Z919,Z919⟩,⟨(R Z1893 u38 38),Z5777,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3107,(R Z6538 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z306 7),Z4402,Z7309,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5242,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z5976,Z2247,Z2247⟩,⟨Z3430,Z6749,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4692 u63 63) u127 127),(R Z7501 u85 85),(R u76 Z579 76)⟩,⟨Z1384,(R (R Z5397 u90 90) u112 112),Z1384,Z1384⟩,⟨(R u57 Z2521 57),Z6134,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,(R Z6839 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z700,(R (R Z5020 u63 63) u127 127),Z7708,Z700⟩,⟨Z1638,(R Z5570 u112 112),Z1638,Z1638⟩,⟨(R (R Z2767 u85 85) u118 118),Z6316,(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩,⟨Z3874,Z6950,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4228 u112 112),Z7181,(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z5152 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5807 u107 107),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u126 Z3198 126),Z6600,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4494 u100 100),(R Z7354 u28 28),(R u7 Z339 7)⟩,⟨Z1182,(R Z5283 u107 107),Z1182,Z1182⟩,⟨Z2308,Z6008,Z2308,Z2308⟩,⟨Z3498,(R Z6769 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4909 u84 84) u100 100),Z7549,(R u76 Z595 76)⟩,⟨(R Z1469 u30 30),Z5423,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2596,(R Z6188 u85 85),Z2596,Z2596⟩,⟨Z3715,Z6862,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z733 71),Z5043,(R Z7751 u28 28),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6364 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨Z4064,(R Z6982 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4291 u90 90),Z7218,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R Z5179 u84 84),Z1041,Z1041⟩,⟨(R u121 Z2119 121),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3327,Z6692,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z431 65),(R Z4590 u107 107),Z7408,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5315 u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),Z6048,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3546,Z6792,Z3546,Z3546⟩⟩,⟨⟨Z632,(R (R Z4940 u90 90) u100 100),(R Z7593 u28 28),Z632⟩,⟨(R Z1547 u90 90),(R (R (R Z5453 u63 63) u100 100) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2658,Z6232,Z2658,Z2658⟩,⟨Z3758,(R Z6891 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5073 u84 84) u90 90),Z7812,(R u76 Z785 76)⟩,⟨Z1746,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1746,Z1746⟩,⟨(R u121 Z2954 121),Z6416,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4107,Z7040,Z4107,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4158 u84 84),Z7100,(R u65 Z19 65)⟩,⟨Z882,(R Z5102 u84 84),Z882,Z882⟩,⟨(R u52 Z1821 52),(R Z5755 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3020 57),(R Z6484 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z261,Z4364,Z7277,Z261⟩,⟨(R Z1102 u30 30),Z5216,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2198,Z5956,Z2198,Z2198⟩,⟨Z3386,Z6732,Z3386,Z3386⟩⟩,⟨⟨Z519,(R Z4650 u112 112),Z7471,Z519⟩,⟨(R Z1364 u28 28),(R Z5377 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6108,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3611,(R Z6820 u85 85),Z3611,Z3611⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4995 u100 100) u112 112),(R Z7634 u85 85),(R Z678 u30 30)⟩,⟨(R Z1604 u127 127),(R (R Z5525 u100 100) u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2723,Z6284,Z2723,Z2723⟩,⟨Z3835,Z6925,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,Z4195,Z7154,Z35⟩,⟨Z935,(R (R Z5128 u84 84) u100 100),Z935,Z935⟩,⟨(R u102 Z1902 102),Z5784,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z3121 u116 116),(R Z6548 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4416,(R Z7320 u85 85),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5253 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,(R Z5982 u85 85),Z2254,Z2254⟩,⟨Z3446,Z6753,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4706 u63 63) u127 127),(R Z7508 u85 85),(R u76 Z583 76)⟩,⟨Z1391,(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2542 121),Z6158,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z6844 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z704,(R Z5025 u107 107),Z7719,Z704⟩,⟨Z1649,Z5577,Z1649,Z1649⟩,⟨(R u62 Z2781 62),Z6324,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,Z6960,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R Z7192 u28 28),(R u65 Z68 65)⟩,⟨(R u52 Z974 52),(R (R Z5157 u84 84) u107 107),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1993 7),(R Z5817 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),Z6608,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4511 u63 63) u100 100) u127 127),Z7367,(R u1 Z389 1)⟩,⟨Z1203,Z5288,Z1203,Z1203⟩,⟨Z2320,Z6020,Z2320,Z2320⟩,⟨Z3505,Z6773,Z3505,Z3505⟩⟩,⟨⟨Z599,(R Z4915 u84 84),(R Z7571 u85 85),Z599⟩,⟨Z1479,Z5429,Z1479,Z1479⟩,⟨(R (R Z2612 u116 116) u118 118),Z6198,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3722,Z6868,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5050 u63 63) u127 127),Z7769,(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),Z5639,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2941 57),Z6374,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4076 u100 100),(R Z6997 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨Z160,(R Z4306 u90 90),Z7226,Z160⟩,⟨Z1049,(R Z5185 u84 84),Z1049,Z1049⟩,⟨Z2136,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2136,Z2136⟩,⟨Z3337,Z6714,Z3337,Z3337⟩⟩,⟨⟨Z459,(R Z4600 u107 107),Z7419,Z459⟩,⟨(R u121 Z1279 121),(R (R Z5340 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2367 62),(R Z6062 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3563,(R Z6796 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z644,(R Z4947 u90 90),Z7599,Z644⟩,⟨Z1558,(R Z5479 u107 107),Z1558,Z1558⟩,⟨(R Z2662 u116 116),Z6240,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3763,Z6895,Z3763,Z3763⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5078 u84 84) u90 90),Z7829,(R (R Z808 u72 72) u112 112)⟩,⟨Z1758,(R Z5683 u100 100),Z1758,Z1758⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7052,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4126 u84 84) u90 90),Z7061,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5084 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R (R Z5691 u100 100) u112 112),Z1773,Z1773⟩,⟨(R u121 Z2963 121),(R Z6452 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4322 u100 100),Z7239,(R Z166 u12 12)⟩,⟨Z1082,(R Z5194 u90 90),Z1082,Z1082⟩,⟨Z2162,(R (R Z5862 u63 63) u127 127),Z2162,Z2162⟩,⟨Z3355,(R Z6719 u85 85),Z3355,Z3355⟩⟩,⟨⟨Z473,(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7430 u85 85),Z473⟩,⟨(R Z1312 u28 28),(R (R (R Z5351 u63 63) u90 90) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2393 126),Z6073,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z6807,Z3570,Z3570⟩⟩,⟨⟨Z651,Z4956,Z7612,Z651⟩,⟨(R Z1578 u63 63),(R Z5492 u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u52 Z2669 52),Z6252,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3783,Z6902,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4168 u84 84),(R Z7115 u85 85),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5108 u84 84) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1832 52),(R (R Z5767 u63 63) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z3034 57),Z6508,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u102 Z291 102),Z4384,Z7294,(R u102 Z291 102)⟩,⟨(R (R Z1124 u85 85) u118 118),Z5227,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨Z2207,Z5966,Z2207,Z2207⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4670 u63 63) u112 112) u127 127),(R Z7489 u85 85),(R Z545 u107 107)⟩,⟨Z1374,(R (R Z5386 u90 90) u107 107),Z1374,Z1374⟩,⟨(R Z2477 u64 64),Z6118,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3617,(R Z6829 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z684,(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z7657 u85 85),Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5550 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2732,Z6300,Z2732,Z2732⟩,⟨Z3860,Z6939,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,Z7171,(R u1 Z40 1)⟩,⟨Z943,(R (R Z5134 u84 84) u100 100),Z943,Z943⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5796 u107 107) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6570,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4440,Z7326,(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),Z5271,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2267 u12 12),Z5996,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3456,Z6758,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4719 u63 63) u127 127),(R Z7523 u28 28),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2551 121),Z6174,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3666,Z6852,Z3666,Z3666⟩⟩,⟨⟨(R u7 Z714 7),Z5034,(R Z7740 u28 28),(R u7 Z714 7)⟩,⟨Z1659,(R Z5594 u100 100),Z1659,Z1659⟩,⟨(R (R Z2849 u56 56) u63 63),Z6350,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨(R Z4050 u84 84),Z6970,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4267 u90 90) u100 100),Z7204,Z88⟩,⟨(R u52 Z983 52),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u57 Z2086 57),(R (R Z5827 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,Z6632,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z415 65),(R Z4562 u112 112),Z7392,(R u65 Z415 65)⟩,⟨(R u120 Z1217 120),Z5299,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2342,Z6031,Z2342,Z2342⟩,⟨Z3522,(R Z6781 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z618,(R Z4921 u90 90),Z7581,Z618⟩,⟨(R Z1499 u85 85),(R Z5436 u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2622 52),Z6208,(R u52 Z2622 52),(R u52 Z2622 52)⟩,⟨Z3735,Z6884,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5061 u84 84) u100 100),Z7783,(R u71 Z751 71)⟩,⟨Z1714,(R (R Z5663 u100 100) u107 107),Z1714,Z1714⟩,⟨(R u57 Z2947 57),Z6392,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4092,Z7016,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4134 u84 84),Z7075,(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5089 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1790,Z1790⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6462 u85 85),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4340,Z7258,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1089,(R Z5203 u90 90),Z1089,Z1089⟩,⟨Z2183,Z5883,Z2183,Z2183⟩,⟨Z3373,Z6723,Z3373,Z3373⟩⟩,⟨⟨Z484,Z4630,Z7440,Z484⟩,⟨Z1353,(R (R Z5357 u90 90) u100 100),Z1353,Z1353⟩,⟨Z2406,Z6080,Z2406,Z2406⟩,⟨Z3591,Z6811,Z3591,Z3591⟩⟩,⟨⟨Z657,Z4975,Z7619,Z657⟩,⟨Z1582,(R (R Z5502 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u52 Z2676 52),Z6260,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3820,Z6916,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4182 u84 84),(R Z7134 u28 28),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R Z5117 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1871,Z1871⟩,⟨(R (R Z3069 u107 107) u127 127),Z6532,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4392,Z7300,(R u7 Z303 7)⟩,⟨(R Z1128 u118 118),(R (R Z5234 u63 63) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2243,Z5971,Z2243,Z2243⟩,⟨Z3425,Z6745,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z576 76),Z4676,Z7494,(R u76 Z576 76)⟩,⟨Z1378,(R Z5393 u90 90),Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z6128,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z6833,Z3632,Z3632⟩⟩,⟨⟨Z695,Z5015,Z7698,Z695⟩,⟨Z1634,Z5561,Z1634,Z1634⟩,⟨Z2741,(R Z6310 u28 28),Z2741,Z2741⟩,⟨Z3866,(R Z6947 u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4221,(R Z7176 u85 85),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R Z5149 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1957 102),(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z3181 62),Z6586,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4478 u100 100) u107 107),(R Z7334 u85 85),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5276 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2297,Z6002,Z2297,Z2297⟩,⟨Z3471,Z6764,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z592 76),(R Z4904 u84 84),Z7533,(R u76 Z592 76)⟩,⟨Z1459,Z5418,Z1459,Z1459⟩,⟨(R u52 Z2573 52),Z6182,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3708,Z6857,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),(R Z5040 u112 112),(R Z7745 u28 28),(R u7 Z722 7)⟩,⟨(R u1 Z1677 1),(R Z5620 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 Z2858 120),Z6360,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4059 u90 90),(R Z6976 u85 85),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4284 u90 90),(R Z7215 u85 85),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5176 u84 84) u112 112),Z1032,Z1032⟩,⟨(R u57 Z2100 57),(R (R Z5837 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,Z6652,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),Z4582,(R Z7401 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2347,Z6040,Z2347,Z2347⟩,⟨Z3533,Z6786,Z3533,Z3533⟩⟩,⟨⟨Z625,Z4931,(R Z7589 u28 28),Z625⟩,⟨(R u126 Z1541 126),(R (R Z5447 u100 100) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,Z6222,Z2655,Z2655⟩,⟨Z3752,Z6888,Z3752,Z3752⟩⟩,⟨⟨(R Z779 u12 12),(R Z5069 u84 84),Z7799,(R Z779 u12 12)⟩,⟨Z1736,(R Z5668 u100 100),Z1736,Z1736⟩,⟨(R u121 Z2951 121),Z6408,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4100,Z7031,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4150 u84 84),Z7096,(R u1 Z16 1)⟩,⟨Z875,(R Z5096 u84 84),Z875,Z875⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z5704 u63 63) u100 100) u127 127),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6472 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4350,Z7272,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),Z5209,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2188,Z5918,Z2188,Z2188⟩,⟨Z3382,Z6728,Z3382,Z3382⟩⟩,⟨⟨(R Z514 u12 12),Z4644,Z7457,(R Z514 u12 12)⟩,⟨Z1360,(R (R Z5373 u90 90) u107 107),Z1360,Z1360⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z6102,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3606,Z6817,Z3606,Z3606⟩⟩,⟨⟨(R Z675 u30 30),Z4986,Z7629,(R Z675 u30 30)⟩,⟨(R Z1601 u127 127),Z5513,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u52 Z2686 52),Z6272,(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3825,Z6921,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7145,(R u65 Z32 65)⟩,⟨Z922,(R Z5123 u84 84),Z922,Z922⟩,⟨(R Z1894 u38 38),(R (R Z5778 u63 63) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6542 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4405,(R Z7310 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z5243,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,Z5977,Z2248,Z2248⟩,⟨Z3441,Z6750,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z580 76),Z4696,(R (R Z7502 u28 28) u85 85),(R u76 Z580 76)⟩,⟨Z1386,(R (R Z5398 u90 90) u112 112),Z1386,Z1386⟩,⟨(R u121 Z2535 121),Z6136,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z6840 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z701,(R Z5021 u107 107),Z7712,Z701⟩,⟨Z1640,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1640,Z1640⟩,⟨(R (R Z2769 u85 85) u118 118),Z6318,(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩,⟨Z3875,Z6952,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4231,Z7185,(R u65 Z65 65)⟩,⟨Z969,(R Z5153 u84 84),Z969,Z969⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 Z3199 126),Z6602,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4506 u100 100),(R Z7355 u28 28),(R u7 Z340 7)⟩,⟨Z1187,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1187,Z1187⟩,⟨Z2310,Z6014,Z2310,Z2310⟩,⟨Z3500,Z6770,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z596 76),(R Z4911 u84 84),Z7561,(R u76 Z596 76)⟩,⟨(R Z1470 u30 30),(R Z5424 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6192,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3716,Z6863,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z736 71),Z5045,(R Z7753 u28 28),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5633 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2938 57),Z6368,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4067,Z6983,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4292 u90 90),Z7220,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R Z5181 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2126 121),(R Z5845 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z6700,Z3328,Z3328⟩⟩,⟨⟨Z436,(R Z4592 u107 107),Z7412,Z436⟩,⟨(R u121 Z1274 121),(R Z5321 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2358 62),Z6052,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3547,Z6793,Z3547,Z3547⟩⟩,⟨⟨Z635,(R Z4944 u90 90),(R Z7594 u28 28),Z635⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨Z2659,Z6234,Z2659,Z2659⟩,⟨Z3759,Z6892,Z3759,Z3759⟩⟩,⟨⟨Z787,(R (R Z5074 u84 84) u90 90),Z7819,Z787⟩,⟨(R u102 Z1755 102),(R (R Z5676 u100 100) u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2955 121),Z6420,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4108,Z7044,Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4160 u84 84),Z7104,(R u65 Z20 65)⟩,⟨Z885,(R (R Z5103 u84 84) u100 100),Z885,Z885⟩,⟨Z1822,(R Z5757 u107 107),Z1822,Z1822⟩,⟨(R u57 Z3021 57),(R Z6492 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z268,(R (R Z4366 u63 63) u127 127),Z7280,Z268⟩,⟨Z1113,Z5217,Z1113,Z1113⟩,⟨Z2200,Z5958,Z2200,Z2200⟩,⟨Z3388,Z6733,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z520 76),(R Z4652 u112 112),Z7473,(R u76 Z520 76)⟩,⟨Z1369,(R Z5380 u90 90),Z1369,Z1369⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6110,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3613,(R Z6822 u85 85),Z3613,Z3613⟩⟩,⟨⟨Z679,(R Z4996 u100 100),(R (R Z7643 u28 28) u85 85),Z679⟩,⟨(R Z1605 u127 127),(R Z5527 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2725,Z6292,Z2725,Z2725⟩,⟨Z3837,Z6932,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,Z7155,(R u1 Z36 1)⟩,⟨Z938,(R (R (R Z5129 u84 84) u100 100) u107 107),Z938,Z938⟩,⟨(R u102 Z1903 102),(R (R Z5785 u63 63) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6554 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4418 u63 63) u127 127),Z7321,(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5256 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2256,(R Z5984 u85 85),Z2256,Z2256⟩,⟨Z3447,(R Z6754 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4707 u63 63) u127 127),(R Z7512 u28 28),(R u76 Z584 76)⟩,⟨Z1393,(R Z5403 u90 90),Z1393,Z1393⟩,⟨(R u121 Z2544 121),Z6160,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,(R Z6845 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z5027 u107 107),(R Z7733 u28 28),Z705⟩,⟨(R Z1654 u128 128),(R (R Z5580 u63 63) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 Z2790 62),Z6328,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3879,(R Z6961 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4251 u63 63) u127 127),Z7195,(R u65 Z69 65)⟩,⟨Z976,(R (R (R Z5158 u84 84) u107 107) u112 112),Z976,Z976⟩,⟨(R u7 Z1995 7),(R Z5819 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6614,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4512 u63 63) u100 100) u127 127),Z7370,(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R (R Z5291 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2325,Z6026,Z2325,Z2325⟩,⟨Z3506,Z6775,Z3506,Z3506⟩⟩,⟨⟨Z605,(R Z4916 u84 84),(R Z7572 u85 85),Z605⟩,⟨(R Z1495 u85 85),(R (R Z5430 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2613,Z6200,Z2613,Z2613⟩,⟨Z3725,Z6870,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5053 u63 63) u127 127),Z7772,(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2943 57),Z6376,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4084,Z7002,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4308 u90 90),(R (R Z7228 u28 28) u85 85),(R Z162 u12 12)⟩,⟨Z1076,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2151,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2151,Z2151⟩,⟨Z3341,Z6715,Z3341,Z3341⟩⟩,⟨⟨(R Z461 u12 12),(R Z4602 u107 107),Z7420,(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5343 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2380 126),(R Z6064 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,Z6797,Z3564,Z3564⟩⟩,⟨⟨Z646,(R Z4950 u90 90),Z7601,Z646⟩,⟨Z1564,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1564,Z1564⟩,⟨(R Z2663 u116 116),Z6242,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3776,Z6897,Z3776,Z3776⟩⟩,⟨⟨Z811,(R (R (R Z5079 u84 84) u90 90) u107 107),Z7831,Z811⟩,⟨(R Z1762 u100 100),(R (R (R Z5686 u63 63) u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2959 121),Z6434,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4120 u63 63) u127 127),Z7055,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36746 ok36746)
