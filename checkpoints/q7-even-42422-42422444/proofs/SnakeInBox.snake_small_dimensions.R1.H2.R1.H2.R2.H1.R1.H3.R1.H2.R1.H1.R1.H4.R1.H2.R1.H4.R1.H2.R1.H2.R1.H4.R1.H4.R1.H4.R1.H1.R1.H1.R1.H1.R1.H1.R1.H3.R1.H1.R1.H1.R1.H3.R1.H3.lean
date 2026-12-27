import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s35192 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162439) (lf 7010510435711887654948) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1144030862041055243) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177416278150) (lf 126458467762266) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 125909316706469) (lf 936833394015862810) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3285391) (lf 7969849220534656024624) (lf 1155085)) (node (lf 12819243183) (lf 1008916274136809496) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 9150485882748046737466) (lf 14966989007) (lf 14966989007)) (node (lf 17114718439) (lf 972885280779075652) (lf 17114718439) (lf 17114718439))) (node (node (lf 1243006692703223812) (lf 105562444922920) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136352328261814) (lf 116553870311464) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385241) (lf 9150620998433449492552) (lf 5973385241) (lf 5973385241)) (node (lf 1693419988264583256) (lf 747674510937079820) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375596055) (lf 864791193073483830) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 8412670155297269645356) (lf 175926222913568) (lf 175926222913568)) (node (lf 8523620447) (lf 134700241584150) (lf 8523620447) (lf 8523620447)) (node (lf 3490073) (lf 828752501456273430) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3178833) (lf 7231979450987862016036) (lf 1597575)) (node (lf 1333122667527872550) (lf 1117018061242564708) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 114912455614661) (lf 7822257256844736544822) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143526567) (lf 855774098281185316) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3187075) (lf 972886383511928902) (lf 1302673)) (node (lf 11879702701) (lf 1144034160575987736) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 9371981919621785370682) (lf 15101206735) (lf 15101206735)) (node (lf 974947) (lf 118756383457368) (lf 974947) (lf 974947))) (node (node (lf 48929945346069) (lf 11543830572) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295844221082) (lf 1117019159478976552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622493385) (lf 8265123246295321624660) (lf 123709622493385) (lf 123709622493385)) (node (lf 2007229) (lf 891813890684928012) (lf 2007229) (lf 2007229))) (node (node (lf 53330676293657) (lf 954865381221548043) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 1144036915530023070) (lf 1103500669115629636) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227943) (lf 891813891356016662) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3539287) (lf 855785095410728998) (lf 10000343173)) (node (lf 24741897609229) (lf 864785690750451736) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 8412616117599299239990) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 1071947979906990118) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957261) (lf 1105931) (lf 7674728344649111994430) (lf 5435957261)) (node (lf 837769598262853778) (lf 13422362664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 8486484164185122619456) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 14698373275) (lf 12482723851) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 7379517379178834346028) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357895706) (lf 8486529214475047567450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243140798) (lf 7969903243938975268876) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2885984291) (lf 1026926277217255488) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 109964048269376) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025212113) (lf 720657313366802452) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 972859989864153110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3375461) (lf 891803992664358950) (lf 1630343)) (node (lf 846773498580123788) (lf 837769590141796376) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939109294114947084) (lf 9371972910223507357750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15973564586) (lf 107764488667204) (lf 15973564586) (lf 15973564586))) (node (node (lf 1543675923) (lf 125351036649483) (lf 8781650087062056714310) (lf 1543675923)) (node (lf 105015642841255) (lf 864793387331960872) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834291348) (lf 8412670170690432434248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 8191048000041778364428) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684796045) (lf 15033491552) (lf 12684796045) (lf 12684796045)) (node (lf 140200551866551) (lf 9371810775139363586092) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241869909) (lf 12349145211) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221))) (node (node (lf 55528357404707) (lf 1117002667811340360) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182341) (lf 139651399532616) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876195) (lf 765694409152217110) (lf 1876195) (lf 1876195)) (node (lf 3211583) (lf 8191093047033168429088) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 7010528450110397169700) (lf 286739)) (node (lf 127005875298467) (lf 1117012563415990362) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 126458870415456) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155788124324) (lf 747685508200841248) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 9887797121270329483274) (lf 3359091) (lf 972874283515314224) (lf 9887797121270329483274)) (node (lf 16040452267) (lf 1144024264971190296) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 1144016568389828666) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 936857583271673926) (lf 17114718383) (lf 17114718383))) (node (node (lf 116558232961156) (lf 123154362794024) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957909034) (lf 1008922871206674472) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120901705) (lf 1026937269984591948) (lf 8120901705) (lf 8120901705)) (node (lf 136905708437688) (lf 7305676342096147333132) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12819112095) (lf 954863185889493046) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 8486511174787770613804) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 1103500666968145956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 6494001593950499291158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3293521) (lf 8191210142822503530532) (lf 1335443)) (node (lf 10994466657705893576714) (lf 1117019160754192486) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 9150422830154240180278) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 972867688593031204) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 3416479) (lf 936859785516154954) (lf 1433739)) (node (lf 11879686289) (lf 1035953265466703896) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322158224) (lf 8043681241621995257920) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007699) (lf 5534689831825006821388) (lf 1007699) (lf 1007699))) (node (node (lf 1261056276323049494) (lf 837764098019508268) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12953559227) (lf 102266124582956) (lf 12953559227) (lf 12953559227)) (node (lf 1117015867454554312) (lf 8412724220483030745172) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 69826975096895) (lf 101164465848332) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10625756967207516225552) (lf 1008908580441292858) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 136351656640566) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 134704133898320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375401) (lf 101165136936982) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 936849888703545382) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 12214255640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198019) (lf 954863182198439990) (lf 13893198019) (lf 13893198019)) (node (lf 57731139051561) (lf 909820592344612906) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9731940489) (lf 94560952975371) (lf 7674737351848366751806) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 15033172008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974708232082422267924) (lf 9371972915721065496640) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1108019663920054450) (lf 8781316788803793485836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805797005) (lf 12886040640) (lf 10805797005) (lf 10805797005)) (node (lf 96114251522628260181950494) (lf 7379535393577343860780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 121510733373595) (lf 8486529217773582450784) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 972854492306014220) (lf 3195139) (lf 3195139))) (node (node (lf 3422904355) (lf 1035933476740448320) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 123158187999296) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961617) (lf 101165002981396) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326257) (lf 6272640667264605274138) (lf 3326257) (lf 3326257)))) (node (node (node (lf 109960357789828) (lf 3506533) (lf 8781650069469870669862) (lf 109960357789828)) (node (lf 3288719403) (lf 1144014369366392856) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 864793388137316410) (lf 5436465227) (lf 5436465227)) (node (lf 7315497005) (lf 122058139828318) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 139647037456408) (lf 1071978764487688286) (lf 10403094675)) (node (lf 135801968320663) (lf 1144016568389681192) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973270551) (lf 8265123239698251857992) (lf 5973270551) (lf 5973270551)) (node (lf 7986798647) (lf 7453205258689818394636) (lf 7986798647) (lf 7986798647))) (node (node (lf 990895282853200012) (lf 15301959780) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551833759) (lf 8265042159511796252716) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 16442785896) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 7674701299961603538964) (lf 3260687) (lf 3260687))) (node (node (lf 125905692565667) (lf 119852807847947) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 15301640268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 882787999464062998) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7969786161343779700768) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7305703376888051138596) (lf 1106053)) (node (lf 1035927981061849222) (lf 1026943869403299936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 136354743648356) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 891800696276959264) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 3252619) (lf 972881985465417790) (lf 385041)) (node (lf 1450033) (lf 126450682920984) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 9371900854828492554298) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 1071965572093034566) (lf 17114718383) (lf 17114718383))) (node (node (lf 84022336846697872777953286) (lf 125353654517800) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105016045559979) (lf 1026940568519524392) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769429) (lf 1026940568519524428) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 765688909446594572) (lf 1040507) (lf 1040507))) (node (node (lf 14966579355) (lf 1035927978913873974) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 9150620983040286703660) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202833862815) (lf 134703463465030) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178785) (lf 7969741119849947774998) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3424597) (lf 8781587017975575740452) (lf 1089541)) (node (lf 12550774955) (lf 1144050654123114616) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 8043645207327418089526) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071983720075411622) (lf 792724803009511462) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 3539325) (lf 999913478834339920) (lf 1695879)) (node (lf 3959873587) (lf 94563100622888) (lf 3959873587) (lf 3959873587)) (node (lf 745555) (lf 981890277923455040) (lf 745555) (lf 745555)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987))) (node (node (lf 10404368998033136959498) (lf 981879282806915079) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581245) (lf 116559775957036) (lf 1581245) (lf 1581245)) (node (lf 136354476007624) (lf 8486529211176512684116) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902398014) (lf 8191210129628363997196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 123708011454623) (lf 1144016568389681163) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 12482871354) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 693631317556019212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522857) (lf 7969849206241004863510) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 1071957877524906022) (lf 13221798021)) (node (lf 97318390292621) (lf 622616) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 8265096208204882935862) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751456828358694338600) (lf 101166882029616) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10805715081) (lf 1138712) (lf 972881980096708670) (lf 10805715081)) (node (lf 105015777091763) (lf 17046683688) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530389) (lf 981894675969966152) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 7969669056758351577100) (lf 2040053) (lf 2040053))) (node (node (lf 12684845205) (lf 622599) (lf 12684845205) (lf 12684845205)) (node (lf 140200686117051) (lf 8412553061706957799468) (lf 140200686117051) (lf 140200686117051)) (node (lf 120410684874907) (lf 9372063005305799114848) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 954873077803057159) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 139650862661696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764448) (lf 936830095480979476) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473719) (lf 8781415875692177211418) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106507) (lf 3457383) (lf 936849888971980842) (lf 106507)) (node (lf 3154468903) (lf 1144016568389681176) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 8412580091001303466042) (lf 5302214727) (lf 5302214727)) (node (lf 1648378493358686254) (lf 909831587460890686) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013723795) (lf 327691) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1035933474257109032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986733079) (lf 9371927884122838220872) (lf 7986733079) (lf 7986733079)) (node (lf 16712130743) (lf 7453223273088327909388) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214846491) (lf 16644104312) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751483038) (lf 9371846803936382615596) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1810651) (lf 666609718919331852) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 7674755343157132083220) (lf 3195157) (lf 3195157))) (node (node (lf 1026915284114751620) (lf 139646433067019) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302198343) (lf 119860995244116) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 972859992011636758) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 936849888300892192) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 891813892295540772) (lf 1597573)) (node (lf 57727112241189) (lf 1117015860944044043) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 139654620758136) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 87970057879584) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 3449251) (lf 936856486981271620) (lf 647215)) (node (lf 35737416572945) (lf 1035944469373550616) (lf 35737416572945) (lf 35737416572945)) (node (lf 12396644407632502292496) (lf 9150593969139103825978) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973613744) (lf 972891877848842320) (lf 15973613744) (lf 15973613744))) (node (node (lf 100065692762246) (lf 136348770959400) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276699) (lf 1035951066443415592) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 1035953265466703948) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007709) (lf 7453277316283856453644) (lf 1007709) (lf 1007709))) (node (node (lf 1318945) (lf 1144014369366392843) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 105565330604086) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1008928926708908190) (lf 134705074077790) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 7010555464011580047382) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 8781650068370359042084) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 125351036780568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936859236700815496) (lf 900819986133090358) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755045) (lf 936839991085629478) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574581133446) (lf 3441023) (lf 1071975470918910040) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1144008871808172072) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251))) (node (node (lf 12550660251) (lf 12214919222) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 126455380754476) (lf 69823350956091) (lf 69823350956091)) (node (lf 51133398278171) (lf 9372062998708729348180) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204310257855) (lf 7453376395475658784780) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 123708011454609) (lf 954868683179196480) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 125356808634426) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600452128) (lf 909804099670196236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309867) (lf 882787997316579350) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3490145) (lf 7969849215037097885734) (lf 581639)) (node (lf 97318390243469) (lf 15301640216) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 8412697182392592056374) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040681643) (lf 972874285662797872) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027071633) (lf 116557292929048) (lf 972885278631592004) (lf 14027071633)) (node (lf 135802505339063) (lf 1008906378532012072) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406084) (lf 1117002666804346952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 6272586616372495335436) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894357) (lf 14227767307) (lf 12684894357) (lf 12684894357)) (node (lf 140200686117039) (lf 864785691555921964) (lf 140200686117039) (lf 140200686117039)) (node (lf 990912328639266970) (lf 134700107628564) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 7010510426915794632724) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 1026930672914726919) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 123158724870216) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 693636815114158102) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 8191210137324945391642) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155211) (lf 3342697) (lf 101166881767472) (lf 1155211)) (node (lf 7449468967) (lf 1144019866924613656) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 7822320309438543102010) (lf 7449731143) (lf 7449731143)) (node (lf 1958119) (lf 104462732296254) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 100064886702120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 981894675969933352) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 9371954905720602493000) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723958) (lf 7010510422517748121612) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2080595991) (lf 17046683659) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1116987273641558060) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 134702523645972) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 828750302432985110) (lf 3162391) (lf 3162391))) (node (node (lf 30239321546787) (lf 1008922874092453972) (lf 30239321546787) (lf 30239321546787)) (node (lf 127007486189767) (lf 136353669906516) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 747682209665957914) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 882793494874718240) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 8191102056431446442020) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1008926169741606923) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 136354072559706) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 134155788370116) (lf 999883788799164442) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 855780693203468336) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 1026930672914726936) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 9371846811632964010042) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 999906878543347780) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981044251920580612) (lf 109960223064104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16644571321) (lf 123151745384488) (lf 16644571321) (lf 16644571321)) (node (lf 6510288969) (lf 9372062992111659581512) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988130267224) (lf 8781397853597086302220) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 6375858207) (lf 900819990092513334) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 9371900847131911159852) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338079) (lf 134702523744288) (lf 6510338079) (lf 6510338079)) (node (lf 3522841) (lf 7010501420816051503126) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204363) (lf 3211601) (lf 7305766427282834440228) (lf 1204363)) (node (lf 1333122667527872548) (lf 1144039658134208523) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 119310502125765) (lf 8043618185729653817398) (lf 119310502125765) (lf 119310502125765)) (node (lf 127008828350631) (lf 882795696045457444) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3219847) (lf 999907981276201030) (lf 1433745)) (node (lf 12953460911) (lf 1026943867054456856) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 9372062984415078187066) (lf 15101206729) (lf 15101206729)) (node (lf 974931) (lf 1071975467697684568) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 11543085067) (lf 48930482233367) (lf 48930482233367)) (node (lf 855787295844155546) (lf 1144040757645852712) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136904298930389) (lf 8412697198885266473044) (lf 136904298930389) (lf 136904298930389)) (node (lf 1810621) (lf 909828289194442764) (lf 1810621) (lf 1810621))) (node (node (lf 53330676293649) (lf 954865384912748602) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 123157516910646) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 972885279906660420) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 936849887629803542) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 882806693175001126) (lf 11074084997)) (node (lf 26941055082509) (lf 94563100622872) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 8486403093894271664182) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273269289) (lf 855777396816068650) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 3288604689) (lf 9060024344) (lf 7969876249829001691198) (lf 3288604689)) (node (lf 1499191) (lf 622632) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 8412724209487914467392) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 12483387450) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672799) (lf 819749695282135084) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584816600607743361050) (lf 9371972930014716657754) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203706269886) (lf 8191264172823892541452) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2886000675) (lf 1026926274868150283) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 12885524544) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179345) (lf 738671711876317204) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211569) (lf 999881587628425238) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79174032212100) (lf 3391845) (lf 8191327237512327004198) (lf 79174032212100)) (node (lf 846771849111306380) (lf 864791188308672536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 9371981917422762115126) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15168258218) (lf 108864000294982) (lf 15168258218) (lf 15168258218))) (node (node (lf 1812111379) (lf 126452897726488) (lf 972888577166475338) (lf 1812111379)) (node (lf 100617327796375) (lf 981886979388424232) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973368855) (lf 8486457146985404858440) (lf 5973368855) (lf 5973368855)) (node (lf 1040503) (lf 8781343810401557757964) (lf 1040503) (lf 1040503))) (node (node (lf 846764701211852940) (lf 15033171979) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866543) (lf 900814488574951468) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241869901) (lf 134703463071814) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 936849887495585812) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 1117002668079775816) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276696404162) (lf 14227767372) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15369789635) (lf 792716006916489238) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 8781388857392947822624) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548883) (lf 3375433) (lf 765702103586127908) (lf 548883)) (node (lf 127005875364007) (lf 1117012563684425818) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 136354475212896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 792721504474628128) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3391859) (lf 882809992917844030) (lf 11611021453)) (node (lf 12819226791) (lf 116553870311448) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8412670162993851039802) (lf 14966972615) (lf 14966972615)) (node (lf 17114718439) (lf 972886380290703430) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 123151745089547) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 1026937269984591912) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973286937) (lf 1035944469373550668) (lf 5973286937) (lf 5973286937)) (node (lf 1121531563521802424) (lf 7453250294686092181516) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966595743) (lf 1008906381149601846) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 9371954890327439704108) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202833862875) (lf 134702523793446) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 828753600967917590) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3342673) (lf 855774096133701668) (lf 1597587)) (node (lf 10994520702000933650442) (lf 1144040758250029158) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119310502125705) (lf 7379562420672666271798) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805189808295) (lf 999889286357303332) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 3441021) (lf 972888582535184458) (lf 1695883)) (node (lf 12953460881) (lf 1144040757645852696) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 8412616123096857378880) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 5682263784414951669772) (lf 1007667) (lf 1007667))) (node (node (lf 1269787) (lf 900814492534374444) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 105564659515436) (lf 12685107373) (lf 12685107373)) (node (lf 123159866671304) (lf 8486511196778003169364) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826438225983) (lf 7231979437793722482700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87046201075363972919787536) (lf 1026922978950807610) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 139650191573046) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 134704670769240) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408169) (lf 7231979443291280621590) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 972878685722574886) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 12482723864) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698537163) (lf 1026920777310109750) (lf 14698537163) (lf 14698537163)) (node (lf 66527500509225) (lf 936842190108885034) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10805715085) (lf 196615) (lf 891817186803892286) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 15301640232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 9371981922920320254016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 6272568601973985820684) (lf 991349) (lf 991349))) (node (node (lf 12684894363) (lf 13422878792) (lf 12684894363) (lf 12684894363)) (node (lf 106115691405495) (lf 837764093791649836) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 9150612004428334268512) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 8781650055176219508748) (lf 3219847) (lf 3219847))) (node (node (lf 6644129827) (lf 1116998269764829248) (lf 6644129827) (lf 6644129827)) (node (lf 46734412128261) (lf 125357211287616) (lf 46734412128261) (lf 46734412128261)) (node (lf 123709890961569) (lf 855765302188163092) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359031) (lf 828753601236353050) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109960827576454) (lf 3539301) (lf 828759099868315690) (lf 109960827576454)) (node (lf 3288719399) (lf 864793387331960856) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 7822284280641524072506) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 12349145192) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 139647305891864) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 900825483422728232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376022087) (lf 8412697192288196706376) (lf 6376022087) (lf 6376022087)) (node (lf 974903) (lf 6272631652368769122316) (lf 974903) (lf 974903))) (node (node (lf 990895282450497676) (lf 15436144742) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7084410014100092207262) (lf 8412616112101741101100) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12839366271999406669900) (lf 9127813224) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3293455) (lf 7969849205141493235732) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565637) (lf 123151745384459) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 15435874380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007331) (lf 891795198718820374) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 855785095008075808) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 792723701350400036) (lf 1138821)) (node (lf 1035927981531652230) (lf 1026943867054456843) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 139653278580836) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 936836692550746144) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3375481) (lf 999903583229689918) (lf 385035)) (node (lf 35737416622125) (lf 136347495530520) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 8412697184591615311930) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040730801) (lf 936859782294929482) (lf 16040730801) (lf 16040730801))) (node (node (lf 100615985488019) (lf 126452897726504) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559963) (lf 1035947767908483112) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332377) (lf 1026943867054456908) (lf 53332287332377) (lf 53332287332377)) (node (lf 1007707) (lf 8781415867995595816972) (lf 1007707) (lf 1007707))) (node (node (lf 12819095703) (lf 1035927979182309430) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 9371981911925203976236) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612367) (lf 108864000188486) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 8191102048734865047574) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 8191327236412815376420) (lf 1409392645)) (node (lf 11745452195) (lf 327704) (lf 11745452195) (lf 11745452195)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 1108012517094375590) (lf 101166210940966) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 3359103) (lf 114361558171728) (lf 1433759)) (node (lf 3959840803) (lf 1026915279751708712) (lf 3959840803) (lf 3959840803)) (node (lf 679955) (lf 1008911876090331200) (lf 679955) (lf 679955)) (node (lf 111830139851395718072385586) (lf 6272559594774731063308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426501148682) (lf 1008900880973791243) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548461) (lf 119858310889516) (lf 1548461) (lf 1548461)) (node (lf 1117015867454554312) (lf 9150611997831264501844) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544365527102) (lf 855760901994168332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12953329809) (lf 1144016569262653498) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 116560715481146) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 747674513084563468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 8191210135125922136086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7231979452087373643814) (lf 1105927)) (node (lf 103915460059301) (lf 14227767320) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 8412670160794827784246) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757367775272) (lf 855780695350951984) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11879456905) (lf 102258473893899) (lf 7969885260326791331908) (lf 11879456905)) (node (lf 101717107957927) (lf 837769590141796392) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237829) (lf 1008916274136842312) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007269) (lf 8191029985643268849676) (lf 2007269) (lf 2007269))) (node (node (lf 14832328853) (lf 622603) (lf 14832328853) (lf 14832328853)) (node (lf 106115691372719) (lf 8486340038001930223660) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867210) (lf 9150621013826612281444) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3449251) (lf 7010501419716539875348) (lf 3449251) (lf 3449251))) (node (node (lf 15235063971) (lf 954873081494143048) (lf 15235063971) (lf 15235063971)) (node (lf 97926681115943860034904068) (lf 13422395464) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1013431976714698912) (lf 972858892500008980) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522871) (lf 936849887898239002) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 3178857) (lf 999900283755282474) (lf 221195)) (node (lf 4228243499) (lf 900825483422728216) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8486367067296275890234) (lf 6375989323) (lf 6375989323)) (node (lf 1648386740299874350) (lf 936853185225162814) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14161207443) (lf 1138728) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1144019866924613672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7986536471) (lf 8412724213885960978504) (lf 7986536471) (lf 7986536471)) (node (lf 17114783975) (lf 738667311682322444) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846487) (lf 16643981323) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 954857684640301100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 134702523580428) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 8191327227616722354196) (lf 3227925) (lf 3227925))) (node (node (lf 125355399856260) (lf 981901273039798283) (lf 125355399856260) (lf 125355399856260)) (node (lf 6912811079) (lf 123159530176596) (lf 6912811079) (lf 6912811079)) (node (lf 57731139264581) (lf 999881589775908886) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522881) (lf 972878685319921696) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 936849888569327652) (lf 1138823)) (node (lf 57727649128487) (lf 1117015862219309152) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877828) (lf 7084387493895012302902) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108203214755541699262988326) (lf 747687707224096804) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 972885284000301124) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1117009263874179096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 9371954898024021098554) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15973613744) (lf 999913475613114448) (lf 15973613744) (lf 15973613744))) (node (node (lf 100066162565254) (lf 139647037456424) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911211163) (lf 1035953265466703912) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 1117018059967332428) (lf 66526963769417) (lf 66526963769417)) (node (lf 893021) (lf 792710507210866700) (lf 893021) (lf 893021))) (node (node (lf 35736342749209) (lf 864793392365174842) (lf 35736342749209) (lf 35736342749209)) (node (lf 869299194036617376) (lf 109963377180726) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144037465621479582) (lf 122058139721822) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227941) (lf 7969786155846221561878) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 828755801064947750) (lf 4630683653)) (node (lf 1417261) (lf 126450682626072) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 7822320307239519846454) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273498697) (lf 972868788104658982) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3506559) (lf 122058139566174) (lf 1187857)) (node (lf 12282388627) (lf 12214255656) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 9371900858127027437632) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219))) (node (node (lf 14698143899) (lf 12214255627) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 136350985551916) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 8412724223781565628506) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 8191246158425383026700) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1008911880453079184) (lf 954868679756480523) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 126456320278586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738332016672) (lf 972854494453497868) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326251) (lf 7969885235038023893014) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3514795) (lf 8191210143922015158310) (lf 1122439)) (node (lf 103915460010125) (lf 15435874328) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 8412724203990356328502) (lf 44535388872717) (lf 44535388872717)) (node (lf 15235375275) (lf 999895883427070000) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027202705) (lf 116557561364504) (lf 8191327255104513048646) (lf 14027202705)) (node (lf 101717107859607) (lf 1026920777309929512) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 1144024264971223112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 828747003226963980) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832378005) (lf 14630838362) (lf 14832378005) (lf 14832378005)) (node (lf 140200686117023) (lf 8043645201829859950636) (lf 140200686117023) (lf 140200686117023)) (node (lf 999919527894007962) (lf 134700241846294) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 7010555462912068419604) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 1026930672914726923) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 125357748158536) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040483) (lf 720658412878430230) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 855768598575562778) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1269899) (lf 3162479) (lf 7231979457584931782704) (lf 1269899)) (node (lf 7449600047) (lf 109956263641112) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 8043681238323460374586) (lf 7449862223) (lf 7449862223)) (node (lf 2089199) (lf 891820487486259268) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 102258474024971) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 1026930672914726952) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 8486529204579442917448) (lf 6510288981) (lf 6510288981)) (node (lf 2039929) (lf 7305658327697637818380) (lf 2039929) (lf 2039929))) (node (node (lf 4228112411) (lf 17046790270) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1144008871808434220) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338139) (lf 134700107366420) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 7969714098252183502870) (lf 3227927) (lf 3227927))) (node (node (lf 56628540153895) (lf 1026937269984591883) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 139652204838996) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 107598678076773038304280612) (lf 882790198487318554) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 8191327234213792120864) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286731) (lf 3227975) (lf 747687705076613156) (lf 286731)) (node (lf 88859811120685952419553286) (lf 1008926172627337306) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 139652607492186) (lf 1646665) (lf 1646665)) (node (lf 134155788370084) (lf 84671522996250) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 9887797105876965343236) (lf 3342703) (lf 891809490222497840) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 1035937872303685656) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1026922976333365306) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 107761267179588) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 109960491499560) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 125351037075496) (lf 1531963) (lf 1531963)) (node (lf 8120967257) (lf 981901273039798348) (lf 8120967257) (lf 8120967257)) (node (lf 136905775325369) (lf 828755799320117260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805829787) (lf 100060658843659) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 8412697176895033917484) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701903) (lf 134700912672800) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 7969732112650693017622) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335435) (lf 3244369) (lf 7674701308757696561188) (lf 1335435)) (node (lf 1400875) (lf 1144039659006836836) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 8264979114614571089974) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 891802895300214820) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3375485) (lf 108864000032838) (lf 1695889)) (node (lf 106114751766673) (lf 1117015860944044056) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 900825483691229248) (lf 14027399313) (lf 14027399313)) (node (lf 974899) (lf 122054918340702) (lf 974899) (lf 974899))) (node (node (lf 48930482233365) (lf 11543863340) (lf 48930482233365) (lf 48930482233365)) (node (lf 846779546229620890) (lf 1144050653250650152) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762026697) (lf 8486484175180238897236) (lf 136903762026697) (lf 136903762026697)) (node (lf 16376365244) (lf 936849886958714892) (lf 16376365244) (lf 16376365244))) (node (node (lf 10625612834976808763408) (lf 981886979388424203) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6644342851) (lf 125356540198966) (lf 6644342851) (lf 6644342851)) (node (lf 53332690051161) (lf 134703328591940) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309863) (lf 972878684648833046) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 891813892429758502) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 1026915279751708696) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175202411205714526218) (lf 9150485880549023481910) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 882798994580340778) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 2684551179) (lf 8191237178713918963774) (lf 5436088337)) (node (lf 34638307581975) (lf 14227767336) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632900) (lf 9371954901322555981888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 8191020978444014092300) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 12886007872) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 8412535047308448284716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350219) (lf 9371981937213971415130) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 909804097522712588) (lf 3162371) (lf 3162371))) (node (node (lf 3422871587) (lf 1026926277485690944) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 116561118134336) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025179297) (lf 747678911131074580) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 6272631660065350516762) (lf 3244337) (lf 3244337)))) (node (node (node (lf 900799099506311300) (lf 3424613) (lf 972868785957175334) (lf 900799099506311300)) (node (lf 846773498580074636) (lf 100060658843672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 9372062982216054931510) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 114361558433872) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 126453166161944) (lf 972891875701358672) (lf 1812127763)) (node (lf 105015642742935) (lf 1026922976333217832) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376071239) (lf 9150539933640156676168) (lf 6376071239) (lf 6376071239)) (node (lf 8523800631) (lf 6272613637970259607564) (lf 8523800631) (lf 8523800631))) (node (node (lf 990879889287708812) (lf 15033524320) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551866527) (lf 7822320301741961707564) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 134704671031384) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 972878684514615316) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404677) (lf 1144024265575612488) (lf 55528357404677) (lf 55528357404677)) (node (lf 954873085387358340) (lf 14630469708) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369789603) (lf 101165137199126) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 828753601639006240) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 828759099465662500) (lf 548899)) (node (lf 819750800901554310) (lf 1144034160575987723) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 139653010145376) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273482279) (lf 101165808287776) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 11610988677) (lf 3424627) (lf 891817192172601406) (lf 11610988677)) (node (lf 16040452263) (lf 123151745384472) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 8486457139288823463994) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 999907978054975558) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691192343) (lf 123154631229480) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957843482) (lf 1035944469373550632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120901657) (lf 1117009263874179148) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521802424) (lf 7674611223571009454092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671579287) (lf 1008906378532012043) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 9150611975841031946284) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 134701315325990) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 7010510428015306260502) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3375445) (lf 882795693897973796) (lf 1597603)) (node (lf 11745468587) (lf 1144040758518464614) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013061) (lf 864791189114060854) (lf 119311039013061) (lf 119311039013061)) (node (lf 1108016365720846534) (lf 90169081135140) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 3473789) (lf 111063023288394) (lf 1302663)) (node (lf 864788446912544912) (lf 11543085096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 696403) (lf 8486403099391829803072) (lf 696403) (lf 696403)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 900814488306286603) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548475) (lf 109962706092076) (lf 1548475) (lf 1548475)) (node (lf 136354476007636) (lf 9150593983432754987092) (lf 136354476007636) (lf 136354476007636)) (node (lf 14093884496544902529118) (lf 7305766414088694906892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12953329823) (lf 1035930178205564986) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 105565599039546) (lf 14161584323) (lf 14161584323)) (node (lf 53332689952801) (lf 666609719791747084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424553) (lf 7305766419586253045782) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 999900283486847014) (lf 11074183301)) (node (lf 97318390292645) (lf 12885426200) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 1035927976699068470) (lf 14698504387) (lf 14698504387)) (node (lf 13282196222757368004680) (lf 972870987127914538) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11879456909) (lf 1105944) (lf 7969930293024530235454) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 15435874344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400518164) (lf 9372062987713613070400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958565) (lf 7010438364923710062604) (lf 958565) (lf 958565))) (node (node (lf 14832378011) (lf 13422362635) (lf 14832378011) (lf 14832378011)) (node (lf 106115691405487) (lf 8043618180232095678508) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 9371972933313251541088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 1071933684510949388) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 1144019867529101376) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 126456722931776) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 882786899952435220) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 7305676349792728727578) (lf 3408183) (lf 3408183)))) (node (node (node (lf 109960827576452) (lf 3359079) (lf 792726999885283370) (lf 109960827576452)) (node (lf 4228259887) (lf 1026922976333217816) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 8043645209526441345082) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 882809989696618558) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 94567328481320) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 981890277923356712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5570617367) (lf 8486484168583169130568) (lf 5570617367) (lf 5570617367)) (node (lf 17114800375) (lf 828752500785184780) (lf 17114800375) (lf 17114800375))) (node (node (lf 990895282853150860) (lf 15435874315) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9371810785588751548590) (lf 8486403088396713525292) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15101305051) (lf 666609718516678668) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 855765300040679444) (lf 3326223) (lf 3326223))) (node (node (lf 94569074278532) (lf 125353654517836) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026937276696404100) (lf 16643981388) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859779) (lf 909809597228335126) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 882806692772347936) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 855785095276511268) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1035951068658057312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 136354877866086) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 972865489569775648) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3408249) (lf 104465953521726) (lf 647179)) (node (lf 35737416605737) (lf 1008922871206674456) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553310987325458780586000) (lf 8486484160886587736122) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1949904) (lf 999910177078231114) (lf 1949904) (lf 1949904))) (node (node (lf 819742003734659206) (lf 126453166161960) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399583387) (lf 1144034160575987752) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 1035951066443415628) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 828759097855049740) (lf 1007675) (lf 1007675))) (node (node (lf 14966579351) (lf 1116992772206690358) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 9372062976718496792620) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202699612319) (lf 134704134553680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 747680008495218710) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 972867686445547556) (lf 2483134469)) (node (lf 12550791339) (lf 100059182333976) (lf 12550791339) (lf 12550791339)) (node (lf 972891882211819716) (lf 8486367065097252634678) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1108016365720617126) (lf 855775197792813094) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 3383707) (lf 999917876880851032) (lf 1695903)) (node (lf 3959840787) (lf 1035922479140667432) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 1026926274868248640) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 6493920523659648335884) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 123156845821996) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 9371972926716181774420) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 7453367388276404027404) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15100813457) (lf 900825487650652224) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 119859250413626) (lf 15235342531) (lf 15235342531)) (node (lf 106389051217826615441096736) (lf 765688911594078220) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3195179) (lf 855766399552307222) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3408225) (lf 7305766428382346068006) (lf 188423)) (node (lf 95119232770189) (lf 14630469656) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 8486457137089800208438) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040878283) (lf 891809492369981488) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940553) (lf 109960223064088) (lf 7969930296323065118788) (lf 14026940553)) (node (lf 105015777091751) (lf 864791188308672552) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 1026930672914759752) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 8781325796003048243212) (lf 2007253) (lf 2007253))) (node (node (lf 12684845197) (lf 14227767303) (lf 12684845197) (lf 12684845197)) (node (lf 106115691372703) (lf 9371783753541599313964) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867162) (lf 9371981942711529554020) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3514795) (lf 7969732111551181389844) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 981894679258415176) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 116561655005256) (lf 117111478853827) (lf 117111478853827)) (node (lf 1013431976446263456) (lf 999880490264281108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359035) (lf 972878684917268506) (lf 3359035) (lf 3359035)))) (node (node (node (lf 352267) (lf 3228009) (lf 855785096081817648) (lf 352267)) (node (lf 7449468971) (lf 981890277923356696) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 9150449853951027707962) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538181550126) (lf 972881982244192318) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 100064618266664) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 109956263641128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856315781142) (lf 8486511190180933402696) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 17114783927) (lf 6272640659568023879692) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228128799) (lf 16644137080) (lf 4228128799) (lf 4228128799)) (node (lf 9371806279240076607646) (lf 981879282807177260) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843421) (lf 1103486371706159116) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 7010456384819777716246) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284114751620) (lf 981901276328181844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971973) (lf 82472499740694) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 999900283084193824) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 101166076461092) (lf 1204359)) (node (lf 57727649128485) (lf 1144037459110920203) (lf 57727649128485) (lf 57727649128485)) (node (lf 12101460473106039095364) (lf 7379535399074901999670) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 108203214782563847118569510) (lf 792723703497883684) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187979) (lf 3506553) (lf 107764488405060) (lf 1187979)) (node (lf 11215841098488869093392) (lf 1144030862041055256) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 8486529196882861523002) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1704112) (lf 114358336946256) (lf 1704112) (lf 1704112))) (node (node (lf 819742003734659206) (lf 139646432772107) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816351084699) (lf 1117018059967332392) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 1144039658134208588) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711434936395595868) (lf 855785093665898508) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 53330676293663) (lf 900822189115768890) (lf 53330676293663) (lf 53330676293663)) (node (lf 869298094524989600) (lf 12214435894) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9371954918371161129118) (lf 16443179112) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 828759099599880230) (lf 4630814725)) (node (lf 26941055131685) (lf 139646432772120) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819656) (lf 8043681236124437119030) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 57731273498665) (lf 999890385868931110) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731789) (lf 3539327) (lf 130854232637544) (lf 2214731789)) (node (lf 12550824099) (lf 12482723880) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 12214951990) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 139649520484396) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608357357961290) (lf 8486511200076538052698) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204243271902) (lf 891789699013197836) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1335331) (lf 981890277923356683) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 76974941601804) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391789) (lf 7969903249436533407766) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3539297) (lf 855775195645329446) (lf 1237127)) (node (lf 846773498580123812) (lf 16643981336) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132727140365) (lf 9371954895824997842998) (lf 51132727140365) (lf 51132727140365)) (node (lf 15973761226) (lf 96766150901808) (lf 15973761226) (lf 15973761226))) (node (node (lf 7674638256168252833928) (lf 123154362794008) (lf 972886378143219782) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 1035927976698888232) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 8043735289215570313288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991351) (lf 7010456379322219577356) (lf 991351) (lf 991351))) (node (node (lf 12684894349) (lf 14630469643) (lf 12684894349) (lf 12684894349)) (node (lf 105015911309487) (lf 8265006130714777223212) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810525) (lf 134701181370404) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 855785094202769428) (lf 3195149) (lf 3195149))) (node (node (lf 15235113123) (lf 1026930675532202056) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 126457259802696) (lf 117111478853765) (lf 117111478853765)) (node (lf 13060754226330580041762) (lf 738672811387944982) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3522875) (lf 7010501426313609642016) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1400971) (lf 3244399) (lf 7305766433879904206896) (lf 1400971)) (node (lf 11879702699) (lf 954873077803057176) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 8412616119798322495546) (lf 14027448523) (lf 14027448523)) (node (lf 1958095) (lf 909834885995774020) (lf 1958095) (lf 1958095))) (node (node (lf 46730922074131) (lf 102263909990440) (lf 46730922074131) (lf 46730922074131)) (node (lf 136352328261814) (lf 1035937872303685672) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973385289) (lf 9150611991234194735176) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 7453232280287582666764) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375596059) (lf 837769590141796363) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 8043735273822407524396) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 134702523662358) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 6125057705276382412822) (lf 3277079) (lf 3277079))) (node (node (lf 56628540137507) (lf 1026937272601968724) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 123159932829786) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 891797397742075930) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3260741) (lf 6272640672762163413028) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548875) (lf 3293511) (lf 828755800930730020) (lf 548875)) (node (lf 88859811120685952352403462) (lf 1026940568519524363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 125359358771296) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099004218327990436) (lf 738678308946083872) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 8191327243009885143088) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1117002666804314136) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1035930175722324026) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 909835985507401798) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408773) (lf 116557292929064) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 126450682921000) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288921) (lf 1008922871206674508) (lf 6510288921) (lf 6510288921)) (node (lf 136905708437720) (lf 7010528436916257636364) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829783) (lf 954863182198259723) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 8412724198492798189612) (lf 106115691389105) (lf 106115691389105)) (node (lf 8523604059) (lf 134702523777060) (lf 8523604059) (lf 8523604059)) (node (lf 3195163) (lf 8191093041535610290198) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3260753) (lf 7969849213937586257956) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1117019160485757030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013063) (lf 8486340043499488362550) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726941351) (lf 936838891574001700) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 3391869) (lf 1071965575314260038) (lf 1302667)) (node (lf 12953460909) (lf 1144037459110920216) (lf 12953460909) (lf 12953460909)) (node (lf 15101206673) (lf 7822320312737077985344) (lf 15101206673) (lf 15101206673)) (node (lf 1007715) (lf 130851011412072) (lf 1007715) (lf 1007715))) (node (node (lf 10330573015638421454868) (lf 819749693805658123) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855786745484361882) (lf 100067101294636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930377) (lf 9371927890719907987540) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089087) (lf 972878683977744396) (lf 2089087) (lf 2089087))) (node (node (lf 10625756950164884619280) (lf 981886982677020730) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 126456051843126) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 134703462809670) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326247) (lf 999900282413105174) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 909828290939273254) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 1144008871808172056) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12175256455500754599946) (lf 9371846809433940754486) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738601) (lf 891806193835098154) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 9328459800) (lf 882809987549134910) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 14630469672) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632852) (lf 8486529200181396406336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1728691) (lf 666609717644263436) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 12885426187) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608588390430) (lf 7084387488397454164012) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610379350171) (lf 9372063002007264231514) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 8781559983183671934988) (lf 3187075) (lf 3187075))) (node (node (lf 6644097059) (lf 1035933476472012864) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 119859653066816) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 792714907404861460) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 6493992588950267789338) (lf 3309873) (lf 3309873)))) (node (node (node (lf 900799099506311300) (lf 3457381) (lf 999890383721447462) (lf 900799099506311300)) (node (lf 1433647) (lf 954863182198259736) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 7379562422871689527354) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 118759604944984) (lf 7315693613) (lf 7315693613))) (node (node (lf 10134659219) (lf 136348502523928) (lf 999917871512141912) (lf 10134659219)) (node (lf 135802505322647) (lf 1035930175722176552) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376071191) (lf 9371900862525073948744) (lf 6376071191) (lf 6376071191)) (node (lf 974951) (lf 828750301761896460) (lf 974951) (lf 974951))) (node (node (lf 990895282853200020) (lf 15301640203) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551833775) (lf 8043681230626878980140) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321741) (lf 9127764072) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 7231979442191768993812) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1144024264971190283) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 15033172044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 855766401699790870) (lf 1892579) (lf 1892579)) (node (lf 3309887) (lf 828755800662294560) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 7010555471708161441828) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1144034161448697946) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 126459138850916) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616135) (lf 882793497022201888) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774698310208405636) (lf 3473779) (lf 936853188446388286) (lf 774698310208405636)) (node (lf 16040583343) (lf 125351037075480) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 9150539925943575281722) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 108860778807366) (lf 17114718415) (lf 17114718415))) (node (node (lf 3691175955) (lf 125351036780555) (lf 3691175955) (lf 3691175955)) (node (lf 11585104749883086422042) (lf 1144030862041055272) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287332425) (lf 1008926169741606988) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905573990584) (lf 8191120057635816423436) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12819095707) (lf 1026920777309929483) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 9371972904725949218860) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862863) (lf 134703329247300) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326235) (lf 7305658333195195957270) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 8191246171619522560036) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 114912455598217) (lf 7822284278442500816950) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108016365720846502) (lf 765703205245239334) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 3506557) (lf 972891881070067792) (lf 1433735)) (node (lf 1466419) (lf 900814488306286632) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 9371846814931498893376) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 10404224882845061103626) (lf 94567328743468) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953559213) (lf 11543347244) (lf 12953559213) (lf 12953559213)) (node (lf 136354006204616) (lf 9371954912317672259668) (lf 136354006204616) (lf 136354006204616)) (node (lf 14093884496544902529086) (lf 7453340366678639755276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813471) (lf 1116994971498381370) (lf 15100813471) (lf 15100813471)) (node (lf 15235326147) (lf 109963645616186) (lf 15235326147) (lf 15235326147)) (node (lf 53332555800609) (lf 675616919046504460) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457321) (lf 7674701301061115166742) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3277149) (lf 101166210678822) (lf 13221666949)) (node (lf 103915728511147) (lf 13422362648) (lf 103915728511147) (lf 103915728511147)) (node (lf 981897982089117834) (lf 1144014369366573110) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282128667113555558440) (lf 999892584892186666) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14026940557) (lf 196619) (lf 936853183077679166) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 16643981352) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311307530437) (lf 954873077803089992) (lf 119311307530437) (lf 119311307530437)) (node (lf 958549) (lf 7453160222693544607756) (lf 958549) (lf 958549))) (node (node (lf 10403094669) (lf 13422911560) (lf 10403094669) (lf 10403094669)) (node (lf 106115691405471) (lf 8264979109117012951084) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245001371) (lf 9371981940512506298464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 7010438369321756573716) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 109960491532360) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 136352327729216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 891794099207192596) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424567) (lf 7453250302382673575962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3424615) (lf 909828291207708714) (lf 1138699)) (node (lf 7449485359) (lf 1035930175722176536) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 8265006138411358617658) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 891817188951375934) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 1105960) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1026926274868150312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6375923735) (lf 9150566955237920948296) (lf 6375923735) (lf 6375923735)) (node (lf 16712130791) (lf 7010501415318493364236) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302559) (lf 15436177510) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 9150485875051465343020) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832853205) (lf 1103463281961631756) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 882786897804951572) (lf 3178773) (lf 3178773))) (node (node (lf 125355869642914) (lf 126452897726540) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 17046683724) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 936831194992607254) (lf 1859747) (lf 1859747)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 882806693040783396) (lf 1335429)) (node (lf 26940786663461) (lf 1117015861950873696) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 139653412798566) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798918) (lf 999887087334047776) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647199) (lf 3424633) (lf 909834889216999492) (lf 647199)) (node (lf 35737416605713) (lf 1026937269984591896) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396576851988690042896) (lf 8412724206189379584058) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1949872) (lf 111059802062922) (lf 1949872) (lf 1949872))) (node (node (lf 86871553228934) (lf 136348502523944) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911276715) (lf 1026943867054456872) (lf 105015911276715) (lf 105015911276715)) (node (lf 48933972287513) (lf 1117015860944044108) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007725) (lf 7010555458514021908492) (lf 1007725) (lf 1007725))) (node (node (lf 14966841503) (lf 1144014369970962486) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118368) (lf 102266795671606) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1144037465621479630) (lf 134704671424600) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277089) (lf 8191120063133374562326) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 999889284209819684) (lf 4630618117)) (node (lf 12550758563) (lf 123151745089560) (lf 12550758563) (lf 12550758563)) (node (lf 7969930299079227113608) (lf 9150449851752004452406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870067985174806694) (lf 891803994811842598) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 3408255) (lf 118759604682840) (lf 1695919)) (node (lf 12550856883) (lf 1116987273641295912) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 1144019866924712000) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267))) (node (node (lf 10671579283) (lf 1026915282369413164) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 125355869110316) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 9371981933915436531796) (lf 52233044189211) (lf 52233044189211)) (node (lf 140204310388927) (lf 882782499758440460) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15101075617) (lf 105558217064459) (lf 15101075617) (lf 15101075617)) (node (lf 14161633475) (lf 123157785346106) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517664) (lf 855760904141651980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260715) (lf 7969876227838769135638) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3440993) (lf 7674701309857208188966) (lf 319495)) (node (lf 103915728511141) (lf 15033171992) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878251) (lf 936845488643768368) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879587985) (lf 9060319256) (lf 936856481612562500) (lf 11879587985)) (node (lf 105015777091735) (lf 100060658843688) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 1035937872303718472) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 14832328845) (lf 14228185172) (lf 14832328845) (lf 14832328845)) (node (lf 140200686117047) (lf 7379562415175108132908) (lf 140200686117047) (lf 140200686117047)) (node (lf 999920078253801626) (lf 9372063008604333998182) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 1008916276754251848) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 119860189937736) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013430876934635680) (lf 81372988112916) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391803) (lf 999900282681540634) (lf 3391803) (lf 3391803)))) (node (node (node (lf 614411) (lf 3309929) (lf 972878686393663536) (lf 614411)) (node (lf 4228243495) (lf 1008911876090232856) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 900822185156345914) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 999903580008464446) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 100059182333963) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 954873077803057192) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104419557378146326) (lf 9150593976835685220424) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16577781943) (lf 828753600296828940) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612447) (lf 17046757502) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1008900880974053420) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1103472078591655956) (lf 1810645) (lf 1810645)) (node (lf 3326229) (lf 8191048005539336503318) (lf 3326229) (lf 3326229))) (node (node (lf 125355869642884) (lf 1008922873824018516) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007083520195) (lf 126458065109076) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731139018789) (lf 1071939183813967894) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 855771897110446112) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1071957877390688292) (lf 1335431)) (node (lf 10920940892388331929636) (lf 1144037459983581280) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12101532535098123534404) (lf 837769591349788726) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407143526599) (lf 101166076723236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3539321) (lf 936857586492899398) (lf 1187975)) (node (lf 11215908654132681310224) (lf 1008926169741606936) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027448521) (lf 9371972912422530613306) (lf 14027448521) (lf 14027448521)) (node (lf 1007735) (lf 999917873659625560) (lf 1007735) (lf 1007735))) (node (node (lf 18143619768341) (lf 139647305891880) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221098) (lf 1144039658134208552) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426767385) (lf 1144040757645852748) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007261) (lf 882806691430170636) (lf 2007261) (lf 2007261))) (node (node (lf 35736342700049) (lf 900822189384204346) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 116560447045686) (lf 1597507) (lf 1597507)) (node (lf 1144037465621381278) (lf 1103489673596534846) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211559) (lf 882806692101259286) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 7010555472807673069606) (lf 9463472261)) (node (lf 26941055131661) (lf 11543085080) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211803272) (lf 8265042165009354391606) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500755017) (lf 91268592762918) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 9059893259) (lf 7305793463174249873470) (lf 3288473613)) (node (lf 12550824083) (lf 12885426216) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 8412697187890150195264) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 14698111123) (lf 12483354682) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 7084369473998944649260) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961242) (lf 9150593986731289870426) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271870) (lf 8781541968785162420236) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2617548835) (lf 1008911876090232843) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 139650460008506) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025212121) (lf 675621317093015572) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 8191327228716233981974) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3309923) (lf 8191246172719034187814) (lf 1368199)) (node (lf 792728653582860428) (lf 17046683672) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947140) (lf 8486529194683838267446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15973761194) (lf 104465953783870) (lf 15973761194) (lf 15973761194))) (node (node (lf 1204243) (lf 125353386082328) (lf 999907975907491910) (lf 1204243)) (node (lf 135802102669463) (lf 1144014369366392872) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 8265096218100487585864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832377997) (lf 15033171975) (lf 14832377997) (lf 14832377997)) (node (lf 105015911309471) (lf 8486367059599694495788) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321755) (lf 16443179144) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 882806691967041556) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1035937874518523976) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 136352864600136) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 747680010642702358) (lf 15504023779) (lf 15504023779)) (node (lf 3162431) (lf 7969732118148251156512) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1663115) (lf 3260783) (lf 7674701315354766327856) (lf 1663115)) (node (lf 11879702695) (lf 981894675969933336) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 8486403096093294919738) (lf 14027448519) (lf 14027448519)) (node (lf 1958063) (lf 936856483760046148) (lf 1958063) (lf 1958063))) (node (node (lf 46730922074117) (lf 105562176487464) (lf 46730922074117) (lf 46730922074117)) (node (lf 16644513974) (lf 1117002666804314152) (lf 16644513974) (lf 16644513974)) (node (lf 8120901717) (lf 9371972920119112007752) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583272) (lf 8191102043237306908684) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 4228112407) (lf 837769595577647158) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 8265096202707324796972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701915) (lf 101165137092630) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 6272631657866327261206) (lf 3326231) (lf 3326231))) (node (node (lf 88858040197222780681601030) (lf 1035944471588290644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 125358956118106) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304034852) (lf 909811796251590682) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342661) (lf 828753601907441700) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111a102c2050135499e13891bea4cb036c93148139146204a931c07d04fa02e2930c2a90171497e02f827f0171497624785a08ed7026c3b58851110619d292dc42709511db63b6809aa4b31354299511b8b5a446a3b1c763013507de0fb8200911722a444586b295a70ce45695257854e0e6292ac3070689494e1bc829e8f8f16b424d42058f8e0812928c72b068d1f9644087e48f7321443dc411980ba0462927c05d032a045a3fdc8910ff549360e78260a497039c8e1524980ba061c08b48098fd22022923c04904aa49160e781ec8ecb1d9404d51d1860e026c8e8812ea4870e4c181511b8136126c88d8762a4830a0c34a51d9839a476291fc6fb05fd48f637d8302844f0c1c113523b86060bba91cc55f096215ec29f52378af635328dac05f236948d60c7923385020dc210fd213043e1ebc44d52138d96484a8bec29507011eb68be87aca4630ce41bd522f830205fc8cd830b245b22dc3ebc8a90fad48ae3bd87948f6f22043db522980b601048d2514380b601048a15227854e07b2912c82b0fd21d821fdc06108fe0ea41fd5223819a09641565221912e1fba90fc8510e9d487637f921b8e3a225445488a68f5f221c3d75219814202b48ee521780ba039c08c47558eaa20d28dac27f236948568a785b6a4271b6437f521184b205b2907c8b7108b22a442251898cd61a5a3ead1890fa9225e44c8896a41b1dac04d520b8946175a41fc83f10b622ea417c8a9105d48261bd918fa31e1f52398c6e30b021cc2903c63922094816158833f061522ce45a88b32335480e24180b8a403123c2ce51c380ba064c8e151ff80ae1da43d1809b0cda081a8e7c2290f6b026c8e787b48f6722843d951fd8386185410351fb91221e8208dc05d023547e645a87d4a3bf02d41ba408f80f2023a3aed1df0eb947de3da91dfa3be0a728fac8a30eb946ee8dd829ca3e71d6439851f18d961d648cd51c78d66471c43051e380ea015c0e191e304521e7c8f7c8a30f691f1e3e387a0a3db06dc1ce51eb80ae478a8f4c171013602143b188a10eb5479e01f804102d51d9e3b3809a900b224440251e58f4a214440351e3838608028f0c08305361d748efc8a30f8547760208062a3b701fc23e80b88efb1df404d477b91221dea3e3c8910ecd1df63b4877d02211d463a887c68ef322843bc474780aa1d1a8ecc28b00be0b5410651d791021e2a8eac17902211e1e4518786a3a7121c2d04801914220028e8c787239f228c3b251cd87160dc28e5c791034d1e763ce88a10f211d2e05082ac8e8f039404d87630eca1d1c3a587910f0e069c2bd8130a393032403147718f26228c3b851c7916a22228e2c7510f49470e16b811483ef1e9404d87510ed507be0f7801703ed47062188068828f01ec0a351bf838607fa0a3c0ef028d46f614d91bb81361f044508762a37302840518374a36f017c14591b5839a0832034c05b00d146ce26a8108a36315e42e951afa1fe1bf28d6c06107520ffa8d5c019235300b40f65115808a44528d3c72f0eb322cc3ac88a5914a1c728d2c0d100c5468e03d8146a203122c2d0436f8db244021b6c36f01660db28d0c0b506e11f4e340873e8eaf1d5c3e9519f83ae076436447078da2149438347558eaa22728cec6d50e49466e36c917ea2d745ac3ea4753912e1d4c3f7837aa3330a441bd5197816e167a8cac6f10da20bdc385519390b21d543f8837ca30346042db519183a600ba8c7c7590fd546363728730a31706841be51898eb21fac1be518786fa0b2c8c2c7eb0f9722d43e551838b66460641788a910a945fe3888730a2fb1d4c3f7517b89221a528bcc6cb0e0145de256915aa2eb0434165488d911a1aca418c899106145ce376873e8f031d543c051718a1637c28b7c3f31cc51f6e425885b0fb5210e45a8842a2db210c8b5c8b5112545a606b82aca2cf1b443835165836e175a8b1c7530f9e0b2a8b0c82d107322d441c515f8732457615582a30171456e375850722b3043427a515786621c928aac2870471454e37e91518b66453e44b889910ad180e3698602a29b1b3c27e84ad0989452e00a802b07c945260e782530471451e1a88320a28b016c8a1c0d300c544661d89118a283450474c840f1d15450689c8e9d08223a2289fc29d0f3a22843e0513d86560c923efc8a10fbd44ee1978724a27310642068e8ea26f01841fd406580b60344032477d91021df289ac6cd0bfe44ce38e8865113222aa0e9c1d103a61b22898c061090a0fea897c6ed0b2d44b634a869d050644ae24780b8a253062c2cc470d8dde1c322dcc57f0b71449e068912580b6018a891c0d100b610c4032470f8a4e1c3a890c6d10e1d447e36886ed0e15447602d80d300cd446e4508820a23301fc242844ea2271704392459b80fe0eac88945978b3602d42cb511780b611fc21483fca22b016c06a842f00c9444e23e844ea22311fc21483faa21f1c741bd88a711521fb2886c6df0a3a1c02885c3330e49442629e871d108622d4452510783aa08e2882c6cb0dfe17ec881c89510c722a443151018dfe1cbc87fc89321fb22d445950fb8d961b742868700a1f31b2c325851b0e0543de36586df0e0143d625b84b9005d43ce38a82b1066e0c22878c1d5050a0852877c55f0e2615ec258853ca1db140c249841aa1d707ec10f46fd8d961bf220dc3f30835) (ReplayFast.packedGroup 6 0x3d1c30a8f38a63b183c338531b8d92074c01785e303e94c660bf82c502214c5e060803708b6021a98ac04b011d4c4e0c481baa62310cc03552558bde4952987c5350b314c36240859e8c3f187c31286c8a61715dc39253098dea1cf2983c52706054c161da83b30d911ed603a8273060e1ed2981d1fd07c90e461c88724a60304242bb8168a5ff449c0c392fd802a045a1c5c28101ae0e2c15652fba3f607fa97cc42b00cd4bde2e381baa5eb0e3439252f3832a0472978c75705954bbe8c2837aa5db011c04752eb8d1e1cf2974d1c325cf005489252e58bc2180a971c67b0cc14b6e1b88373065a4b6a970c283055949ee02e927aa5bf02dc25452dd832e0daa96bc0cd00924b5a96dc2b706490d3e1a780b8a5b30a040cb9270a5af096404752d5832e44aa969c5e70cc54b4633e80b8a59f0ccc13152cd8c160ff2965c117005644da964d1fd07d14b1e2b4871ca58b080400683f4a587122c201512b851e44aa960c48b08014afe2f08662a57b1dcc3af52bb87524ae62459136a56f116c042529b86ee4a6a95acf390c263d12959c47f226d4ac62d881a6a55f11fc254425b84b61c92956c02d07cd4aae36887248ca308043cf87a70ff221441e884ff0ca1472e3b191caa553130c08152a78752100a952c01f03d94a8e3058402a543074c0fa529f891a0ea41fe529d8086449294dc2c305f14a66309929787420fd294ac47f08054a4e251869ca5231cec2cf528f8e760a3c1b9528d8196023a8f9c26923e54a0e0c9811aa4d3020c3af92538ee60402917c0cf011d48161d483e8a3ff1c743f9837ca3fb0ebc1d686c882bb05740af8724a3ef09a411e81c123e747dc11451f1808244928f4c88f23cb21642d951e381ce486408b51e1817e00d412188b0a3bb036425451bf88be207c447518d81ce045a3aec75d01051f86202853085e747bc3f042eb85d61b0417948b5a3ca0fd23a3c17d0e8d22c603891e083ef015c0fb420580ae0812457c71123e522b613c91fe915702f48f448a982f248ba453c273237d1c0636587008fc7015c3f1422780ea089a3e3c46d0f8d228e1369252914301dc934489980b247f2448c71123e10dbe388836e911b05cc941488984e2478a443c7152409221602681ec91071c448c6470f8da21c3a2a0c7130a8114f6389853c8bfb1b342fe412f80e604ba0ffc05703fd021e0388086845301d4114413180e604c209ac07302690fd602c83f4810701c4041444580ee1112099c0730265080e02b8202840f015c103420180ae0802088c0550221110e03b8442810b01c4042408980e20222264c6cf0991133636784cc89971b3c26544c78d9e131a115c0750455111e03b84468dff1b2c37f472d8e221cb2184c7150611150e38985428a7f1c4c29f430f8e2a0c3a186c71506190c2e38a830a8e071b2c38144c58d9e1312397c7110e5d1cce38887328bff1b342ff45f98d9a17e22fdc6cd0bf521ee02e91dc90f32264446486f913221ba41ec89910791f3e44c87ce90cb226443248759152222240dc8a910351ef645487bc90b7224443a479b91221e6a3b9c8910ee51d8e45087628e8b22843a24811914221ea3fac8a110211fce3fa87f28fbb1fd43ee47bf8fea1efa3d8c7f50f611e0e3fa878290b3216c42c484b90b6212a41ac85b1069207e42d881e901f216c4074871910e21c240ec88710392036443880c90cf221c433474f916a1d3a436c8b510d91fa63f4888490a31fa443c482b8fd220aa3ffc7e90ffd177642885dc91032144441487790a221da2b5c8810ad51e5e44087968e93228c3a447f991461fe238ec8b10e39223e457871c9113229c38e485f915a1c72427c8ab0e391ace44786b28e9f222435945dd90be17722b5c84f0ad5003e3a7800e8e9b1d3400747498e92003a3a2c745001d4a2e183817b04e60d12933c05724cd4756072805523a94a160b89284a4731c4c91c47318e221cc2944c6ef0e0d455603e91548e1b1b44386514980fa4522888c0612221113e03f844e8c0b1b4c302420d80be083210ac05f0429084602f8210841f017c107421380be084a11cc07d0471441e03e910689b71b5426d43fd80c20ff208ec05d023901ae02d806a822f017408b46098da61822303c6d30c0d138636a84e089bb1b5426e44d98daa136226fc6d509bd019e02d80668e131b44384470b8da21c2a1ffc06107fd10060308400a50f1bbc8b35131876244c288ec0432239448e0229122a1e3017c87841a58f2a0692942c07301c604ba92ac5ed005d487e197825c82cb061c08d416382ca1c8c0b1429b84da030c1bc829aa34b01740c391a4a37f01d40bd8307237e04ba201c061080546fe3c5822a8e5317140c5859e8e031ca438047b78cf61d0a3c5c7b70f151f9e42887e68f4309dc02b817b24aa1e848df47e384ee05ec18391bf06921e863d088910fc520663f488188f0b22843c247a5801e487c3d2528381c2047c088528180560faa93fc07b032249c293ec0e9005d045602f818705b6045293dc187017149e605080a50b411ed63da822a8ed3016c021806681371da404d51c9807e016c8e452778086449a93ac043228949ce01f9144a4e3036c24080b8a4df034c031c01f002e018a8d2d1a5022949b602e8117234b00548d2406d808a01b23bac8810ee949ae1bc81a4a45748ac0d55269874e)) (q (ReplayFast.packedGroup 6 0x63408b54558ae205b2a29c1bf28a309e4100544f8aee1362a1bc03f286d470602291c0a89b00640108027005a43d426e48158ff62052a25c0b5014a06eaa24c68d288f179c31654458756113aa21c6f50e7d15362a691a2a883467c106543f8a7604d2a1ec05503024832a1dc3b90d9150e61388206a86f03240335435840250cea1987a68f7708a43dd94338fd219c2804d0090ce150c60d0934f0e0550be9a6941aa85b04ac18553a986524ea2a15c05f041e009405c5429912a218c2fc54278dda459aa12c3290e49508e34086f30e79508636d86fca83f19a422f54038cca500a94ac43b252a10faa0ec04100d1506e2ba85d2a80b1bd41ab8740a8070f1432285f8a77f06249de538b8db21bf2976d2ed02cd4e262f092bf27161972969c5df0c05207e31d85db0cca17e422f881f10d14a06302860300a24e227ebc5e1045a197a7cbc55f0afe14f24d7c3d707be00ba4d4c0152501269e19e837c934701fc03e92d2925307ec82748eba80e23ac7cb89af0d9625fc494940313f226a4a0289a3112a21d438893f11365268e2b2855f13464c044d34f9784b6249438448eb93f223aa492c07f00fa1af433147d38de61f4a475c8eb124a25d2502c2431e0924f60f185fe91d7096c4758579127a287c502493d80fe01ec2b8855691d7096c49e88eb143f1bb438448eb84b64fec05580a9014e0dd42cf88ea941f1bbc38448eb80fa01ec7eb9093067e0c1c475810d1f2d281650f8a050b02283a50fc57b0b0e287a4c4d3bf0b6d24964928988a83320d4262541780f2008c009807b021205aa886c569267126264fc8964924b24944c489fd8aee27d6198919c931324f4365807f00f626242ae85650abe236c4fa910d0aae15644498579095620e48ad49898b461c544c48511282d262603f807d1312199c95f89fca82f1b2c38a90f7112a27b443a541590ea2254282917893db19a44f654138cd61cbaa08c6dd22f1503e33c8696a81b01fc03e92be9daf15b476b492f925e01fc03e8665257e24daa05c079002601f401281f304c5502629084d8a80f0cbc03c807d054e09824fcc33100f201ec4fc54058a0a43daa01c07f00fa199c95f89aaa01322049064ffd8d960cfc1b74f7f91e6078c4b4425b84b60bfa76bc07f00f6162c2ab49f98aea06dc0b449898d96236c4c489f9243644324f6c07f00fa199c4f6425ba7f602a404e807f002601f401286d1224a08341988fc507260e2449e894311e6096c0f689251dae078c95f89689daf01f476b425b87260cc403e825a9daf3b5c7bf83071c413dfe8048f7f058a3ff2a00c4af098d4c0603f807b0ade4ffa8bac6eb22e93f1e2568501098d3f1603c8023002601ec98081629daf01e403e807b1dae3f1411f8fc6a7ff12d42ac53fd802600940f653fb814e008c08e53f990be219c2fc53f784c64fd6009802503e54fce16587570dfd27b695f89eca7e301fc03e92e2a7db1b7c9f65163a2c622e29f7c75705954fb616591790eaf1d5c44f53eb8afe14fa8c3c6df05620cdc8c353e9a70a13129f3c72307394f9633d8698a7c70a140ea820ea7c309fc9ee53df96162c041e28af683b7076c0ee86c8a7bb073410753db866648ba3a2c057037e1d129ecc0d707260ab29ebc04727ab0334128808ea7a71b8439753d181ae4f3e0c480b8a79b035c0c580b8a797123420053c984fa09340e78238916722cc44953c7a2061bfa9e2c6cb0d4b486c87b42cfa41e14fa163c2c70d4a0b3a9e1c04d021104be0bc80e5025d4f0614082aca77f216444752a980764aa29dec07d050e02e29ddc0e101ca3aaa9dcc0f523454ede028802ea76b11e430783f4a76702dc052820f002e019a9d8c18d01de04729d7c18f06360a1c1b553ad863645529d5c0cd011d096e12e826102be096a9d4c34b056e0c7a9d3c33f21ee43fc8bf53a585020dd29d0d3a107394e8e87e872ca7434b642eb539f8bb617ea9cec4ad09f6131a9cdc86d10c14e6642c88baa72f20c445c53958ae61c929c9c57309b14e463788708a71f1b0c301538d896a13629c5c28922910fb6368910a87c70f8c00c83eca7130eac1f25387a2ce1af43025385906a223a9c1c81d08c54e062bf855f0b6d4dfe2b784b509b54df641788630bf21ab4262537b8ad20f242315379896a137a9bbc33906190eb636186050c0601441d683e4a6eb08c489e5373865a1c929b8c5e10cb94dbe35d8724a6db06dc1cb536b866a0c829b4c571028215529b3c3db0c054d962bf8540a6c720d444e9178a6c31ac4187535f8db245e29aec7f910454d6e0d085bca6b3041c26f53578bca178c0175261854249829aac32b0e494cb62b0932ca6a71a2434380b9269a129c2e953518d1202e29a7d22106f94d360da81af01714d2e19a837ca69308c432f53478e3a1a7c8bc53458bc218129a1d21b0df94d06118831ea67f0d4499d533d854e1a6299dc67b0e7d4ce690d9178a66f1ce41905335a4724cce4239331912e45e2997c481094e02e2996c4af0a854cae02b8807100a47143b3800504014ca603b84750ec54c9e00a81ec9fb30ea421191369f670c1c1a44f77809a07ca7bacf7502f23eca7bacf771eea06047ec4f7782fe05ec0c18f769f6705f40bd8fb28ef347d440140838066015405e8083111a1de43ad53258da607ca991c5e70cb94c862ba816ca63f) (q (ReplayFast.packedGroup 6 0x14c26e5c0ad013e06ec6e5498b810a4af4081490980c2016c731840f1cd523fe030805b1bae103c6e7485d8aca16da1bfc37f015a262c04f91610376520c05880af00be017402d801d002221746fa8df31bbe376c2cc85b50a4a0424484821b0432378c6ee8571055a095c911816c90bb458408680ad1316027c0dd80b100b6217470b947d0b3e016c70c80611c22017c704861328d225aa42ec37f13164584a41806100be016c00e80110b6a047c42e85250de204246eb8dc51b9e517c309946928ed0dfe056898b013e45840dd837f0162018402f805d292651f42cf9177138e043442e88ff0c6618d4362873b05e9271e030805d00b637d42078dea91ff02b404f81bb11fe271c4849176938f02b404f81bb22ee06844e38a14a2ef018402d8e19081e38424e3c06100b645da47fc06100b623fc4e391778c860fcc747516186fe396c8b094830e0a13e41bf849100c2016c46e88d50a4a10e446c83bd095a1594262882d21fa45da483c32d120d45de030805b092210e4248802100220faca3388e30dce1a54335872d0cf623a24c5c98b1199458638486ef28fa238c8bb805f22c2413249ec6671279438619782a70739396e46e849311ad372e02d947893ff157c457498b8da202c4056898b21c216644c8c33113ed262ea35948313161494030805b06fe124421c83bd13fe23bc38286d128da086c4778219003a0044084806100b6007c9088e5b1b8e373c6e183870c2607cc6e59467058a264272dd211016202b402d8011003e047ca4a8e5b29223872a4ac0b1015a016c008801f0726385c70394918b3207b4a44c5712275484600e8011021202c4056805d00b6007c6f98de31bba16641c6839303da15c4908546d80ba016c6fa946d00be016c71f546da8da0074008810900b6007ca44946703e6375c716811f042e38641c98e5ca9135224a3649ffa90613e438486d70dde51f48bb90e113fe458630990ba93ff26444ff8a150aca12b40869160a8d71bc417b87089317520c1bf805d00b6252ca489227081e37d4a36805d244e016c2078df5080e3a1402f8e3f0e0a0084008801f1316519c0f983e91c5a135410b8dd71cba047c1c98e189317016c913840f00be38fc4c5849307e627ba913c06100be016c71b8e8f28d6086410d8e25244e3952a35c05b00c20174a358deaa927018402d948f1d1952461bf805b0e1251f48bb948f881e3a92a45c6f122cd520ea45948300b63a7aa46c4ad0989522e1bf849100c2016c21e89d6a91324e40fd896aa90f085c72c54859bc604846e35483a8fa459a1bfd48328fa0dfc8b349d7a90a141c28589d6a90b237428188d49317262c0fd8a14a8fb02c4056947ca9070dfca40c06100ba016c74f8df309d23a32a3fc1a10376385aa3ec6ed0b3d23d673381231bc90dfe05880ad06fe167c47a5479a8f2372402e805b28f7047c6f2547980b63832a3bc9c703422852a3acdef023e3742a39c01d0022042247ac8f500b6518474d5463815a027c9d1c331037543a602e805b1be64e8c70b48f5919a0dfc05880ad013e14942cf90e121d2517c47a81bb07260bdc72dc05d00b637cc7528e5b043651b2a2fc0ad0162167c00e80110212017402d8df32747047c6ea49099212068447f50e9815a0dfc058859f00b639a2870c05f20d3016c71e505fa1c2419c82f860f20d1438687490df0c224382874c6130c2a43a2978d3a310a545de03090a29caf0cf44418a1186f627063f988bc9303085c72e49078ae205040b3485d931606844c045bba8c6456a2dac9d711aa06844da437f943e13e42da837f05ee16ec42e805d00b651b46f748c3a8ce0fa242ec5b528c116ee27c85b506fe02c404f84a900be016c008801f28e607b474e8e3904360a9c72b437f8dda02c404f88c306fe16ec42e84a9120e23524dcc7250aee0f92483c06100be016c7448e9d1c72184c32488e328ce237a42ec06100be016c0d089d728c23a2474e89b91c7116ee058809f136a12a4030805f00b63a2474e85bb1c710dfe056809f03761bb4030805f00b628441bf89b51c22382470c85bb8c2619244e3946713810dfe48385bb10ba1fcc1bf4a1180c2017c02d89d71c22382470c89b98c26192450a946714210dfe02d8e1900be016c704821b1c160dfc349833522e5230e056809f0376016c461890911fe0684a308e128b6b287c27c85250b6a23ba490ce090436382a47ac05b1c2d16d647a86ed0da2248417b945f0b6a25840cc89b906a20ca41cc49b9919a066449c8957127e043415886eb095a0cc48ad839910820cd497845b58da21bb449082f712ae25842b285b510ae20f449c9177119924864dc894512ae02c405689610aca16d442e87f306fa45f419a89210e820ccc2cc89f78ae21c924dcc961128a068446648f5815a027c030805b08720ef447a82f70376241ca3a88d913ee06844dc547592c2159425691830989241e02d8e1291eb0ef4a3a8909120e23d4a3686eb0aca12b48b0c4f522c21312a3ad4730d3a489e008801f244e0be2a39c05b28e2389c02f805b043238e2a38c05b1d3951be47183f311a951b6461946b821a23d2a34c06100be1a0431a546780c2017ca32c5df0c65518e41c8852a8c302c404f84a8a8bf1a4c8b986ed070e1c22a2ed125002e0832a2dc6590cb618b2a2cc26b03ed46168c2837ca8af) (ReplayFast.packedGroup 6 0x528250bc38f07e2285c98784d3080a45dca319468a61f016c8bb85c509de523a952c5c3261d489e33c86308b931724392514986224522751c1ed0c0d0c56039807100ea02bc02d801f1cb636c46da8315066608e272dc01127b5107633a83870839393630a8e3e91bf172497a48bf897e1b221f8c3f109d20e3a1f8c38f07e24a9402d84d701f6489c70a8d6500be38ec484838f080a02c404f88bf05860b1473a8e4d1d42102c7408e5b09524c840b1838311bd393602d8e15071e101474c84070fc23a0446e84f10bad22fe45f817300b63594070840500a639343be80c5017a3a646dd8e5b2945393602f805b1c7609ac13c8e591d461a4c7265227871e39341c78405244d1fc642c87f0a6331afc36382f4a54b0e3c20284d700b6047c70a8e4d244f016ca3085c709de3a7a484c05b244e24247325227880a02c404f84a900b601746f2838f09d2399c27785c31cd1396e058809f002212a49ed84f10e49385e29b81309ac7202c2cd49d78aea1c923f0c5a30fc1237e05780ad06260daa46cc01125491f862d687e091af02f4042441d8e4e0dca1c7c05b00c21074744838f22723a2a405d37f07c91c0608187730f1113c601080110ae60f921c7c05b00c210744eb84d700ba37ac7318d6309e2047c70885cb071e101401080110a460f94a3944f193ae13c42e5880b00c2016c7318d63071f1c941c7830289e3275c380857309ae016c0308e6313ae168c708841d1d1203142788d630e4913c602d806100ba37ac0b980e100be38dc05780ad00a6069c3ca87930ef61e1c4469319058639bc1c1836b060a0c4c9428dfc883b275c02d806100ba37ac26b80fb1c2e384408f8e5b0b863a34278805b00c2170c74684f909221074473880b8a461c0646c840500c2016c010801111ae0f941e18e7a883b018402d8e8f00be237c31f83bd11c6107431892231016203433588e921fa226c380872e9cb7016c030805d1bd63a2c273850909fa3a3447388d90b82459c35f84da931700cc05e898a9c2f016c030805d1bd6171c2e68e8d09ce3a2a4ebc05b00c2135c731805b00c201746f58405015a027c4eb8e8b0a620dfca308e891c2e38440dd82f7244e396a70bc11f0b5a237226bc4050162027c26b84a91c2e51ce030805b142b46cc50a8e7aa367520c74284071d39285674484151d1d135e70b806100b6135c50a8e6289af46cc030805b293a15d426b8dcf28e61c9226bc57509ad520e207949289af385c8d9949d09ae520c392549d80b6007400886d51ab304246ac548380ba016ca4184ef1be9520e02d840b1b9a51cea3985232905021e121808691bf18fc32288e325a6237a70bd1b309ae385c02d8405004200441f284d500ba13bc6df525980ba016c0bb81811bb5385e8d98e1700c2016c6e751eb8b9a51828d9c4d7236613948f54e4d80c2016c8a08e4d081a3a728f5c05d00b613bc6f851b380c2017402d8e8b09ce37aa726c06100b6450475048ff838607da442c27123d518d611290f289af46cc31a88ff080a018402d88851c9a3a2c744841309ae39ea726c05b080a393474c840709ae3a02726c05b080a103420484d71cfd244e459921289af135c2eb815928d122168d9806100ba016c4428e631bca13a473348858c6a23fc8d992590b8e1014030805f00ba016c01080111c9a529420884171bd638dc7088e7b02460f9c44286930c623a4430888e2910b016c0308d632226017c71b949d0436244c00f83331109244e3029387122e177c31f8912a94b3934030805b1d1e017402d84e91be9528e740840b1d41393602d85c11aca528c6dd8ea10b8252941998e4ca93f1bdc17d4e4d80b61704a5285c71c2a3594057809f1c9a527c156949c9c9b017c02d8e3b00c23a2c05e807100ba37c40b980af003e09ac10d94a7047e39341968238a94f014c1f891baa94b016c6b28724a94700449ed8724a943085ca2c549d80c2016ca4e549f80c2016c889838d293b397472a84111cb152660918173035551c601080110daa1b4c1f444d78042004426b83e4a4b3016c0308e8d1d3e104475251b38c6a23fc030805b2366170c7468ea50816385c74151b391fe4964a4c9471080e46ca50bc405142d46ce00e80112366016c742547191fe4964a4c9470a937050415b8320a933016c207840b1c2e39fa92cc8ff00c2016c7449259082a385c73d54978ac2500292cc05b00c23a3a70bc4d528e5285e010801107c918d670b8634942b39ac2058e608c6b49641bf8a1700b618d450a863f292e3a8231ac0b1015a18d4a405497a4b20dfc2848a1691ff018402d88ff1b9d375644a882f099923fe02d8dd5080a23fc1bf89d70a62374a47fc05b00ba36fc2748dd30b8623fc6e841c5838e07143a747558eaa1bf292cc4050162027c02d85a30fc249642548dd0a4b3168c3f0840500c2016c92c94611d1152560fd8916a927102c73f54918bbe18124c0c9811c7d496620280b1013e12a43f0805b24b2140c74c525980b61f84202837f24b239fc2058e9c915701cc455548386620c0aa3ec8130f3d51e62ed85f8a8ef518c3924635a446167a318c6350d7a18c2a36c1731d5151a6010801107ce517e3698724a57b1b6439647e18a0601843f0805b1c2e3a2a3f0c37f00b6103c20687e11d41488e3799468a4230ce48cd5161865a0dc270bc40506fe)))) (q (q (ReplayFast.packedGroup 6 0x220a92cc6f724b156366a685671a39562e2b784b52b13014402684dea6d7466c095936aab0f0cf488755858da20adc37886c88ea71d4c37f5583856e0c9aac0c66710e95066a0c8868aaff15842b48d10aafb083431b557b8e5a551c2d955798cca0f249f4557790ca1fbaabac5610ad22f92ab9c4af27d155c61e4937c9a1f15842b485651a1d55be35a86b70c5955b62778ec4a98f034ca63556b90ee201aab4c5810e59559e27c9426a40f176c36d9206aacb14446045199866a4662920d2410d39558e3f9917caac31bc42959166a7d31b3c9f4555f8da25092aaec6ed0e79556e37486cd0c724872aacc66b0d29555e2939166aa831b6caa05555892219ac34c55538cd60a4434d54c18ae20cb4a60543b876e50ea1dcc02d00320ee2aa8c6950d2e09fcaa7c0db055955362518694aa970cb40a085550d721c92751c329056e0d2c19043b987720eac751554985220972aa3c66b22f5440e26b91032715538e9be94e2aa8b0cd43a154f988fa53e2aa1c4bd028a1552aa0c6390dfd54fe1e4953d8cca0fc2a9dc3610dea1d026a5c4fb1a9554e61e4948caa6f16044c45535886a011421e5533856e0d7c18f5531a26617ea58dc64b0c7e2c6aa97c24f0d3154b603f90f509b2136c1d58105005d54ae9cc85b2aa5302d41b9527d80fe136426d83ab24f94cc636c9330aa4f0cbc95555258d961b3460854ed866e53b2a91c31513c9278618a89e0936b0c544da5521867a53b2a0ac6dd2829547e0c783708fe31fc41c0551d80560064084551b8606361aa8cc6e5067a1cbaa8bc6a10df9545693086988fb71f6c9965513906a21a2a88c6f30c6d543e1dc950d8756180aa85c1dd039e1812999c6d90a224ccca8154eba9d622e2a72c71129c9542644a8702aa0f177ca82c6ef0c5945c60869170aa0712bc7cb51418dda4baa89cd141227154069be8894a9ff191448954fd803207caa7dc6b50e4953e62448698a9ef0a9413254f5816606ea8a7d14f0e0553ce8a785bca9e322cc8bc54ef878e4532a76d34f21ed53ae44b9212a9d31b2c3678bf8a9cf061405c54e590ea225490951af8c2646baa71c8952715538618a894aa9bf225437e54dd884e18c2a6dc6ed0e81536619f888729af48b439754d58e221b6499c54d3a4361c0aa68c2fb1b2d533e287851117bd5336288851314b950c628e9430a74f1b949d347b582f61ed2458c0bf11610fc631c83f0a997034403549298c8224a240fc3c5103d5326063829e9f6709cc7d9531d88f24c72454c711115144ae03c912a810f00d404354c784fe5172a1fc17d287d4ade06092b6a7a30a049e853658abe4d92113c273044d1f1e06287c69147030c45148a188e2228244cc27511310dbe365836e8b73157c2dc54098ae65022a47c56f295d075e0eb948e888711a42214d5b8322356a46bc03311ad515e0779456a98b0cf4441528f832e4a3a9cec5652739223602a888ca28f0ca48a3454d832215328a4c2872291441e1429106a987157c2b389e8a9830504a5fc5550d8e0c92a5ec48f29770a2405c54b989163f62a5bc71110bd52d63888713141952ce29085cea96306dca0d54af82824c22a56c1cd041952ae15b82eca953148c94354a38a42528aa53c1e311e1529635f9166a94712d49c954a186ae510aa4fc63d03c6199c9cf549d84fe084a3d5c8630f55524e014801503e5523e1698210a8ef073410854738d8e0bc2a38c48f032e1cec2ce5439838650e2a37c57309b551a637386dd0dc6355aa33c6f70bbe18b289cce9d22723a82a31c3c9078e2bd22a6c0f70a9944ae02d80c9225551860df827703fd51460e781f0a61f15b4984c4b50aa9496636491fd23d717ac01751af8db246bc39644438746114422150e986ea0dcc19483249cb703dc2a891a29bef00f420a85f7079d36be1b8930906d5356e243854f0b39285e06b81bb055a271e2ba910a85d318c431682e9023924260e6821491bb08c412e48d984fe083a461c5010a0e1434696479b80d601a405285c9803244da26bc6650bf10fc636d85db28521bfa1c7c61528a10c5618a83f1071e017402d8df1082237d218ac31500ba016c1f884050162027c26b84a91bdd135e1f889c6862b135c02e805b07e2356c2e48e5b062a36bc02e805b07e2135c6ad85c90b9a170c6f992591bb602f46fa833300b60fc402e805f1bbe0e3c309847711b2377410c81bf22ee07dc6f182790d2637da0f3c75f0f36079a26bc3f100ba016c4e38dee87e30fc41c7840509ae4c3c29844d789ae0fc41c7805b2366170c2778e8308163a92278c561095e131226bc4f1080a0fc4484838f09ae03ec058809f00b623744618a1723d6384c25485c309de43a28f5c4d3080a51c402d91eb28ee17142778e9a942f008400883e9142e519c382852e942f017c02d8a1712d6184c71c91eb1c11285e02d8e9d23d63862461c3f1071e285c4618523261d230e48483f1142e1c14202838f004200444614a1787e2101450b853091bb0fc420288dd0b4614c446e85a3071e4c3e277837e9187230ca3748dd89ae047c46e8a1787e213e41c7840500c2017c010801107ca0f9c291946f11ce13bc279863128ce19ac37988e90fc31cb487f917889e31014a3883f112120e3c26b80210022124450b811f0fc2237427883e507ce148ca37869d28ce4bd4a4f5177837e) (ReplayFast.packedGroup 6 0x445434e450f8da60ccc4eb867d2d0e0d3c2f0850f25564d142bb93c904aa180c34e914b1a0712a405080d923462c969e181628a1f1b4c199930b0a1d2c562bb90f5005e041426d450f8da60ccc4eb867d0cf25a1c32c834f0bc208ec301860504aa14a467b8d0f00a20f941d4839f2792452c1de8f49162a1a7425480a101b2468c0b180fb164a343c5f68c0b17f2300c5ef96990a1d2c9636c8dd481133c9c83b90ab215e02fc229846901112c5658a8b251a06190c6ab4b159a5e42242788b150c823512844c835113a30345f090f915a13d267a4908921ba438c05f84710112114c87291151d4137568bc8dd51a5d5a6e19c8bb6a9af0ce4a6b830cad33161c6015697a12241dc1bc8ff2ad2b0ce41844a71866e29c254fc5810b0e2a7a281c4fb0a052a862bd8aa0ad270b048fe4c6b809e0422617cc6b067e30ba614c33d067230a2b48c7cf1171267619c899cad1f15d495540eb81d603b4364562dab9a2b3a856d0ad2c5a0e9c85254bfa97e3942b46c1910b3d58b685690a520f23ca48598471017e114c044c4452c5a0222b45d1a302c55a262b88552ad0f0ccc2f086d30cc6122430183ab13ee113a3dac1c30f695a1602e80ad06e20baab41c08b02d15a0625e8554aa1b0c0caec54eb8dba1bfaa5fc21b1c65443636584ff22190d3e19985e10462197c1a794eb028215c4a5f8323051e1cec0cb92daa7d70cf49f554eb8bc208c432f8663091254342275489a9d64af23d9c7b30f210d3e369948904621784331865f091201fc227802104620ccc152834d064604e433f80b8869b0d341a7567f8aea44ea152c33301160a94130567b891610f2b3cd67b0a0259e2b3ec50917c157ee25785612bf559ee54d850b19c959e627e8a86acef30ac0868a72aceb10f4a9a9124ace719143238ac092570c54495567182821562b37c6bf09b159b69148436acd70c0c1755669814602841b956678b9e175c2c7934caccb128c21e51598b0e4562b31c10d1f4959861408372acbf0cf41bd515989624562b28c3c92ca1597617c8708acb70f24ad756598de2555ab2bc56317c557eeafd88a48f7f1b8c41f872c84971efc125565593821cbab29c6ef2aad59461e38cd8ac9f0f14324893cac930f24b24564d86c61a2439f564b8b1e1d0ab24c3c719a14d4e2ba93530e79591e2bb84daa82b1b2ca0a5645821a35fab21d15d073947ae2f491eaac83161c9b5563f8dc60434a62883f907e13d2b1ec4af26d72254449884521fa4dac29f54f18db253c2b1dc12b26694cc63989331117158e60d0810d1ef14cd62829334ac6f15a468b56358f7a1fb29f5c5650afe4fac9078882ac67489424a5631818e125ab17c68128461a5c96c8694ac5b1fd43ad562b8c72191c58c56298ad22f9ab13c3c917d958962b38d0cac470f141f8562187920f1c66942cf8dc612c42c382cf22fd587e17c8a1eac3b04ac0b3561b834229eab0cc29504894bc697885b68f7f1efc435561781a205b2b0ac1fb0c31584e2438598a7ff15dc0a093fea69715e49a594daab5f0f1c5e95239896215ecad79238ac234c14201560f879213c4a8985fea7074e0c424560d82ce05a40238108ac170a34a2056098c0601440f645038a06141c53e4a8189fa14045405607a2f243fc39753358dba4cd2b02c0b50951580e2478598ac0303cc08c45bb8b7616caaffc6f30e7d56b6ad690eeabfb047c2db54d58d965352abdc855116e55eaab1c1a12ac61c72afdc8430a7d57e60d08988a30714ac890450f8786124c287918309e1211e423883109e155ee37185812af54a3694695f7809605aaafac4b10af6456aaf9c9af0c0546a68d483e4abe30b5418f55efaba61562af6c029005a12faaf5c2970526026aaf4c5670aca2f8a8a6c0a50b3d1d5636e87552299579e1de8602abcb177c3034d2183420e02687cd0f1a411d368eb874cabc70f0c2785151a2a245e2946c167251a05aaaf0c017005a0f92690cd210ace157c6824d219a0e158c69055df999e159c66f53eb895e4faa697cd2f0c7e190457b4d2f99c6192c5864c558dbe1b6c62a4a9d9a5e147454e55dd852a0dea46ac31511a9006e03d801b2b91533e15e831e99ef33dca67850511862a6a67bd5dd09fe33daaeecd2d0a12337a67bc4fd19ed576e36c86df0db6318aaecc11705d5575e24384892ab9575629884d8aba7121c2cf55d18a06141c52755cf8b0215ec60255cd8a0a143452b40cb865a032c190818902cd534e36594d2ab97159c2af8be4ab930c84191807d0579571e03d807d0645571604e80a703763f12ae1c50d0a122a0215ec2bd057e00baae0c07b00f205aa065c16702d6032c0dd5347913e4d1aadfc6570d9156f60818771034d56ee1a88740a83f124ca0f55b983660e62adbc6bf099e459a508ca110e5d56d6319862f2b67123489b55b1856e0d8418f55738e2655caad7c847107a456aad6c83d108d56ae332888eab53199c1f855a7896214f2ad2c33d0e61568e13f8696ab432f9c2b18bfcab3f191c566559d97fe157c60346a58d961a94630559b8d964ce2accc4930b6532ceacc8cb30ac632f2accc55f0ace32c2575c64515d54d0e3659342ab2f1b1418f5595a42a45e2ac9c56f096a13649bf95918756013c1f3558fa26218c22d7c33d2b1e16bc2d2837d1382220aac7c33d21ee548444985a721fa)) (q (ReplayFast.packedGroup 6 0x13e4b6882d90da65bec4eb83ad26024dfc9c6804f02a20564a0e83d906064c3c2eb858d0bc232cc58a932f04663c8633f865e875b0eb45574b958a3214545274b5faaea595c5f84aaf88ba2abc60c850518192abe4ce82d916be570c22e499dada2267222ec45d0da62abc4959624969f1f8452f4ad59c1a51ec6e4492b865a275a22ec92b25ca0ef460c892b2d025bec12c82d9155e24ac36989d7065a178430187031136203444a86cb07b20f841ff8ad517de19a460b8be1177e1c5422e887495ab0c0c0348b4e92575bec16c8aaf075a1b4c4eb832d1256178459d8c15177a2b3c5e786e106725ac43f590fd0e5e45fc33585790cbe4c3c112812b15a924ae2f0860305b22abc36989d7065a1b648bc889f0fe624acb7d96d1075a4c042f083e1268a5a1c922844b0cbe19ac33f8b950fc2129c2bc80b902764c3a22ec41b07e611741818f20875b1b4c4eb832d0bc20eb43024b958cd619fc3f0934d23612e4e11e837a956f2cc42b48b2e955f0b64b7d8ab72da22abca9192d307c20f642ef86792c4a438cb1b93709693159c6064ab7adf6178455b8b490c0d2ade55796fb2da20ef41f0899d2982306455b84b526021784a9186d30c0a4c9cb04931b0dae30345f786cb0cd2159c99c8715177d2ade5ca8b7b156e2e2c5c98b710e06226c40690eca9835bec1f085e12dbe1812a0fc3d9096e137a557d6fb155e4b4ca4885df07c24914871c6790cbd32ce00f805f2dea07b4b524aaf955e0b64b68899d16bf2f3c6058bbd06725ac43f590fd0e612abe55785e10c0e5bec5a4d6d116912abeb6896fb133a2abc1f085e10c0a491432f866b0fc242ac19c8581176d2abe1de82d92da25bec557935f112a225c365871116be11049b8866b0fc215e4b448cb3109e19a45e14b5f9792206c5e18bc10ace507a557c5e1155e181c5a4c99d21c60eb6b6493c907592abe557935f113620342f083bd07c22d7c30292452dbe197c33587e1215615e4a608339169158de03f8237057a2c54b6684d52d4d2d7e5ac8b5716be43b45ae56258bc2524433c96870cbe441cac7506b844a5aba803c07b00fa0c92696c3392bb9281650296251a5928162b29636936b41ac5029006933b1b4c9b9492b936a0c544ce892aad9b01fcb6656a18b3a356c55cc19706412ade55c864b16e12abe55b96a1155d5bf619c830aadf71784940916eadf315942de49b9860626e2b7bc04300d15bd604f80af05595bce19b8baaad032f84325863f164504fe09f9680ade3167c2ab56d3816e5b4ab77c27d0506197ab76c5e1292219e49e4865eadd709f411c56e983f63302b73c04500d158160509604a2df17848b756e5a0ea3c741219014a2df1814b67916eadc70a5411156e181661d2ab6fd2452d915b769a296dbad925b6692296d78bc25b3ab69c0a505590b66369833113ae0cc4369930b05b14ade8fa83b9806e4ada16cc3310da60b6439243adad0e0eb41dc56bdadae4d12b04c6c503a2582216cc2d903665af4b6843ad8cfa53e49b842d986621b4cb6982a721c20e642f082ff05b20b441d686c8adaf17849409686adab063c8d156d3a68a4c9c9e19345264e5b4c2b8833104b2058c8d1818f07324f24b64532780524c9ab69c3312da20a9c870839906960bfab68c5e10ae24d14b6492452d9f014430156cd875600bab65c3ab2d8b53e42274dd3ad8a374ab64c5e10cbe198c33e83b98772113ab63c2a704c95b166f896c3823e3852b60c2ff21c15afe1f285e30c095af615390acad770cc4a2f56b9876e113aaeac5772ba95ade2f09606a1c712d4aea4d3f8b0e160469f492b9256438caee89b4ad6b055c39256af8cd6197a287c28b041d096612c850f2d5e01240f685e50c0504de09b8167030e03e2632cca3066e3192b59c33906f95ac659d95dd159d5a1e2f093710cc6073cb4342598da60ccc4eb808b0a1e096430456af8a1e1822b56d091216a1cac85c56ab82761552b54c1052d4f04f406556a5862a26e448156a3987630fc2888c44955f2adc55756a18c822db212cc25921594fbe36c93ef26bd30de37b922d0d9130a66148c36ad3f4e5c266518f86723072570c0cd0d392b5619c95dd231e0c32569cae115a62b524dcc9b91c3d570e28295c2ad1312d4b444cb999720ce4647569985e24eae07986c89723028c05083708a1f012c28793ab2d312ade55b864b17215a762078e62ad33143c728869c972318fc55a4ab79722190c55b56878cc619fc11c516f8bc2198c9228604969f2dc48b78b9296932d245a98b4f21da2d2ab42c6cb2bb64ce2916c2b9245958b602f80af2d093946025922e937326e47285607ad0e197a916c2bb005d43e624084a88a1f143c12c808b06661b4c4eb90ada15a1a72570c33d067e2b82871c3151205436e146820ea15b12a42418696a1571b64b034c75ab9e2f623f0c6d90fc130de63a833f186d143e025850ea1430ce48bf922d061926e610b8e328a1f0ccc36986050bc626e2044c3330cf25a1c32c822f045a0d3c2f0823b0a1e180c30293c904aa022434e9089885a3d268b38dd5a242355e37882f89a5f436c30990628113355c30186d313ae0224697820f060652fcb1640898c060c0c04486030da60f6c18189d70a5a399a044d1150862022485583a7084a42826abc6030606355c2128e6a9aaf42b42178e6a9a5f) (q (ReplayFast.packedGroup 6 0x47327d0d19f0421282603e807904be23b24bbc4511bed256e0eb84032c2200b416e821091d301f414280b89183108495d41dd8472077432e474d89860f32375c5c321f10e962f0865e86af19ec34b42cd8cf6197a0e5c56f261103fe2b892aa8163412c162909080a7014c05882c311ce258402e88cd0a0e04347d2942705fd014e05886eb0586239c1668961015e02b402984f906ae0dfc2bc85830af61d0419a88cd021a2304a70895b145e14944ab86cf0aca12b44bb836b127e23a438a82b10f9a222c3eb882f273a523407f80fd074a0c2c184813103961d324bbc2cd015a027cadd81bb120d0d5e46680b1058604341ab48e98e8256ec19a893f05620b2a1abc05d00b60bfc6f240b192722334474857906fe25840588945015a017c00e81a112e243ec44f87f32e4a0df2058c8e9015a02c42cc88e712720b3402f805d06ae0bd435d899091d3239c4749405127123a647488cd12c202b404f81bb00ba016c4a281a11bb60684030805b09de3842474c8cd11ce2584056809f00b624e4a02947f1289239e166896100be017447384f914121beca08889321fa25dc39883350a5a1b542bb88e912720bd415b893f0672455c4a248e992c202c4056859f11ce28244bb84f92822224c87e8fa111d13fd619a97049f432824161923e9ef71fec1e748e980be160447487309ef3179c9a44a2f803a00442928108941325844b88977139716041bf49978dc6458c39848e791ce25da474d71b2099239e05880ad0b3e5caca4042cd92c20b34473837f0dda141c47448e7859a41a447382cc932b2704b5948e792c2141c47342cd859a50b44e5899706fe282437a8994939b1b0435f814126d20cb499b4995932a2584056809f00ba2732504c2cd285a265c05880ad0b3e0dfc4e58961013e239c0dd81a106063fd24e6c8e703760bf4b1c4997932e50b44b08a2f0dea0b343798a270d7e0bec4ca89610af628242bc80af015a018402f805d139a3e8482282c52e5a4da41b549cd80be017427794951f15265e166942d13961bc44b085810dda265c056809f00ba06ec47481a1021a3de43828f7a939725844e5837f0dda16044e6542dae3a15e44b086bf2e2e24e487b88950fae5cac4bb857b12b650b419a87b6a85b4da42b8893f0aaa0ac4a16572d80c201747ce84ef21195cae2c08960ae2f1bd4b8b57298ace21d2b93c0c7070112ce07084b309e95c76166971d0e4e02b437d80b100b6167cb9382fd1cd15c9eb8e80ad059a1bec02f801d29e25c9619a950cae3b5c7437a8976ae3b2584166809f015a06ec46686fb05fa5c72b91c1412e3f0cb4190571d80ba2514b1c8938ae3343bc8d7c4410cb941a628289609f1f124499e496b8cca505230ec71528290b364b08f8f20d25c642bc85050dae45e444d889310e21f2c30e971d0dea24e4379896b0dae0b3416386af066a1d0c335971f0c31187636b86f312d61bd449c857909de46bc282917911261f2c44d88710c3a0cd41a8893f2e430ac4164461d8e8619ac30e971f8c8223ba7c7d0690dea24e4030805f00ba5c74b8f8f8f021a2332b8fc9612e3241a4b8e86f51272141436b917911261f2cb8f86b109da0b32b8fc6d72e32258428290690dea24e48bc88931072456c466571d8dea24e4379896b235f07ec477506992c202c4056806100b6167c4bb85811d1a25844bb85812e3214148d7896112ee160402f80b1015a167c83451af80c2017c8d7896b0c6219ac3f051af8c2a46bab8dc05d058a3e9ab8cc96112e20dfc37697178b0225da474c58111d128be2c08a2eae2b44cc26b55958aca1444aca5713823e3862b88c05f00ba1b1435e82f0ae1f0314094570d85620cdc164570b854e1a5ab84c8952e0f20bca46570580c2017c02e86f729ea1b1417a534186564d02acbd3490462565ab81c49108715c061ed92d2adff065c947942506e9518631490da8f4b06fc3d29460a99309bca644fb382f63ecab38c5712ce144ae0cb912a91bb0cac46e4087817e021a09fc571027d4e362b7938c8efb01543be474780e61d1a45ac615116a0e3aac0c6cd2b014e662d9939922fd5bee2b1884eadeb1bb439e828f29b55b7e0208066ada358bc3e956c981b2480ab62d34f0dfd4d463439350ad7f163c97556b185064f32b57c35b06b202e29c5c1b9073122ce459938aad5315fc44154f7811653dab53c04b009e058a31bc65f220e18dab52c33706f55a2e35f86c101f1006e196807b00fa029c05492db00355a06064808eab97572cad045e38bc60f643015657867222bab1bd6bf0c1155ce2b09572ac4b0ce45d756078d8a1af417755df8c4e1b22abac331036e4c82530c33914c1548e0cb8370aa07577c2b2856919a553d637b86329a070af4681530f8ace5052119c4b50972468a044c0890aee1b4c88582329a0715dcb54802e996717940f48604811308cc19986d301121c92224c0a329e909660c291a281130b6411982592a0615c42ba95230bc2581c9878cb3011211249e4802b1a061a62a91c609229631aca9194451965548e05a944b2d15540e1a78232999b0aec8d14c6598ca3332a60c18902c551ee05180b709521a6a99cc5e50c094c6e017813d2b914c3e2b8960719664f24b6250ed97e613c45fe4cb381124dc2557c58123d1211e423950288bb147468343ad82a21562119caaf08ba) (ReplayFast.packedGroup 6 0x13bc71e41f58ab604bc05480a703ea205c5148a2d135a51ac1b889c9067202a40098025041e24540f98e350432388240bc1f50ab604bc4638613102e18f448c80a9014e0094a358371041e247c47e89111c69205e05480a7004a288451289ab28d60dc44e28339041e38d20fac55b025e231c054801300fa009403d82b7227a07d44b78613102e24dc7bf820f1c35205e31e88f28ab704bc46380a70046004c01293f10ab6184c4c988e5023a24540f9810d043237722adc0a9004a0854053807d00f638bc6fc81330d8a43a471a88eb064e0c1c4cd897f067a26ca099c07f00fa198a097c0a9014e01f403d8905025e04cc36086f721d104ce2f3812f0152009431997870c6604bc48288f90e1224142ad8133144228c450589190c92278cbdd8a1b0afe39a22adc12f120a01fc03d88170ab61afc36186c70c6623e43848974902f2414097894300fe01ec2b685590d7e1b0c363863311f25eec3848a21123219244f14133920a2402097c905118e01fc03e807b12ea23b49fd8de712923dd40978dd91bc237cc6f6853b08ee0e9c223853b060e205c8eb8132933f20141fa494991da4fec6f380ab014e2404980899f1b62167c03e807f1c9201e46da86ef004e004cb29916707d2170c4a48e449b63240498086ef00fe01e4013801300f60c1c6d88dff1286594c8b383e90b8637ec4a4d4831291267e48080ab014e167c98086ef00fe009c009807d00f6594c2b6916707d215642e186c729060c9c4cf412f91da4fec6f3860b00fa01ec2778e031c9e0c1c73688030f0e04ba736c07f1d2a0e9c238802700260fd4202840b07ce3a0a6f3ce6d1bce13bc73b4e6d80fe39c403c8db70dde009c00989432ca65d6c8b383e90b86520c736894988ae273a4a1c0ab014e167a476c07b00fa560ca3588ed12f6250c488c339129123b6009802503e601f403c8db71c86388412088ed00fa01e471080a9013a087472992cf055923b603c807d259e23b2475c8eb121b01f403d83290645231e4d188c6920b1bcc3409446920302ac05385a091f302a4053807d00f60b5487448c7af725ef4488863d0c76029c01189052f76240408e88f91bd604344634901921a029c04e946b1202231c0dd81a11c2124460548013004a5edc48857bd944218f448c57bb804e004c251843d2ef610e2bdcc9150152004c01297b7841e38dc10c81f31c4954be33d952f05995aee2bb96baaf6b17840158231057e4d2495f913d09120514227565586725954b5957b38db6296ab13d62717f15ec62a79128af5f2b2460381e316695eb636a8bf2a437486caa045d1836e1742bd5c2312751471e8e385f8af5309ac10057a7a3ea235abd2c8010fed5e8e2ed93f89e431adc7905205808a481254ccd2b0a3a2a62ae0c0fb0e3e1c84ae04aa7ad621a52550c4a50d392a7e54f8aa1154d5e8637b82f4af3f179c32f41f1846208dc0f856158dd25852bcec67b2eeb1a54bba8696af375844a4e8696af33413c7d482c521295e5e2f3868b0cbd552619b90f306f60894aa4579581160992bc9c3370e2a443abc8c44126455e3e36a978d86664c2abc5c0eb005d5e269be94dea55b005c956578785c20832bc2c28b05aa5102bc1c68b29415e06269852aad63123cb58577f867e1b7c32097210eae484aa71c3c30ad2199432294e2aefb123c24393229573064455c572183f65c824c0c9811c595dee1f5852107cd06a62d681a8aef300b4012801f002e0cb4a6757778daa15bc3925775aaba4b648b957738afe4af28a9c6dd0af6454a41fc6e3107e45fabb8c4ad0dc61cc42c084fb107d56f607081732b795dbe3918260a85b15dca1648158746111440a83cead0300fcb40576d809e1362bb5c33f05620c22871c5e721c544fe12180bf227d5da6023922eaecf15dc26f57658cf24c8a665c7210e3e059a639d08d0c26410261acccb18e60cfc61a57638dd207ecb86576188fe1002904d0f3066e482283cd761203a41e410b904eaec35d8410e821920795d86806821b1ffd5d7e1e284d6aebb27044d3575b8a46459abacd2b32eaf006403348b59d763ac475e8479037e0e8420488b4964f078c60841e7974a078c5934035806a090c0f38086aeab378c0918e58aea7084c10782dd233d27d62b989f4ae9f1784ba7575181ca04c2ba7d6ef24e15d361988168ae97076c11c5749890e5112ba3c3a70a76111aba2c3af07cd45560ed9154ae870e1439243fb88420feab9ec0152e790c2e158830aae83065408d573f80ea01cc76c573d80560f9ab49c02d00565a4a915c1732e7a48ac088573d823e3adab9dc45b11ae37dcb9cc7ff0ec14c4606a9310ae6f010c30181f2ae675ccc30990230bee42fab9ac3332d1d5cce80085f720a55cc652b858114bd5cbe068818703754ac606292b0ae5b0754142820c81cf039c90c811cae5752b402180a322495c9610980b302355c760208108ae3703440dd5717890a0ec420157098c22514c3d388510c9d4cae99583f5000e00340fb570588f611bc2d9467788f619dab1cc56d0b161552b08c28d042556ee2348496a9f308240f653318a0a4cc2a4ac573094652caa40c487089d51fe2f3862ea85b43d426c539da9f219f432e534b889a154a92bc32f24ad4cde02896cca47f509c27c887513121fb49a551cd89fe5c249af51638c2a184485250698312))))) (q (q (q (ReplayFast.packedGroup 6 0x26b606a96de934717dc6704949867a463a492cc5719220cdc65d483d80720dfc0eb85c322420cc46ab48379302087410c8e308fe3086c70d45bf8cd20922276d6ef099319fc34b41d7890258142cf4039a9c20dfc34e8695248219f40eb916722421afc49293cd007213b426487230bae44bc2cf80a103221564ac9934504ae0ab2264c6d109921c92276c6d1071a4bd4264d7770ae644ba01cc1d722ce00e4b4780ff225d00e6a7086950cfa490434e81d722ce24949e691210de21b5c35e86c10d7e00e433582910af20dfc3688723071a175cb7f912f0b3e06442ac865925020c9c27684c90fda22dc3968c47195e5a9464144ed8e221c5464144c9905e540c4d184ed0992339c67f8cdb0d9e1fc2264c72d0992252445e44ed994e13ec41b44c9983a395c63341d780721a5433c867d0cd61a74148857929c213e40eb92e509da148c2df92ab13361b8c39688bd0fe61324a35883d065a2eba41ed2311781132652785790e5a22e441e88b710c626b44e98ce319c230ec8ac8cdd0b1a498426449ad895a1efc0868b9a93370dfc5f044ed83ae4b9427c80390d2a19f4335869d0af20dfc2cf8597032e0644295856f096a5ddc2ac865906fe266c67c8a8919b633fc2b386650d9a13b438486c1064e320c38a898903420cc4657499b8dc61cb445b88bb10b2266c4d5cbd90ace2f4a4cdc711134616dc4cd8a8303420cc4655499b8e22268c366899b10ea549c332961b1781268e6698cf30cca1b3443a499b8d9a560443a897f8cca2d8a41bcca5195654e465347f18cca21d2276c291071a0fa465744c996ca527c57b43e983421fc42db41d78d2a19f434e94e106fe0fa40eb8191138a49842648d5b133513260eb819107d21a5433e837f135616820ebc4ed29c21a5433e92410d3a0fa49e683bd09f200e433c866b0af20dfc4bf85230b7e075c4d585a1032a065c2648a8514fa2a2453f86e7134513261bf8be109f20a444d688370e122b5436b80fb0e5a22dc41784ad099120de14884f9135a1b4438292f5106e1cb445b88bd105e1fcc2788ca9095a0e043df811f099126b66718cdd0dce12c439687bf117a04343f98c3b28d61bc417a82b7194e48c463c497f86fe25fc2cb48378dc21b946718ced188613c4a3582f5056e20dc656894918fd268e396939709e125fe27694e10d2a19f4920869d07d24f3401c866b0af20dfcbc0897f0caa152c4d184d5138a06544d68ad5149d26b61bf86d125ea0a4417c958517c21b8c5e0872d117a25245d744ed914e1a7201cc69d13da229ca7086950cfa490434e8679258200e44f189ed07d24f341bf89ad09da103c70989b3032e06447398e011392148c26984d5099e165c95585591ba2196408f8e4b07e60c1c1968a6e93931a5433c92c1007226cc0cb89ad09da103c739869d2482278c4f681d71c72184c16280a1174e1a74920946b055a5cd429549b3a4821a5433e869d0cf24b0401c89e313da0fa4a7080b906fe282a4d6c9ad0d2a19e496080391366103c6f749b39bea26b634e86950cf24b0401c89e313da0fa433e924129c20dfc0ca8a0b017113b6a7086950cfa1a7433c92c10072278c4f683e906fe13b473c92d5032e2722276c6950cf24b0401c89ed0d3a278c92084ed058a38fc4d68e6a89db39ac34e86950cf24b0401c89e329c219f492089ed07d24f3474e8e1902e603146b58d6708d60164148837f135a38fc13b84ed1c0a06444e280b924c203346de89b300e2013c3b38dd70ef62232276c27700b201cc3b383f309da13cc8fd8205040e06fc0e287a90445272615489c8941749e44d5859e93db1a5433c92c1007225bc8d949e3a272034c033804513c61044205840f21a9278e4f190d7081243924f1c407081a436201cc03912de3a3a4e4c9c5136601449a283e2938b148c2cf49b387c646a49a243e98026009ca0688c707d126b636881d7099e5d4a4b7c7010d3900e634e87010071229e069806c8e03034c03540398d2a19f434e812f06fe1b4489c8e89082a39ec4b780390b2e168473192f52e6a5b8201cc37f0d3a1a54920867d0cf253849e68e110a6a26ac4538e3727c2075c71284c109aa167c6e7816f032a064401c8deb1bfa039408f8701026126ae34a867d0d3a5384291858d24c2266c4d1c6551325229e1bf86950cfa25bcb4688a6933745bc1f148a79bfa25fc32a86591c8e070c4c984d50b3e373c0cb80e3114e39ba4c9d28107c525fe2ac95b70a5525be2df85710b2d25a62a2974883af4f849a281d7042a005c01683e883af1b443788709041e075c00b92c886ff509c9f8867b2f3a557434a85790b860dfa4a4c7f3246124de36e910c898f12b427f84c6925f43dc8b590f2923f1484905491987b64e3ca04491591d61b14099491180f201f496749018a4251ba097d40d025e23cc323896891fb27b449748f9aeba5312476c0ab014e01fc03d96f0825f04bc05580271346100a475c329200d239636086c50c59231e05580a72602148c2cc4851856e401a40bc6131d21156e03e807b056e44f2097d40d025d0bce42887a683eb3abc2fb8eba8383167c2b68558825f04bc04e8013224904be0fa855b025e231c4b797bd0c1e184c39382c3015201e4009807d004a01ec50f820f03e6386c7178df91b6639040e08241102e38d47d982f3044d205e16b873b1bbe) (ReplayFast.packedGroup 6 0x8646cc46518ca23af4763821b01a201ac93b8405084a3abc6ccc1f52e1101967588ec701a2366475a86511d7a01940359277084a07d43048df88ca33b1c10d864d1d86374476091151d760e84208861304d60344892927700623abc0fa81bf0ca1193676380d1262201ac93b8ec108563abc3268ebc9b333b1c0688d99262201ac760842b1bda3af26cccec300b63b1c09796b11d8a0a0c06886931d8237b475e848d24f6139c754464d8c9a37446cc4065891a034402d807d051202e493d818b1d523b142738ec30856019400c95b2a0130a14759807504fe3ad41468ec900aa099c063846f201144e60b981751d520b9475c511b847a0a72886c2e5023a439607893aaa1b3034c6d650d79d7e5c5c75e50d5870e4a3a803c2910922066474a80dc9fcf11b488d4f7f88de3b027bac1970e7619647b8c1c10b413a5606a8e9181a61a7273bd1111d8139ce0978ec69ce3016c06980b89cdb153c990832d028d393e03a82730ecd392e13582711d6a49947594e4989061cec2e1859e9c8f0ec48884e45a3fa4eda718c3f5276a182c3098ec91d62018c86d4e2f818e101c4128cf89c433aa4a2b8eaa9c3f101c75d8045080a01a270ec6131d8d386e2378ec89c0707347578df300c537e67598eaf1d6a097c11e8df89be707640ea8eb303be02940698eb504be08f46f984251d8e181c0fa8df9843a2aca6f9c02d226d36c689b80a500cd25de1c98eb68c9b0e846d8846b025e19346f685f71d6a031c6c186131d620a346f984891d7e33e49ae89769be7034402d927b01723aa40c5956c9bdf08746d68ded1d69360e6c183f49bdb3adc326805b025e5ac476282831ade0e4c50b81871bcf13bc7544de19d7e21de32c8eb28c9b374476191231d760e846d88ec9033a183c9da8eb5100e49d443b81f50c9a1bec9218eb69ba303441f7849109f2374421a806a9ba301148934dbd818e126a6d8c40d080e36b46cccec322463aea6cac2db1d6d360eab5864e8f7709d43dd4d6b85aa3ada65dc3a707463af475d8cad884a01b247fc0570eda07dc40c800d088d160e03a88fe871f03541c784050ed10e3e13c84790c2a329c1c78582994f086c763438f8c2a11e440291fb07ea00341c74c7f818605dc4c44c6f98de3acca19888498df122c0cb805b1ade0a1c9de831b01a2153475681731d52051c9d8854705ce318cba549898c22086c1358989000a50d24c4c26b00ae4022408cec7033b09bc063846b00b2103c637819d2992086c10e8dad1d6e3ac4757927723b23ab475c817510224ed4003876d0fd24c72408c26f102106760ce821b043a36b475b8eb11d5e49dc8ec8ead06f23ae20cec60f081e09bc235819d07ea2046403888126390676137860f08d606742c1c87d0ce10676003826f018e31bc14e860f081e11ac02c8d6d1ae2216c32786530cce4c743f488110eda2084b18849b0ace06742c18505131131be13787c110224c72632cec7043249d47574c638666022c0b64c618b5a3f9a522ca45151f19a45474b7b8cce19945bd4c358cca290a613c5190a3a34a253ccc3519420cdc6314a71986a0cf419c8c2694d327b45388a7893db27b45344c2998523192619d0f718c1298e619833f18dd29862b896aa904f209c7b884571d81209e22d84511d7d1e5e06191f68677031402a81230b62106424d88251042209c3bd87630f2e475419d949885e30a9c53782f10da61b441538c7f05f6360c5308cad2246531c93b9311239233fc6d88d6b14c6362c6ca85f70432116c5824a61854e1b4463f82fb05e2360c8d28d7d00b613a42738d911b32062c5304c7f8da20a9c18182f10da60a9c6c192751b0e31fc6cb9123262247246d88d6b1b3a36542fb845b17d131fe1788d8300b6329c92482f11b061ad435d8d7d05de13a427381891b223664530c48b19750bc665386d5054e0bc41618c7f2e3a2982612c3a12769298615382f1058636f463f42f185e20a9c53082a90542309400b820f1b6719e434a4a619b660aa41538dd1184a109c5304dd18d260bc435b86b505520a84153862d041e005c6124db383320aa41538dd11b65376624694610c5200b420142f1854e29bc17882a910f636f26e8c71f0da20c0c0358d97241630726dec1990e3e1c848e4816c9b670a9c5374d7988d616c4206849a85e336cc36882a706060bc26b9c01907f90bc665386b50d761b54153823b05e231fc6b98d7d01065c746bc4db38d6a1aec1538db305e2472463f4db38da20a9c1814d6b8da235aa6d8c6d1060635ca6b5c3031b1d359e2288cf91abf208c40984449aaf01441f54cff8da2546a67cc4512b75339e898865c99771b4c39082a924c2498c03c93f6995b1b44a684ca7802a0aa41538c24983b1b4436a8c1d09f614145fc4c1d8da23074bd64ca5891a100a63fc6d105f6357a612d12514dd307627f8c0a9513489424b4a83a7c64f841314a7f87c63692537c6d10606357a531c6d105f63672530c019256528c63808d68945b1bbc514c67928fd28967358a219c66086470f4a1ba93a5cb48714a0ba97e39aa41ec37f0da200e441e911303ad27b65308a629243248470c49e3ac1207ba4e9d3110fe1272606790f8938b086470449b38d8a195c874498186720cf4612483d807220f48b3837f0b86075a41bcdc71bae086c6e247f1930220dc3f888371c39)) (q (ReplayFast.packedGroup 6 0x435a834c06320d21bdc08d506981e603c46b78d958bce1b223fccd9520d118ae311862b0d910246133802901221fe410651b39d82456606a8dac8ff3456476487f91d7a02440318d6f057646cc345868d1c9603cc25e8ea90b4255b28d9c09104ce45ae014820ea2b302441338029041a09ec8d98eb88ff302448ac916b012200ac13d87f91d9146ce6b58090a2b30244133906980520832803ce1f1b593dd61078e4b8c42577a3c7cec50d1f1cec7ba84bd0b410246758826b1d6a018c0118267012202667388dac812300747588e4b1d8209c4759826b1d6a09dc75c82791d92024413380df00c635bc2478ec50d1e02641ba906906e20b0c15d8ead06ee0e1c32b85ad2d320b9c9158ea8813309e476484891d7e123475e83a7091e3b141388eb304ee3ae404c80df060a0c6c755853b287e1e3c40c84468d1f09e43478ec89c9709e476480630906392a7f3c7372b7d39ce39e86bd0cb938860c0817d1c41357e08b8ea8904f11bc2488ebf104e193c1d18d5e92ef05dc7f3467586e61c9c33a485b80c6045a3e4cebd0f92183c76347c99d7a0e8423584050c4b0fd440288250f8d10de75d8ebd074211ac02c807f080a449c03184870c4a3b2421b8ead2e06016c0698e7124be498c1408eb11d663ae430a8175133e393a21bc49100c6045406b84370b8a25dc0dd4625890e124403182831ce210e224ed127093a35e475e449d880a12743e38ec4893b0ec420285b109f212446b7843f1b7a11bc7648655223212742a58eaf194a18940e997368c9f449c2488ebf104e11a424a449d9b5a3b1c10e812f03be101403084251d7607d424e8eb9200e4b5224ec5b1224e124445187c50f92216c415864f093a182cb8b88269c07123403182831ce639c26f6c28324051da613a82288ca3035403545c99d8e4ae41d883a91d7617247608827082a29ea2e4d2b901aa5d5a0b7c06304ce09bc7388eb480cb1c0475a40639b5a018c2028ded1d7a02d405085c880c71da476080631bda3af42348ebf076211bc76486791949018e0318eb90326065c7548ec50ca236b46f691d51d79018e3b48ec1224e380c6d6915900ca3ab40318eb100ae05bc13b91b31d5206547f38ec4a367018c75880570ed23b04893915902de09dc3b391fb1bda3af41628207001247543be918f82463b0a8accded1d7a02d403b80731d7e3aac1d8818d03223aa476284e7226e10ac7615127818a1f7a701c60b1bda3af43b48ec11b5a04547568e03084a10ac75d8ec30b6237b475e97170ed23b0475f88270746357c24a4e039bda3af405a84009bdb36b470187691d8237b4754818d1d5601cc0b780631d62015c0c38ead018a064c75c8277032a3b142028fe69bdb1da4760846b00c63ac402b816f09d23b0c0328ead018a13bc762819703223ae4755827700e61d9c4028dad1c0610142188ec725323aea032c06300ca36b23b4c7691d6a36b43808dad086610a47618ebd09ca37b23b4cec71b5a045475680631d6205bc10d826b01861da4202843308523b0c75e8613265611dc6f6476980c63ac4763821b1b5a028488a80670ed23aec0fa80190c122bec20591111d79380e050806a9bdf109cbb04d8381861f7e75681151b59018e8c78dad224e3b248ac80a11d8e1f7c75e860f1b06018a3efd1b3224e3aa402a80b31c06083c19d86f70c463ad475b8ec904de045475680c3058645640b78d6f05aa0b4c75c86c906f2228c3e087df26520d1c75f872b1d8a152c88c4063a3660b0c08a8ead224e3b24754806306763ad40618def22d735ac75c40638142018a893d159014202cc8b5820f224e51843058ebd1b5a360e7638ea9022a44940358ead0086011420281231d7607d4761931107423b042358d82a2d702848b551d5816a028421585c98b92019a8d9c0a1016651728acd1591d52463e05080b31b5a449400b8d95041945668c791591b59463e05080b3041a45ae00b864ca2b34564050820902163b1c19d8eb5043a4a747575159814202cc031820ea24f02cc10780a1224e36b476391252382010caf281f51471449ea308ebd1d86449c6f6cec5032a37b2893d46109ca3af288bc57309bd436623c846f08ea3af47608ebf1c63109c8984def82de09ec23c84ef1d8a064475593bb00e61df26ccc2c30419238624f925e8c9b44946d6402583aa3acc0168025003e09d4764864d25aa3b142778ebd0ff318a4652464d84d2436475a45d5890e3b1219dc0d304fe083c89286f71d52045475691391d8e00c4021804503ea579475b82d51d72193475d8ec71d82105408a8ead018a0154069827f00d60cec2158ebd08d60e847188803100a1fe472783cf1d66516c413433b9d823ab4763812f00be3b0c21a85b1024618a41fc8aa311c23b2405c85d508de064419d8eaa8c9b034c9888ec300d610a42748ebc888b035c93d42dd88d20e8c22241159b320b7475e80650c9a3b0c75b9127002a04546f6c4e91d5136666f68ea905ba3af476392771d5e37bc760931109d23b0a16ec0651d8e03446cc8eb724ee01ac757842b043a3ad4a63839305ba459c1814d999b3237b60328d9523493666763806500b603446cc8ec5031604bc24580b9051a497c03584290d3537462149757222d3666754864d0ca3139c76140659d623b1c06880651d92194475a927500d644947578405008a) (q (ReplayFast.packedGroup 6 0x3b1475a800d037e071493883f50f523b0420782228b93044475e80f31d52007401180630176449c05c8ec1090255b2113c029044e17246c188d91d6917262e4861f050a0a2c75984451d71187e113916a8b93044475e801d0046018c233847908d63b24760828d093b456405c42278052089c1458d6b0419089e1138ec6888b03cc754807302f2037c048805523a1089e75c812b02223af4079801d0046018c222828d044e0b7e233846b236602e2113c0f3022204ac222828d05be18843058ea902f201cc75e8055012200ac00a801d004600a40318d6f241a1db43f38809044e13bc762848f017246cc20783f5074e3afc24e87270b4212f461b820c893b3ecc43b4445ad16239431686c301f1060607a80f70c5504466d681810c16044416180f31d5200a408a8ead02e6111475c82c51d621274106842920123b02222c49d01e63aa408a8ead02e611140c0801d0046018c1fc84291d2a3b0476380b9224e0a3c140828b1d923ad44c48eb0893b00ac00a8db0888b12742228eb8893b36b404b81810c16044416180f31d5200ac01482c51d6208348048e76888b36b4233802b003a008c0318e9501720a3c76491111efd0b9e0798ea9003a008c03182e6830300ac0c0840285cf4b6406d8eb924be0b14758418181e63aa42458ec50056139c1ff8ec3085636b2088c0f31d520154048802b0222119c245848508fe3b1475f8ec1030201dc893876d1056139c76182e707fe10142118cf91d750b9e08880a5002a0fe40338dac822300ac088913683ff04542e481231d5904466d681110efe20ac2028115085210942158ead1d823aec76185b10c9e127475a81ff1c06386a088c0f31d52044414fc1730fbd04460798ea901be04446d681150856463c75641ff81e63aa402a809100560a7c13f828104fa3ac475c8eb302fe01d40ff8767224e3b0489b84291b590a7e01180630131089e0148d9883ff47ec951943883e31e343f387b90f1247ec0e182c5044e07fc14a928a81e703cc0bdc01501461932096cd830c2a45dc7578811071e3b02079c01d0046018c0f880b9025a3b240798ead01b21114aa98eb481e705ec75e812d1d92008c00e806303e202e401580f308de3b0425292b281e703bc755817102f63af40798ebf053e182cb8b429f8ff23ac402b80ef1d5601cc0488023003a018c0f880b901764834440812d0ce23b220bdc12d1d924764011801d00c607c405c80bb02f63ae43fc8eb101de3aac048861508f24892079c12d1d924764011801d00c607c405c80bb02f63ae43fc8eb101de3aac048847501e63af430a922481e70a7c0f880f301e200ac6b784030de6365214fc29f1d7a04b4764847508824764011801d00c607c405c80bb02f63ae43fc8eb101de3aac079809101be00ac201860b24063dc4762429f825a3b243fc8eb10c2a48aa096d1d90046007403181f1017202ec0bd8eb90ff23ac402b80ef1d5601cc07980f1012200ac6b7873724863afc30f829f20d21b2432b89b31d660b0c0e192670f3e47ec8f788130ece08ac09690d6853f1cdc0f88d6f00c603bc07880f302f63ae49218ebf23b2008c00e80b901763aac04880df05ce1ed41ba8373060a0ddc8ae8eb5053e1f0c3c3943f0f1d187e6b7806301de03c4079817b1d72490c75f860b0c3e48ac75e52438caa19643da86c8a4574764011801d00c607c405c80bb02f63ae43fc8eb101de3aac0488471244b48940b887dea44b01cc10282c32505480e02b807302fa081404d82c323ae0dd4182943e8e6f008c00e806303e202e405d817b1d721fe4758805701de3aac03980f301e202440158d6f0e6e1cec3648ec502fa195475f84730a761db440c90d78bce435a8ecc02303e21fe475888ffa3aa3b1a3dac73705ce43a20f8c0a502f63ae46d692e91d6d0706233848d091e122475e8ec52e8e3afa0bdc7f91d62015c0778eab00e602440bd81f105be0704233848d091e12243b68ebd1d8a3afc40c9746838307c416f80ef1d5605ec3fc8eb100e603cc07880910046018c6b787b50c16187c75e8ec723aa476475981c10cb23b1475f84770a7623fa8ecc09103860c1c442879f23de08aa8eac0630436026475a41c18cae196434586c90382480a3dac023003a018c05c81f105be03bc75587f91d6200ac83487b523aa3afa3dac02b03e247646528ebd05be03bc7558073012205ec3fc8eb100ae03c40798023003a018c05c90690eda20641d3805700c635bc223853524061b2432b87b4a4071cd42d051d983e20b7c0778eab00e602440bd87f91d62015c0158023003a018c05c90690eda206476291d91d7e14ec86bc447074e435a8ecceab23ab015c32c87b58f6a3aca834d0691d8a11dc86bcca51d7941a60318ca51d7a11ac76084a70cf6167a16fc01d0046018c05d91270172120c76041f181de3aac0bd87f91d62024406f801d0046018c76481f10176449c05c8ec108fe120475e8ec50c2a1cac16f887f0ced0b7e8938ec109023b1423e8ebf0a76475c09841f19d9241a40778eab00e602440bd87f91d62015c86b920d110207c476282df0c223b1a16fc72b012219da0f8d0d700564b0c75e8eb72e821fe4758861500ae03bc7558073012205ec90691c501e603c400a8d6f05860b7ca1c8207040a1b2475981bf194e3abc75a85e103e24f2286bc47908ea) (ReplayFast.packedGroup 6 0x5be76380651d8244540fa80df01aa04bc03188e11bf1037e03286511d81019604b8ebd1d8e067475a870100ca3b0c04b8ebd1d8e067475a840f224e045475684311d7604d43e488051d8a209421b80de80cb01944b680971d7a3b1c207912708f2016409781151d5a35e4412882b100a0fd41d384e509d23afc7628ea90356121c0b7876c80cb025c75e8ec7033a3ad4069840f224e11e4335812f022a3ab4031863124be01940fb8ebb08623b0c6bc8825100a0fd41d384e50baa3afa0fbc0971d7a19ac31880651d8e04bc031819d1d6a034c92f840f224e045475681350f9220147628825090e037e67c8ebe80cb3b1c0ce8064812f19ac04b847f0d29025e763812f00b6024404b80df1d6a086c10e8eb11d5e010c0e6802f07520ed4b9b40df812e3b1c097806301a6497c6328eb0812f3b1c0978063012e3ac406f8eb501a6497a06fd55301aa10a403540979d8e04bc0b781151d5a025c762817701be3ae40fb8eb51b06081445141f7812e3b1406f8eb90e563b1c097816f00b6018c06992631d6622143d387e90ced037e23d8ec7025e0454756806318fe3ad41408e70812f3b1c097816f022a3ab406f809702ea05c475c8c6f1d55037e763812f02de037c75a8d83040a07dc754898908de43647608ec3085207fa102c0571d8e04bc02d80910f8a1f048fd93290402514c75f81bd1d5e0ec4021802e81bf3b1c097816f00b6018c06992631ce23acc1408eb9040a0b1406f4205910a1e8c3f2879f1026034c0488063044e08ac3f18205069108ae442879f23de070c19c822a844f024403187a1068a08167558305234614d42a78ebf08ea32ec22341f7822a3ab404888a31d72470c75b41c584d611ac20786131b7a209440291fb2589070624482831ce106ae756806302ee05c47628eab090e39b42a7859882f7045475680910b5a493c762413588d6101c94b412d822a3ab4235848f1d8a387c2d68dbc82233af4758826b224e119c4088ec9091e3b148038e211c3a4caa06fc0df1d5103ce2348d6681bf024442d409981b637b2048c02b02223af404c8eab0122119c23b84711d8a071475f409183563ac409a8ec502223af40798ea900c613a47618091224e360c0968ec11d6a02dc2e182e7050609f42cc8ec91d661854a1c947d05bd02460798ea9053e06ac75881111d7a081475c809105020a1c1478eb51d663b2403a81c30c2a329ca2c40918122037c0e08ec8812303cc75481ab1d6205ec75b82c3040a3ae40888ebd026a3b1402a809100c61db43f48e1d03ee329c75a90d5070e19d476441f783563ac404c8eab01e63aa402a80910052160c0fb8eb3037e0c6c9d693af1d5e4f2411d8377237a3ad20bdc1111d7a06ac758813502f63b12102c1111d7a03cc75481ab1d6204d476282c502f705ec1138ec901be123c70e809103563ac401188ff0409089e0bd81ab1d62044475e80f31d520154048861503821d9c10291fb194e081c75a81bf1d5e49d46d641c182223af40d58eb10c2a19ac09a8ec501323aac00e802300c601d403b896d1d663afc243854f017249e432d9510835704d476281c1050a3acc03a809104fe3ad46c180f31d5201541458eb902fe1db440c82df0ec61e4490687e7016e018c1138ead06f205fc2cc85a10b461c9c0d5810d068d0b7e04c8eab02223af429a854f11423afa113c1c1050a3acc03a809104fe3ad46c180f31d5201541458eb902fe1db440c80b7026a3b1404c8eab02223af42748ec30b8a089c8948ebf0a6a22820e0c1c106763b2416f8dac8677026475580f701ea00a46b78f7485bf044475e80f300520834763833b033a3ad2113c4872f6107c624381c58a9e113a0e0c1351d8a007401180631d82120424e412d803a008c03180bb224e02e42408ec081bf01d403b8de08133037c0968ec90046018c1418099025a3b240798ea90222070475e40df825a3b240798ea902223af406f81c1891e55b209ac1111d7a03cc6f340df82223af40798ea900c604ac0968ec91d6a037c09a82c3044e3ac41628eb91d6e55b4011801d0056005439d928f06ea0e0c15e868f064904d675a81351d7204b476480f31d52044475e806309de13a47628ec31c921a7209ac0df1b0604b476480f31d5205e403981111d7a0154048801d0046018c09a8765241a111440987e709de13a47598ec51d86070405c86591d7e0e9c223853524f2166439385c5068e0de4756413582223af400e802300c60b7a06fcd83025a3b241138eb101e63aa40bc81111d7a024406f8063016e0a3c1448eb91d660c1c0f88445026a11dc29a8ec50d221682096c2271d6203cc754817900e6044475e8479025a071405b81111d7a089c75880f31d5205e406f806304fa0a047598eb9060e0b1427784e9113213cc7628ec30f3e449c3c38ec1254a04d20e2c5c902223af423c82271d6203cc754817900e60714096ceb5025a36b20e2c0f31d52089c75884f31d6e0b1475c81111d7a11e40bc809100e601549068881038a1854031841c89e7044475e847901e63aa40bc809100e601543b68809241a47141138eb10c2a08141038ca7001a06fc75a83f51d5e101488e8dac838b044475e8479044e3ac430a80f302563aa40bc807300aa024400e802300c635b46b882c3057603e425585c9241a1db410291c5101213bc2798ca7040e)))) (q (q (ReplayFast.packedGroup 6 0x238639d8197051e123c96a93bd00f64b6cba689f90ae2480245ac12525510ae636282bb057257ca413c82710b62c12451c081047e26d2450d305226d22665ed887797a621ce1e48bd490b74f7c41383c315f5209ea3193de903311ac45548118cf652820b7c24d02dd202619b833f195d201e23e844e8ff3114422a91e88ee3049495887712551011e0b4804702cd1f8e026804902d51f7e42786a70bf11f2619797768f8715fc97847c18cd219945c247b9891251123dacd3f1aa11ea60a0890727ae5d323d3c58d14c11e8e28893428f43381c70582171c1117ee18d854c8497092c2fd479f8b2e065c3e9426384620cac131478fadae4d123bfc77f0f1e381c71585ad1c4d1e3e4e282191c7a16b471c477f9d3a38642d68ea48ea32ffc5638b33293e300239bd76521c64464a2d46918cf23de2347c2a70d3919de33f92d08ceb0f2426b464f8d4e4412326c33302cd049e38181270f022272313d5651531025e04b8f1b1de608f478846258b0234f22c1c583154a13ec54d461f8322584a2eac2b7199917267338de5024237222c1c50509fe2a52279ca8b151a1444549449da1b6197a23ac33126d9111e1538394888b1bc4a2b82ee886f4dc4ba2865c80cb017c032441d84e2160a1cfc8f51c190e3e35e9366853f12c4b20422bab9a08ac35f86c10de60a7c1138bfd0b0e12c4196935f2b424daa14fcbb7053e08ac1748a5687071dcc0814227865a089a1a3c237135e4b9219dd72d223218c2176c2cb09ce220a174c33f0562043428693ee85cf0cf4aee42df89fe09d214fc6f717450a16047816284eb12b41e48569098908ae3798c0c844f4da4b388ab92ba5081688a92750d3907fe0cb859e83ef08c433141c5865a06ae36a930a833b1c4c36795fa82f71b1435e82ec825b0a3c9e74115a2ae0ab2088c0c30339037e4f68a69067a0cfc53540bb86620e6204bc09720da09048094097848608fc8054091831e5302032c1cd1c89018e2029130800f001c6d64025a33e083a003c06300b63b1c09780651d92044400380251d6a0a0c34180b8804b025c75e809100c6009476093111d8613a46af4025800e044430580971d7a01947648ec7025e016c031846b081e037c14680b9091204b475f8825074e267a003c1110c16025c75e80651d923b1c097805b012235bc05180d301aa3ad4760846b081e06ac7588627000e08747578eb7008652b40e682d3005e392c722839f076e3aec1fa8ebf100a38ba003c11100ca3b240d58eb10c4e188476380d31d6a035476080971d7a103c23581151d5a018c6b780071d5205ec6de88290ea2228c8868eb8800f06ac7588ec701a63ad406a8ec1012e3af4207846b017604443058059022a3ab402d809102e607146de882510522084402875107ea04d44518007074e3aec75c87631d7e011401296cc838b04440328ec901aa3b040698eb50176029430580971d7a3b1c08a8ead00c635c42d185ad1d8a071413692911d7107160b9840f08d601640e288010ec6001c1fa41c5881e11ac3e0882110e60a7424b86530cd24c3a0d5c0971d7a3b1c06a8ec1081e11ac0698eb50176029405181110c1604bc08a8ead23aa09ac0fb81c48223025c75e8ec7025e045475681ab1d62184c08880a3014a02ec06980d523aa3ad476081c504d611ac20781f782f651b49954111812e3af476381ab1d62184c0328ec9025e0454756805b00c6037c75a80990506070476080b91d7e11ac207848f074e189476240df9d62025c0328ec91d8e04bc02d80630436037c05c848302223b0206fcec70436025c75e861300ca3b2408a8ead05120a3c7598eb901be22120fac045224906ae0328ec9022a3ab4146961127c6436c9ee91391d66005c757912500ea025c75e80591d8e02ec06980d51d6a3b04134823d043a11ac8dd416f8086491204bce9500ca3b247018eb5091a3b1c09781151d5a016c03180b904ce0a34144828f1d623acc75c821b0386025c305820101bf47ec3e288a2812f045475680651d920a3c75c817505123acc03a8e031d6a3b1c1468eb10436015c1338d83012e3b0445187c10ec611a475f83b119490196763812f00b60244032860b0c22183c7588ebd012e3b04893846f02de3abc02181cd27ba00bc051839f07520ec406f8ebb1d7e10146b3416f9d8e01943078ebd0c223ac4305816f014637cc107416f9d8e0194305860f1d7a025c760846f224e184475893e31d6609d409781151d5a018c06f8405084a10ac75d8ec30b62126c4138829090a1d4492f8eb5043a446a06fc067276635ca04bc0d51ba10196763809700ca3b0488a93111d8605bc75880df1d5e086445a40df80ca3b0404b8ebd08f23b1c88a8ebb08160e841fa8807238a037c0b78eb101aa016c031838f1d6a06ac7598c65110906ae24f926282df05bc4b680df012e3af423c8ec700ca3b0488a8ebb08160e841fa880901aa016409781151d5a018c9f18eb304ea06ac89c876d1b06238475a41aba7c63acc763949d28ee3ad412f8eaf043a08f455a416f812e3af423c8ec700ca3b0488a8ebb08160e841fa880500b219ac09781151d5a016c04880630c6205bc02181cd005e17a431682e90dee3aa48da972d236e05cc75a8eb31d72360c727416f8cd6025c31880df00ca3b0488a80d500b6018caf2816f093e23a20cec26f0ecd) (ReplayFast.packedGroup 6 0x20e7b78f371ff2020c7dc423d847a3bb290fc45b006e101c1d081352f4a0f3a8dbd1b702693b7e03880771dbd48762a584872d71230e03a807100ee3c2a2c1c8c30b050f46261803b07a148563649203897a12ec01751eb808607cc2ef97369eeb1b0c7ba42058086449405193dd040a07348f586212e6d47ae901972b0086449405191eb27b9480e021912501464f7410281cd0c465cda8f5c1cd28ce07ca899c033024a44ca24dc46f093547662eb818b0b9d475690584a32cd947460fb84892691473e02481f2a38b129c34c4ca38e221c5465151c3838609c411451bd8bde08bc32f51bb86560516118826081f3051425e80f8a36f1de498b51b380fa52f224bc405092d467e66b8d0b078e34628c8c5871819463e2c38d4ca2ef0d448b5c329063d43fe87b90ff2a31459680b82192085458e02d80412f154586568915983c62cf289fc04507d544e685e9163209d22262aa86c30cbd08fe11f8888a267038c9344fb39f66058a894c16302da15c4b6a4fb3a8aa051a784c07500e23c224d7cfb3196626ba893c2310749092e333829503c6092a5c6c6c10d8a18ba5bccb791a3619a45c64b798cce19945bc511b8cce199459746e7aefa166230bc63b0bb65d7a20dc63b07e61b9c430886910da203c30b9555083544363358ec2a20b19ec39e50d98dc215fc8bf50d78e261c545da47d5866e1f5478d4c839292320a432c6450cca219286ac6db0c821bfa836c339200d41a62bf8d46a0c34afc1d290138912113a6dfc1231b7d402e1478370a00f0df491092129f673ecc3014aeba00e2baa804c22521c5401e323864b19552bae5758aee9f674d5c0f586089f0332ccaf94f7fade62efa7bac0f923d53dc67d48f810bee3e7a78dc33706153bce87e93d29d931b3c5e2445d8a3211726b5cd6b26bd09de7ae8feb023e3e72139c27704e640ea2dac3150b693b1e168836c9d8b0bec5054d47867253c2398c33f0e6134fe69f8d469b6319946d84d8381b2360a713c1831c4d38360d08e0c9af303146bc4ec38dc655a2760c3312b713abe0c592f69c2f05f470b49c9866253da1c2ceaf0fa50b7622882dc86270e1418945c18b8227220e0c07f03813afe153921e91d3017c4744ebd8e4e51a200dc02700353aee37d9468935b10cc4d64eb980e25cfa0a3c18d028d3ade24396a09d6b0cb498d4eb38d964d1a758c6652c1d3abe911962e9d5b15dca964eab82425b0a00dc01300353aa619796c69d2b29f4b3c4e778ae2552a58dc645163539b61d483b309bd33c6678858119d1393e32e8663091a52ea724c1ef03e6073cbb74e4588424aba30fc54f0c3d38f602691909c7301540bf920c9c5f0cb419996ea9c57012c1d583e69c4f09ec9284e21831e4ef23aec0bf0eb930962058c249c3f1afca39476b83061cac3b54e1d820e04148f5428b8516084a110c5db0c7213fc1104313862648d270dc56707921444bc448658d96213c9a188650d42500a4e2c51b138a215442b8863112e545ca0147f9911e55cc42587f90a793836b5992211519382e25586c32bce1312703d5010e05380e2c09398824f04340934df98dd25c826f9c20f27c24ce26f6c3fb0c612a861558aa090bb043442e4d6fa42a5042263c2a711fe5b1a259c6ef2a0e5194a48828d295908866b7948c834b19040fd8220820312b436e85110aca45e4aca889511262274417883910b2131ca4684f5096616cc01d8173023e0404062877303491a9e9a186fd0d4e50a26f3c43f254e10f242ec33f0562265a26ec3dd09b9144e0d0851310b9378636688ae9ba30ac48ba49c18dc60ce491889c122fd37262ba8331274211d26dec57522c914fe25794010a7e03ecb0e4db18ad255c26d6c6cb29c917462ba85d09b331454af14d958bb658526c1c483025935ce28696629ae31b3431d85db0cca44ccbaf4d6faa2617e26b6c6d5272935ae91096b2875b4dfc25a95930759185e2ed863b0c2d359e32181fb20c1357e28a94e2873716442c7915d0e764d440dc839a9a7b562c9504447865e111a67cc217227d22ce0bb81751165164e2c992ea999b1a2c9914aa78d9a1b3c67042c181e20b0254ac52d094614ba53ec5090a1a13fc53e4a81954e1a72281c5031502337c2858a94997701d48e74caf81ae06ea653c5750bad0c1e81d8307208131fe2ed867498df1b7c632c6cb24392ad638a82b111152a962358496953300dc1e6973901092a2e2ec86a12826197a094c0550251169e19c94d526be53c444f85a715152a3628e935e95171fccb59417b82f618ba535c505282129a627d827493db0ce439849b38aee05b40b1832d046526268ae80ba91ff07bc92681f291c3495433145a1891e0a3c0cb873b11fe262403d89b3066205b407485a111c227b436a915d14d24cbcb8e80dc94d3123c147873b11fe065c4c489b3066205b42d088e113da01ecb21915d0da61b4436a80e9240205041ba82d518d65c749e180dd094a1fc42998cf7104e36824f6c8ff22ae26ca4e2c5672b3116864d9828f032e1cec47f8989066205b439d8197051e123c4e2946b0b41271639d8197091e27142cf45a18b4205041ba49c591fe0044074873b066a15e44e2891f0211271618a89e113ca235428694f093670a3c0cb873b11fe26242478371028216824cfc173034d26260b4974d22c123fe2b8857528e1)) (q (ReplayFast.packedGroup 6 0x88231acceb0cf6204431a86f30bce508cbb287d3290244641ac87a3805a55f231accfd19f6260c33d8cfd1022310436f8ce10c6a158c0ed883119e61e8c3348b6b267a12448a9483199f620446208ce10cf618d467e8afb2f360d5c34a81fb1252363446f906488ab2a9c0ed845519d6337467786650ad2213c41882de88ab1154332856310ae2a9c0ed89d519ca1c743ee89dd19c6508cbb287d321c615e42208335044a0184358830893bb076c90d49d588aa0f2433d86650ac62a9c0ed86950922272c22091be9397004433d869506ae4fc4739865d25b21af499d445590ae2a9c6708cab19fa18d422a890519f511562b1897108aa260e3208afa8c6b13fc67e44558cf612bc2b19421112a1f5c417884509e2115429e85790e7a1af437a82cd0c6a31024b8c67b13ba0d5c34a829112c25e4c620496180221bd4a2192d90e79215e63e8c8118f631e41e4866510ae55ca4a2cdb12a1124164829119199924fe35f96b9243a4baa490c74f1126550248dc4910af252c248bd5672ae523561958d528e6b0044196814127fe1134ae441db8e222f8400881db0cf64fc4bba42fd865a27da0edc2fd0bc2076c33d928126e11aae672965119f90bf617e81db19ee0bf40ed852903b60f8c44c8da2875f0044901934b005d0bf635582fd063b15b42c586c30d7a154c32a890285fb1aac46a856d0b1619ec3a182cd12060c44a7d41db86fe1aac0ed937f0a622354355831d0e6a12d42b781db09be01142c5953b05fa358218ec0110d5612d42b781db26fe4c0436a873511aa0c742f0941f057a1b2437a86ed0a62162cb1c945705fa245c6bf431d91aa1aac36a84b50ade076c26f937f26aa0f9c1d583af2d1215642c585310dda593418e92e289b3178416641db8022076c35586ed260212d436a88d527fe041408384d90d92113415e44d9a6021ce20edc6ab096a1cd446a891b2262076c2c596392a76515c17e8d931b3613bc6bf41db8022246c355856f260212d436a88d50a62136402783ab057a0cb40a0948f03b63ab248dc6ab096a59c446a4739802249520edc0112b920c9439c81da922f366cb4484ef2262364a486c68b1ef1240e2c5873c91df19d4a8982748d571c4c33d86ab19d21cd465487190d3e1c5c1ab869506fe0a442488cef0a0a3acc8a887f30af255141bd46ab8d56235435a892a8d572354b2696bf00221c4c39a8ca913aa2354355869f0cf64cecb688af9066a0d841b28ced187a02e40fd91c505920a4497748e38bda520239ac8d506a24cec00888e30e6a163c2c888d506a2243419486c122ee08d405c81b922bd1cd647188d511de1b0435e8735228e23d630f865c91df4cfc46a48e391aa0d443db48d58e2a2eba42bc4ff18f109668c985bc824f09640b640618e26442202fd0e5022d016e28681268023004447740538cca24e2010c33123d9007e2bc91e480230044a70401d8af21742008c053003a128c347857509460074030805f00b60084008801f03da4a4c4b88a2508720e34a2f977a815f15b4392409f8ade4de202ecddf042e377200ec01f0022007402e805f00b6027c05782ad03da1fc2056d75b0a461afca37401d80a60ccc00e82f113ad007602e805f00b6004400f87f1003a4c944e3401d803a01744a280ad013e017c02d896103760684490401d80a6235400e852712e116d6196949a862b14d4227405d862a240c029893f00ba149c48b401d8606007202ec05d062a2514030805b0b6a488ca1389df11c6289c21e8971092225844f781a10a3a159c2de8857112e50422dac05d1396246c02e83150b6a25c44f088d513be143402f80610c6219ac18a894521fe42ac7fa89828b6b02b404f805b12c206ec47a89e111aa16d428e8e1491eb258402e806100b610f424888f5128a238c51389ef0a3a0684546856729e5272e18a928713be28ac4b889ca80bb2794a13891b015e02b44f2942722ce1bc41b98315128a018402f805d139625c446a8983067a04347c68fad0c263ed24f2c93f122d272e4e5896092e3018402d966492af0cdc5c990f2927f48f400e416782ce4f6c0b149398e265bea47ac06100be489a473c5051add23363328e1a8b9719942ed9714803b0074466453f8ac214fa00ec8e7128a007400888f5098204246e589710b96016c02e8011003a13040848ad50332017c49c45cb80ba016c008801d098204242e48ad50b9606640868d7d230e4dcc49f48f592ae2794a70894500ba28bc6b9805d00b623d402f805d127324e417590fb066a4d3a517c52100a527964738970816302c47d2494b8a5e426a473c05f00ba239c70f97112b0a58b488f89e511aa0c544a588e700ba017c70f97112b0a58b488f8a2f0a4e372a4f2c52700a5239e47380af015a287c1b98945143e018402f83151306279419e925f0e121bbc63989de91cf1c3c50f88e6a03f40647ff8615203d49962b994b2a4bf017c02e9798923f15cc48f525183665a0a926c6c7240608dc1925243809e57da6a9d36f26e90c76364831d2e952bfe57f92431aa6192468052438c8618f467e4aff95fe2c7431d8b20a4571b1436086c70c66582c47252258cba198c144974aa4435e6c0fd8e3ea1d718f48754ff98aee13822f2c5e5039a18123abc3372e421d5c86a4fb986c24cea5bfc50509fe2dfa7b7c07b29cd3cdeae7919117f9) (q (ReplayFast.packedGroup 6 0x1d1c5d7935f112643f43988bd8803b003c134801f03b6311c6208c3b2d4630fc9af8565112a007419a95811682495c0cc86d9187e30ec2c09594803b007c7108c46801f09a41988575233a09a45cd8747175e0cfc007810f09f200742e886470af22bdc57a86650ad22242087c6df17aa4d7c44a882f021e191c4b0410f84ea2bd2007cce109fe2becbbf89db13b20cfc15886df0d96076c9af93ef112a224c3e58cd5059215a40fc84ad239a043c44583cb078217740074a73889a1972404c58719e109a65cd8baf003e20243a3826905d229ca134cd9304d11d1e00f8be084d30ba415890f7274e43fc6b593ed112a227c23d87d70fe65dacb7e923104d21d1a710d331187d332e19f90fd23f2332c4414997821a265a665c57919960c2a4ffc57f13fd332e09581ca8e8f030c3a34c83ae5a563a633c1b70175107619f82b10db243fc87b94ed112a224c44f93a702ee1f5c3e587f308f65dac164923101861072615c5691b5925260db89f91996174200ec01d122520264a48c2b12922024633468d8d1a512424293229293320c19b8949188d387e36693f8803f0dfc00f4e1d8cce558a463d2872846231c1c249ab8dda19ec99d955d032e19ec9f8933b06b20a1c35948f58cf64cec3db86c10d7a23d4190401f803e27f44d54e15891622826e8c57726e51b9ea11879f0dcd26ae4d58a4e99f7190467d4ca98cf61a524d5cca9135638526e5cc3f0abe30f2654ce15003e1b544958bdf1b26387436f801f0daa271c87b8baf112a224c3eb883905620b0c00f86d50cf60c746e886bd0cbe0894879830f2cee372c6544e1d803e1b544e3892b17361bd46e84e15803e5e3c4818e149c370cd4a18490392062f6a70ad52503b621d444a90fb17bd374633d831d0d034cec39e868106b1372e258853709e9372685290bb09de3ea26d1c1e317b536866d08da308a6114478f4da3a12e116c7914da19e4a42a422b90989b375b548d18d738b221d02093c12702d5012e2bb937f09b6138425c84b707ce35cc02581269b272f7c6c6c50d149d360ebaa8fe89afb0cdc0d091851ba135ce92183e69adf14145ec4d6180960f9a6a9d20717b9340e376933a9a031644680938b1885340615589831886592a435c6dd18c9007e00f8bd48f63078ca4f829510d61ec4875431186220d6200fc37f003d0046008924c99fb00448d94cf380223dba677c011242933b6008920299d700447ba4cdf802238f24d7c011135d33760088e4e99b300447c04cd780223872667c0111b0533360088e20999700446e4439b80220e6a540c0111501238600888e0868f00441a342b980220ae2655c011285d262600889888cef004433b4c818022476a63ec011266d02660088098825b00440964c37802230da63dc01126ad31e6008974e98ef0044a164c558022533a622c0112d91310e008935097270044b584b6f80223ad25b5c0111a052c5600896cc869b00441a64afd80222c5257cc01126a52a9e008922c857b004415e4a8780224962542c01124f929ee0088eac945f00449df4a2b8022498a513c011277927be00893d093cb004493049e180224d324efc011265d277600892d493ab004496c49cf802249fa4c1c01122b925fe008912c8173004405c402f802200ba4b8c01121e925ae33d823112d524a633d934904621b1435e92e3227a187c39e401f803e2f6c2568bd32a0633dc0ed9578803f007c49486d1125525ae1ac873c9253007c5ed8575065a505c494896b150e29eca9f8a8492d72f6c5ef851917ba18e436d896191c62f4a494c0110aea1bcca11964d0b224cbc2978928928b1ce49a449298022599a490c52b250d007e1bf801e84430a1c99d401f8442007c6708921199e19942c58928924333946678665124124a6a818cdf19ca076ca0a492183b60c74a81941519bd164e33d970a803f088400f8011066215c433d93f10e4a1ad435b859326761cf432e96af0a9e0aac0d98ccb24a25d34bb486988b170cc42b8858b0e49246e3328bd29207199c4bf48998cf61edc39e86bf0d7a1bd42aa93af0599162e0088ed70b161ae435a87a726a5007e110857107c62ebc553831d2a0633dc294801f1132368439283331206199c0ed84ad27d1240e0ed8b6f16c625ac5b4401f8cf633f466a8cab19e625c43348b6b06661c94a0886b51b42227439e8459003d0c7633d858b12060c743db86bf0dea0b349d79638922f4fa4351959a919b15a41e488cd0d421a8ca0c84d691c736c4a6f48578a322512418c4412ec918de2f386368f47089432f422184422f4a359c0112d7e4cbca8a4681850e077449f915484432f541108bdb17ae0f24332891686b34b8c47182cc84432a9c1108ccf19a231dc48281db19b233542578cd706b230e44e784558cf60d5c4b0869486b31b6c2ed82b11241088642b845504421bcc34094230fa652841ac86358bce5d94bbe91190f46113a110c6350cca1acc66e8cef2c9233b42b482208d6718d43328aa7106212c44088c3b0562339467186390bb6315433d8aa703b61acc433939f15ee5c2c0f18b649063204433281db079212bc4188d01188a176c15886e915fe471a418c8110cf620c446fc6470c722bf2418c4af0792158c33281db1062310c15886df238e23342ec8cf50cba110416f8833105a2074421845f1236569a418c3c90cca) (ReplayFast.packedGroup 6 0x5534a588139036e123c4c442898d1a0e6c1c693a91d460ca41a580550ed60a2427b866b15721a1c5794ab9825e260c34e468d873619ac02a838d056e0ca455c940515e513de2418693094a33cc1cc439b8d2a01543b5838d06963a8c9d4812f093e129411a813919e626221c6c38d160601543b584a3025e1a34a5881b70b422b844ee438d960601543b584a3025e1a3427b9405073634041c6869c89ef19ac3b584a3111a52c46de857909ed27863348b36911b22344f04b0380aa1a34335867b15e52bee31c86472c564c3c5834af395e658ac445888c95e7278444588de955319f44c148df91be2c5a51cca390c822aa254fc6392b3d2a168c78d3a93c32c7c3208d548d1b1a3434a49019a32190458248e98c72191cb158567160d223631c864716451a3602a888d0d19237e3208d48911b1dac252849f2e1602cc0a1888d0d861adc46f4143835a0cc42b8813b0285237e35e85ed2e96113c330488d8cba197c227802d04711dee31386410c72309c51c476b9636237c58d8cfb15f51a36b85869705460aac64081dd83ba19820a1d2ed2e99015602a86f71b661dac15b834b1d464ea434684a70942050a346c76b1b66015437b877b2c0a04bc346867913061a5a3bdd3a91d460d2c15b86f7093e12940a1cc3d11d2050c39b476b80aa1bdc871867914525c2c88346238662515226fc5650ad22c0a26ec0a1014a167226dc0a12299131e19784c688db19e4b85442786aa0d4c1fc43f7ab9653521c0c36906ce0fe2172c90109be15bc2cb42518daa12d4364420996922fba02ac67900a905ee4f2869c80ab1bec18184db00aa05ec34a86f7025e128c24f84a504a21f4c1c085970b3e082425a856f032a581c177862d05760fdc2138dcb005d05ee34a817b09b6015437d8303284611b417082e504161bdc09784a307f206240c781cb0c4618b426e84331e6e39a226ec1cb09ba48641cf8a9f1f4e428c27490b489bb1b0c26e8cea8c4710a4213839f153e39a2310c6d512e230da0bdc6950dee511c37d84db025e0c0c0bd820900aa0fdc2138421187e3fe20bdc6f702f50fe624f84a501710b8eb8388b682ff0a4434b40e5905e29a202fc5051611015626d86f70df6278402a849f0d060fe4678862d0a5a188202ac0550af2278426d86f70df604bc23685830a5a017c36282e305a60b847d287d30b3e02840c581911faa01cc0728623215e59d41698ff3018a0b8484882e31f4a05fc16183f71bb22a9c85c846f04f61df41cf811f00823d92311c7d30c4618b433586930fc25a5c54246238852399a02fc9e10df614b42c1846d00aa136c3118621025e0c0c6cb805f070a07fa02fc6f700bd188e4f086fb08da082c02a84db0dee04bc25282510172065491d44f789f21f82236c6f714510e063e9859f032a59aa128c1ff032e0d9c05c405593c2136c37b86fb0a5a015424f868307f233c4310862c80ab2bcca1186dd13c21bec296858309b61bdc30583031b2e45e4449889f10721fcc871867914521a6c85c820b09ee1b1c15b82e305c25d2c7d2909104a2015413d8f2700e2424485a90af08da1a6c85c96ad05221dac54280c5070113de6cb86f709ee376421a953523fa0faa27bc6f71b2e188436484ab041242bc85a8405058604bc316869b07de0fdc27b82e513de3e947f987c7104a1dec4468f6501d6458c635843e8c43188c310843d2a6a451434d4aeb86ba2baa579c9e10df614b42c186f70606179c33c97650c5a391c73344f78dba1bdc177810b09ed2bae1af80b893c319e44f04a87887231ac56a4a8595e6191c66449e1aa9a136a472cdcb150922864ea869489b719e426d88e522625d922f4c59f0322156226dc5e91c421bdc37d88a10a621b5409784db1c2a18b226dc5770d86335c26d48a1a84617a471086d50df604bc29888a11dae15dc09f84b5271a372c54348a18df60c0c29895c3216917a633c85e91142170c34a48a18dee3ab41058f1f1c4217a427c85730daa2bac097942319c24d7c44a87d711420abc15b88e51ce6006465589e1138e393c917816902565bf469e4f1f89421a52450c6f71c421b5445094468bd338842f486791e3d017e18182ef032a017a78fc6f70c5a39cc25b83a9272517a62b986c30bd2372c1f393929daf3384404864b0c8a160458b4eb584ba473c1304eb3894202e2756c6310c5e17a4739d2b30d29388637d8e950a5e3882727c3332aa138f617896e09c430f8c37d83032136209c323864b17b5372ebb684da9b270dec6b7c2910d3935ae36c855f0afe454269ecbaf0c8a2ee2678c68307f218c2670cbe10c8a304a4ecc4b513b1337e0cb80b8820316040804cd58e2a5602623c5770d8e2a9c1ee93589883041466f4c3f820e2bf22c4c5890896154a61ed45705e930ee1b085b495ef0824a7a4af58bce30da4edc5671609276636a8d3c92c31c448d3489186aa02e2445c5810a0a1f823a3caa70d9117761959596879715fca478b66878306dc4834269823e56f2087c00f17bd00761988575036e008423a90e1274a065c0c794b12e9a011c917400f84d2003c00e8d6f0e8e4d7c44990fd021e2ebc19f8bd92d52332c5eb410fa6be22540ed8c41187e043c3e48b411872159cac0410f987e4d7c44990fd112a1b640ed8c3d1b9615fcbb9958122a219ac7c78b40803b003c67b800f003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44a41cc4e999d023a6420a8ea09f0315dc1f14ccf8d2e0e7466783949ef35c4c6fa4c838cf25d9464190e29eeb19e431b4f6f8882207a175d45705d5111e22390e09ecb15cc89d4c758b2e31d2793cf270c22184c8534f27a08a183c8284e41a166427422d8f28902f205c71b860f1c8133c66788c4a98eb31d485a4f258cbe198403f873895c356cc5704f239c76521c7144f1f8c524f2a223d407088d205e30888169dbf424c7d382c520992c0e5818e6a9daf398c73284071cc13aee05b91de9d5f15c4a2f4ead94a2158c52a4e738ae61384251949523aa47648804e4f8cca36b2628cc5129a51f7e37f8895112e218c3ef4e21aec62b2270ad4371c6537ce48889e52f2a02e26f6c4ff0a0a2fca6ecc54f0322474a6b9c06b286e5074b0b4d55a93a584434c4c7b820e041463d4d3d83f62f32695ca3303c628fa691cabf03c62caa57fca8718c90a7614e8c0c922f19a42b483c3122d04de08d93b1242e02840c3828481e3046408d80f1026d003e37d800e919b1444466476b8ed62bfa24dc0c709351d5e36d8756938b19144e2464f8d3e193a0d4c0c50351340606c8eae99f701cc76f42ed8dc60bb267cc26b19f1111617b84448fbf1b343ef47a580ae1e923d4c5710f511f0e2af87c28e2f09fc6f9434780fa0d1a327c7170c9d228e14888a2835305dc0d44c79a81a31e262ad5c718a9013e02783ea99e30f1c6244ceb89f2175c2c14ce1865a05b20a1c0a10285137e26f8b090ace2c0266ecbeb0ad22fda2e8d4b1085a1742628c50509fe31424eac9d50e7918be31894dd0c5e0fecb374a858b022a1266bc52d11bd317e19e8aba953b1b7c36d8c5e94f313fc54e4a7194e229e2663c6bb2455322eabf8d090ac6348a642cc8b0ad23212312c5870c49309e0508232857f34dc28c8aaa81f30afc07c43d5984e0f5265bd5e92c522fca655ccb7066e322264ecd1d0ad234d264bc2ff07291a96a6a86a49883028c05080a503660dd44c44c3f8786467a5a7c6d526a92c6e341869a95a72b4c5684b03ad3a3992579d60506e92b9e64b856719092b9636c872e922f245c35484c495c337b434a4ab9825e0e12343c51f0a2a2a5a000c68700012a1e5e4856717851806369860115c11756a2b85d505e9246665292c30e791d66024804d02d91a262ef9465075256d21b3c3670d12510a02ac3d900a918862b387591d850f5e2ba9156855b33b42a941af816e100a02fc4ff00bd01562ef83e10c41000602a8001035e1b4c4e341af80aa000455c954d0cd6128c920929312320f5c15691692da65b84069888b0bc24d148b793272356113cb8b81af0ada13e498385d3022e2a1c2bc8b4e9117128c6d943d780aa000455c954d09462a8433e9241025e02e40d8934522de46ac227856d07ad127637d8088884f0e442e943d78b1a174a14ecbb706722f220d7c12f1bce10f405281ae817f4f8c24e400195720154369812f163600041ed93670bc61b0c35e8c412ecd000658d8ae70df6015455c82c316064b941ef852d07ae0c0c213823b19660d3cb5b8afb2792491c82590771e4e086c13580bf0eba0a7400092fb0f89109e97283bd0bc2222a1ebd2e507ae1784369812f15420cc4276872511be15c4213849f07f251140d6925722dd237e572967491173aec58188df22f2225441792450cbe19ac445948d17f5222e46f91cd11162bca46fcc3f11be15942b38641160130fe57984df0ad2190468a4b4987b64b9258dd34500a92c1e10790db2b450e1e1c3869c960713fc2828af295f7083c86d8fd695e734ac3208b0895e31c546484ae780aa2ae496986f729222b9cb8086fb15e20c0c29685831ccd2bc602a8ab908da4b4c1ef94910d0b4914871420b8dee1a14105862e95cf1094102946495cb329434a4ae1899e1b2255cc6fb01120152551c18f20152a7e19a8387231242aa404c80929e128ee3628a3a951b5bdcb738608947758243024a398af6353a223d70b0d1e333c22349db84fe5d4a480c6f506d235ca474c66927d1237e2b285671a151a1e097845487ab2a8c2888a96853f0f5457e42898cca5ca20d7d71719b90156144838d00aa1a1c51c850d00aa0a7c446876b094606bc2ba84a30ba615e4aac87e089ef4994540891e835f06bc0da84f68d1b0a44949468780aa2a7a27bc12f073719dc34a429f85120a7c1c6c36107031bd499d429f85120adc02a888d0702237c1c68641065a4cc453583350b6a35042af829e871b01541c088df111a0a2415b89db065a4cc4535829f066a16d4588438180aa2234388838d15f50a2602a8289070219ac1cd84f70ed6128c36c868d0d0e19046638c9d06725954855819909f2329a343c6d915ca2bbc19c872f0d0e22f2346c6d90c72191c5738a3b15e20ce485596550a32066448f8b0c8d0f1fcc6c9439b870201541cd84f78cf622321cdc0550736237c1c0866b11150e6e36c871105120e0433580550c72191c5738af106721cbc87e86cb11d20e34452438180aa1dacaa6869500aa04bc3b5839b0702223419a8a9f2662237a1cdc05509220a24a21888d09ee1a1c51c88df12022a342b3889d10b216f40d0839a8d0f18e4323962b15ce28ec7068af089ef13dc31c86472c56147451d44f79472147446f439b998e1904577438d8c72191c3328b0685130e341a58ea300aa04bc3b582890946) (ReplayFast.packedGroup 6 0x218c33381e30b7a527c38895811116337226fc00109bd050e9a28143182516168988f74828700749a28b3713fa00049a28584803b007464186790676222c0a186968c4f2fec5f788cd181917469098895105e174456282df158517465828b0b0ad22ac22dec8630bfe16f4ad78be28b7b593c439458597d219a46d68be90ad22fd226fd11b09bd14fe1e485fe89bf2adc6d6401d93fa007223ad153159102a69c68e72803b4d14365801d015222343bd871126be225423a84df141221d223ac6470c82303a054c01d2bb64d1405489e1278e0f5423a939f0c4d11d628297ae834b0cc464b40a9803a4d1405484df15622b42054d345003a1bec05481a52bb61bf444a8863196e534c3898750834b264417f8d9c828715c447681428153576c37e889d10b24d1400e871b16f623f488d81a5015206640d981ad0cee1a6424885bd180d0696aed86fd223623f45bd8b7311361ebc14881430d4a11d420283c3233e0694678447596e61bf444e8859112a20bc68894970076301c38d85851ad64ccc22c881482870aac0a18991130619dc35b915c81530cc405d8a9f073900866838d28803b0074aed93450df6174417f81b70aea11d4010949d01521dac55484a3032e174a054c47500420cd44a484f90aea06dc19893450dfa22543d480a90af2128ca5840a9908a20bc4318913015214fc3a847a9a13a209c3808a248ba31bec2b682ff066227e40db814308ea008414093a50f52241c0a0951d21d2011c15e43c180f601fc2ab401d877a4d1400e85d1151e22343bd83c0951f576c352805f278e0f5449e8b7e8ba34d1400e83310df61be44d4857105fe160c635852d1b2e4a340a09693227e399a00ed34513520f8c00e8c6b0ba255d493c931487832a3c9af401da68a26a437d8c6b05fe0f0400e4aa9894604bc34e8aa92a992a3e44a882f151e18e43238b1309e22c32547d0f50c8234c42788d40948b29145478c348d53419460346a59a1e576c37e889510c620bc5be86a528f24df45fb46a58d521a925bec6fd112a20bc5b984f11a22199c5be49e196e6278428890651a25278633289e08eab14543aa518f86663aba8c4c32d2b61461e79b9210855b2c541564c3d856e30f419051858cd646ba8bbc5e10cc61ee41d2493f927e19728b1c0b7234131ee3618c7b2ecd049e2bb8015020e049a8afc19503954576225865ca2a75ca456151518ace36b25b5c23716d54536158830ea25b15dca2f50ed97e62f9c5ec83c321d934de06982648baf1a642eb91d9037306e433b4ae98e2a2ba2354c6a9098a308268cc19101712c3e9f195f09567145427847bb8cca199c5a141f9867e484c44987cb112a1f5c1b7891308f61b64bbf82b12ed60b2411281f921c61eec3348d189413446c5044ab18db21c449098c65112a2824ac0866515612826559866916090da6512914520f102a669b8d3501522c3a19dc67921c60cecbb241138cf2179c34b84ed2a9e36ca054d49f1705027637a8112812f029c03e809d015202aca159125025e01e404b87f11411044e1b4811305e939568e4927504c138de71b82171ca9091612296352bb93296b8b8ca4a1eb2c2c2788b1092d708c487a896a994b32943304c99993213ec6475129a93a02ea88fc8750f9a5d8a758c63d1d61343668b84fb1a19442636f82b127e532560fd8c94a203078c7d350a7a506046c0c392569a97429c9324d339a9634ca2e5c3c90b9543fe1fc933ca1f717941084b7d96ea238c5be41d984225cb40ec82cca1d719ec971865d0d7a0882345c68b2f3e508caff822d21d5088611090b4a14f59ec6f3509b851e429a617c6bd0d7e426c85346ab985e1aaa85ac67b216a4cea1ddc3bb005d41de4e5868120ee43d635e82cca1d716441b550e587ba027a85cc65f0cc217b422750b5a5ba1cf26f4c11f1bd122fe8fe88be85d70bac190500b8cee197a1ddcced07752dee5bd900aa14f547ca91855494e73c9403e873914e600ba84dc28f050e197a84bc6a11f4d18662ed8618a0ef19ec1ab86952dd600b440346818cf61a023f0c6fb0c8a1f8262ec2b1066e4fb2531c29123111f86aa6810e8b0b5c142c287e0930331744c08a62a0cb19943338b7684b3068412c500b9a3a19a45c74d118f8234427fbc6650cce2d627fac6cd2f453fce2b495788f4f1e9c05c4373863e0dcc18f818f06493fa67b68fb5023e3fda7bccf791bad34269e58c69aec21a5261fcc2f1a1218fc61f46a78d3e1a9a616cc2d067e0cf46344c2d983e0ce46164fd5906a29a22accced0aa912ee0a08571097611342ac4fad816e54a2394d44b0e5134fe308860f20a933166628fad217e10548644cc5a1963f548674c9b9e66433c22d90c698bb326c662833718b918963128d3e9a1318fc3228d3098431c443898d2696e73084332866716e50eee22683ba985f3fa47f98d3298432e043348d08924b24946178339067a30827f9c3c3078e346a7f4c3c5078e3432547c667151d3f5e0918f9c9fab101c8634fad881e102c8604fa78d9a54c26a1d2371a853e9624386609a8b57bc2aa4435900e446421a4c9f8e2a327a312c6250af6351269fc6251a9d1ed63da857b1a7d34a669483c31a25341e1e283c71a0d3a667d1908f058a412274bc53b1d2d10667d28e99082e106473f4dc39b86085c6e24fa59d323a142098e9c9f1f)) (q (ReplayFast.packedGroup 6 0x7bc26481c525ca1e3c8d444c9839e08e49e484c89133383c2058e1084fb19ec9f889cb06ae32a406d847d04fa226416686bd13aa4cea44cca2b0b2a15c444c427d939632a423e835701b619ec40390b9005a09f4515823906ca0cb447a4a8ba6ea1b140fb46a18d5e1a845454dc189f616042b284ad1d861efc45b88bb105e2164afe8fc69b7f179c32f824d03dd241e44a8893108a43f44834d95826a200c8fa931703c6487a552c4071549350e18c93b898973474625833d19692a165428d429ad7046408d80150142449266dccdb1a96085c71b84e91bbd352e71284e91bb935166e98d451d5604946ed4d459b7e370269bd033210e085c8314919a60a2462584c5010a0e2c2266dccdb09d2378a122c295048934c6a2591dc98ef05b463b816a906f20dc6988d370242378c10d8dde9a6f38ec10d8e589a633a840908df484bf5cb4a4e825e9a5350ec2274ad9821a2b62687d1c91a6e01aa51ec5811479341e05192de99e30a048b94cdb9c6e4042657c40107fe0294bab4c9f8de21c2a64bc5211a9511de8228477209909c6000836e8387070c1388cba98f70f6c63d860299174f8c287831e98ef06146574c67885a4b9262ac3f9073531061ed8cb68a97152c2cc46898dee4b4ca48868900a253e261ac493145d30ae5538600972b073405f4b7d9796068452c49b393665d9a012c20f2bda00923a3c6f10da20f8426783d90e8d2dbe3678bf489ef128c27b4b5587c640b2144c6cd05110e462b986d50721175e37b90e3220e28a21c8c4a30a42247c1c885d6969f1c4438a8b5496270ccc07f46ada7d21ab470f4b0d958e078c5994ae98e222ba2585d18d1f652bc63889536888b0adc1a584451d452ade2bb810724865d9a559c10707ba5d9a31bc5e7244a446431b4ab18a464652557c10721c91cd6a2b915f0e692aa61e38be28777027c08381050e720eea54fc4ad1fe52a3e3888af0945f1c4455742e385c63b0a49fc2b72681238660594cd17f10ebe37a83ae8e6b15bc39a477b8dea3ee43404735896a351235cc66b264516162c297648c4f1c4c5f245bd845e04b2093c08d024d164e33b90fe875f0d84a55429f853e31da110c6bf0d860882096c571027e0eba080c12d0df617c408089f92e1616f4152c6790ed50406096812f0be227e41ad978f2e160a9433586790cee06b492b83350ef642ac08044f3805a53f2023c6fb08ba13ca008c1410ae24da40238010873b24fc5b742e98aee050439a81072486027a096c5f1025a06962c989f4825b1bec2f882e90daa15dc00e89f527ea0a9ca1281a5073a3aecb85812d2d810ba62f8833113f2502c15386fb003a069419a82e9054a42b435c866b06de189a35cd4930662502c153933d237a127c0f98eb5069a02340268a2f1f1d0a96620823105490ba6a49833128160a9c2ba81b7138e1d6435c86b7264a131c9ce802d237a08bc045867f11c20ba422749f98be227d60f7801c8443088416649e18cce44024e7cf010c2a3cf24e4d0cb0c2a41724bbc2252f2d1ea60ef87a8929308c41b9493f846e3152483d773230a3e5a47ec3c7156506e60d881b88153148405448eda73e3bcc430488d8cf65532439c6c3127d21ae87e87cb05d921963888c9e902b15cc5a746b38dea240433d93f10d651f7e00f8cda8f534d048cc88dc8ea70a443a946a78d4e2eca359c3670d661cf2345c90d0d151a9e38a886a8d430894b4a469f8d961f7c350869f27f107f60fe91f28a37146c35347a78e2a3e9a353c66510ca0f143534755878e1d523d0c63d1b29027615d809c8e630e3c38346a58ac258f231ac6790c69012e199804a8d3303144bb40f3874603ca1d7c3c1075d16263718e0289bf276c17a40978026025a1cec33103660bfc1ce401d803a0d6e4e583570cf60a9c15182ab0d2a32041ad873f0f6e1b0435a89cf0b2a451c83b44a1a7e20e12174c9f90aea16243d341f9991631920a1c1f723a2113a080c46d11190076080801d268a304c5688bef0c8e050c60688cd09be2fea0a1c10115a2007437d81b7054e3aa4870925723920bfc16a87f08203050c00e81010c72191cb8586791599040600e81f906ee5e3c1748be302022f9a232d7732aaa35aa174c01d02865e3c15388dd03f23aa404089c9280e0ba434b8677035a0d5405d42e98cca32dc909889321fa225440d86fb034a0cd41b7866b0d32124423283c9173e2fcc3988bb283f33afc153832f03f2319c19a828706aa244c6f98579094252c20a1c01d268a0ba40a145bd854e4a4a174cacb0c825c2c33c8c0e828700740a182e909bf1b542bb913a899b1b547b242e9a68a0ddc5fa82e90202301a174d213112a20bc0db934517d22fd42b48acb054e3aa426f925721c247241f18bdb172a0b5c16a8a5907861e846f484cc82874d145f4934505d2301c00e934515962e940a1915085d34d141748be889bf15d44fc81b70946495c2e989c913ba4cf2174d345174a137c36a8573284a2ee41748a5889bf00749a28acb174a050c6158bf483f306dc37d96c082874d140fc82a711ba2ee200ed345003a050c26f8b7b00022b445f791590b7a30342b385d18c9e425c63245bd89be00740a189f500022b445fd8b3d17de0f2449e8869106a0b7a26fc9fd003a050c9a284df0b7a00049098895196e1c44ac045bd89be00042e89213112a) (q (ReplayFast.packedGroup 6 0xf68e49311238203f4215803d24ea081483f8f1720f6420c83e903f0c2604d495b8802807b03f421591c101da4c441fa91c9007a40ac8128eef201e408c810914308b60ba47a988d705b61d7c80088050c2604d207ec701283a01ac0348f5b0142005408f81171f3100f68e080ed26220fd4012842b007a433c86090c920fe00042fb91431ed2047c7d782db20ae08643098b1d2bca2c8201ec42b080a4704076931107ea4724062803d000206a40768025060500f60cc90c72196420c7998c9b007a0e848a180711eda3fa446b82db15321d6c82e80fd0e8906a68e09311004a47240d48c9b17d906a61bb842b23820fd416180ed004a47240cc860908461c8c1cc914301a6449400a863304ee42fc623924f05b6431482981a9037e0864309879523f6080a319c3f501da00948e48f2b000e17dc08f8b1d1d9a086416d8ef88847108c13b8f171aea4bd2211d07b1b3e4bd21fac0ed004a0bfa13bc5f708b6346a121d08102463e620b6c21b205503b68e481991e3a02f407693112382423c845845b02da09dc7ae88d70ec220ac121806b00d2028497e424388562a94846416da622423c8e48f1d2382422c22d941d008210142159125212a4234051846b07422a9441288050ff60fd46fb860b18e64f7480a4025804a05b4076c0ed212204948f18f5c82db009412180d5211e47240b680d32dca3c7480a91c121164c5c22d875f0ff6108ca0e842b212a42341d08df6884700940cc8277272235aa121c02523923c740b6901500d64494022804121163d740929091262210ac8479095211a0e84b9d416d804a472493a8043040a5bdc892840501aa287c38784db211e41d478e9041212601c431b40ed9fae4242012c02501da090c0b6425fa1a204940918f6d23c63ed2121d1c1250d05b694396f7040a1bbc21586330bd647aa076d1c904be108c98891c115b605b40768701283a01a400a803104864094777900f20420ba4038841505b6493c80090290c6f015c1358698848717dc83d8f2b188e090c10e82db0eba09ac82940ed82da2b6c012825f08464704988812f0c161b448e4842b0a4a18dc020951d2e3a03b457a46378c6e4094777902120463d4c22d81350ef2235a31bc1990bee29cc623416d95b60bdc012825f08464704af293110c161b448e481991616594c215852519f2365410c8cc52286034c0b1912528ae005400c86370fc205b416985710d2a12fc7254d95a04a3bbc810921f2045331610e8cc520f533e657781a1162d331610e907f1e2e365483e4b0b804a108c8e095e526221e6c6628bda95b70be42118d6b15b60ba412f91c1188e17dc01295e51616531c3f082191595311e7d5811f1ecd2c2e0cc80ba95b7108c01286ef283a47c4215852501462b6c2f3863295b71bbc368944101da5c72541d059024a3d6212fc0250c164724799902b1506420c121825f20ba039c56d90cb08561e6a073d0d101ce048c16d8fb495b7472479993112382433c8db90c6950747240cc91431fd229cea2b816284bf06fc67c82172f510096211931112de108c8e093110e0a1b440cc852708561494539825f0c1249d402180bb004a0be2539c6371d22449231bc331066647240cc8043008218240b194570c5a0ba212fc42304be07bc8e091c9033218dc8a180d302c64494a2b801705d23fa446c87e1043229cc565463788461756988869c804b472431785711f8a449405180a1004a175461e81631616547455382f484bf108c8e481990666097c93a80432dee3924292862e84bf06642118705066618dc98891c12392097c81290231dde40840628a7b8772116c3b089ad90562a9231bd1c92642555ca0e425f884647048e481990c6e35ac17c825f0176450c0b18fe90c4604ac3f08219135a29cc56d9239162129ceb998acc935b2c64b998b168fc33d6408f8f8c8c6f0ccc68782f70666108c988870523920664292862f0ae2099454183b7187a058c7d985d51fd2064431b8ac90432416c7c684ef20a918de0d0863704322afa31bd05b0b5a415a211d48b084518be0b6816901d25c72316d7af034211d66918bca884747240cc8423228602ec17c4423833208ac9d881628677409c0928f5285d33d4c08f8f8285cb43440928f6c845708ac08f81231ed508ae7a781251f61039e8688125024639e47b680e71f6907562f886fb045604bc00086450bce438cbb28679070a0cec514862d03aa0ec439b825105ca043c196831705d10b9625a8ab3053e00bc0968423020a0b9219dc5f10daa08ac33c87e1025e0e148718de30c8e1afc36086d70c5e041c082833b044e29cc117911b22f222543658ae908e90cee1158001067518be115800106761afcb2397670cf25d94871844b1fb25cb431843b7935a450c34e422b838a08ac37b86792eca1b5431783b7089a5e3c31b462f8dee179c099862f188e09446e9462faf1e1bdc2c2422b8bce04cc1c2822b0202438c33c85770df6320cb96888b145218c45c6862f06761afc34d8aaf044e1cd49ea830106da42dcbcc84231c822e72115c4f90cf25d948718ddd14f60754ac78a29111608aa6f1c6d509f2438cbb286790fc2377453d81d5145208ae282822a9bbb15dc0838dcb26fe1afc39b47e1800224ac3f04ddb8bb618f47d34dd38e6e1bdc19d49d5893e0e6a47ad6d903dd1f8e3f194508993) (ReplayFast.packedGroup 6 0x6fc32c865b2f560a340f78235046e0adc4758ea306960ca42228377058604e413b8467273a1214243847d003a52c412982c905d20b8c81c903105ca3f8a174cfdd20524094172c5ad18150b8e182827b05c621fc3f283451c4e05d47f042e384f619cc338872b0c1640bc645861520050b269ec814d1b0e509213bc989036602e20dfc2b711d63a8c1a58139037e19f433b89831d8106fe19493a9046e0adcbb28c8b069609dc32e86bd037d0a36bd5828d22dd0b0647a8604851b0d2c01e425384a62b3a13bc34b06520adc175425f820e25c2129cb271675090e2a38596847f11ec1378177052e472a102c6e505925a4444142038bbe1bbcada94ad016e0a3489b950683a326544f641bf8652059a0d4c33f1bf105b6369833113ee5b720b3c2b7161e30f208ac4f3028503f619a87531d6903e63668bda81635d242cd85ce807b01fc058950f007a113c05280b5073500f6058803d0d390196b128bc0807b543c01c803d00fe1b4c0328d5b0aa2152408a80f925a6177c0288c37236a19e4b7690e32b1e550c1a340f98da6264407e811527c201942a48551007200f46ad950f016201fc369813f028229840b389e32da6178497296ef2d7a1b240288b1522d239c43928151022e03e437c8de70e0a2b5406f8e5e81f31b4c36486f101f1059e0f581e9005d04ee17c86f1060503f608a80650aa200f405886d302761a5432a860326ce03f494f8991223a490412b916902a20224b2386f10e0a4ec456a8b03149d04ee032854928bd045605886050caa1a52076c6bd0d8a137cb0340658bc218142f086032a1e00e4058803d00fe1b4c75780510e461a5412b80ed091219640e5855502764a0435f86c7097a36cc0329717022a4c640b396e1022d045634a866b2482095c39183bd035204547388983087a13e40b641a98d7e49040d48115814204520d4ce711306597417d8e5e82cf2a846d9946b19ad03b636989910a8a4d14058924128be095c3a580ec82770af419340ed890e00e401e859e807302c434a8655007a122430194450d3a18146d9803925025c5c03f86d3015e49d421e852727c2095c028924101da48742c6898303da03e6369802903a6543437c40ed8da602bc12b856d0ba6109c8b440398d2a1224920869d00fe00e406b8a8119e6072a01cc07f09ee15b42e98039011102c623e85e125ca03b4a2280b10946129c4c984ed039604ec64040b1a5ca4d14028847d288a03b409680b108fa4b94a228167268a03b4252820301f21afc03f85e1037d03e6972934500a21b4c03f85e1057212949b386c919de12f42a881cd039e4c648058187164902c603f92e5075606a405892e5268a01442f081d1057a03e20e8c6d32c021b2207cc1d1058102c60b392e5085a06a48b3934501da11f4a2284a5040617849b3842f00a201fc3698205016231f46768cef01f203f42aa823f268a1c8c1d2869304c2278a11fc65904574f2434b40b1a68a08140e681cf074a1a4c2c182ff0162282c2e48a34840b178436980eb2785080e028931503d204b20d4c167094a1784972934508fa5114076807f0d7e06a40dfc1cf14c2402a0d4c05108fa04b4a224167a5ca4d1423e944501da178403f89931a0e12d42b781cb02ce073447294ad0e8e14c20b3d34501da11f497294450bc2264c0b386d3096a072c07e86f1007a02220b3d2e5075611f436985e1268a51144c984b501da072c07e9137244e12a406d80d50ade477401e93b10df24aac0df81a909aa1c140b341bf83964ec40df84d50e0a2b545058a3d146d06fe0e581a982a24dfa0b3cedf14162b5451a40fd8d92074c07a8c7c81db01fc2f080ed007a4c3427689de81db11f497294450a9e4d140288969077a178490e8579007a01fc36980b30142062c2c68e452c0a10bc216936701da1a5c33586790cb2517c9ed80fd1212059c8b386c1064e06a419881bf124a13ec4c041bf840606fc6db42039cf2394c10d8e34837f39bc7298e791c6a390c309823e83530cc473a816d924a26042b282e31efe2f420b3c0510df2074c63e80eb02cd03f69b386d305721b2436b86f10176560c0b180fb01fa3a8473a8001140a3064396969f197103f64708001291229e2076d2e5268a01442f086d30d261c9432f80e784a6542c0f6403d8f6e19ec24392e50d2a1a5ca22859518f10096101803d018603b48e4802502da431c79981a9283a47c406a90cf193606fc07e902b01ce021c2158761135a432a0dfd1c9040605b40d491f101aa326c867941d080a3ccc863803d0186081482e805704d606fc865842b04bd06fe01b83a108d622ac7ed80e92e3a130454c41a9840605b486391c91e6600dc012803d07ea03b40cc82e51fd24c4416d90cf1936417402b826b01fa5bdc2159457219620647ed416d804a080c01e80c307ea03b48e4821d043606a40df820520a62a0c77c96f7085641549888a7b02d906fe80082db05d106a601e91f101aa35ba0b6d025040a415a012c03d0522175410183f5004a05b406a912523e2010c0d482e5067600042fb8609163905b60b681bf219a048c8f18fae82db12440b64203a22a05b66b7803c81fb085c0b640e781ce417201ec03d07ea03b401280fd228649d411582db15060cec172800104322b3a0dfd0cd024a3da20d4d0c3024a3d9a07ec03d0486420409291e31eb5)))) (q (q (ReplayFast.packedGroup 6 0x4f543b4903a80f338cc0b58f57008a412c0479043098641340199047001a137c03c90512256277477b807b08ae262c0718fca80f341340cb84df00f2120451380330cd61982047c63300f338cc022904b2092137c826800b1dee01e44ee9051010203142d8808f208a00cc82383a7209e4ed440288251af1023e26f807913ba41440cb8033208e122c05c8267050240f424d882901e622048218671075210949664081a0961014209840d20864aec8224045a09a0114040806d801601b2040d04d008a137c375406d9c2a3bda022c477008a05ac7ab8477208600ec2028033208e01b482283a708e200342d185c30a4e41240628451092a209440287fb209e04d41e7860b08b90116022806d208600cc823904908a20314822904f01023f2c0c88aa5104a208c4028813026a110c79385352c05020682480c502d63d5c006808101c600ec9298824810300cc8238451154901b627d84df02d601b4a5c848b226e0ecc040911702e502069608a0f010102162f485968103122c89b83b302d652e4bb3852880db122c2e1925a80c7151c7c54045886638ca019ce330b1a00cc00593111c6500ce0b580331dee38cc01f8081008a410c212806c808b02041d88485008a3f2c031904d02fa05ac7ab80e320960034954876f0f0a0cea040c063209a01fe1f7904a80c700cc77b80632d0238ca031c063208600cc77b80811fca057c03f408182d63d5c82580451f96038c00692a90ee605c43b89049022206542de407f86660f4a031c0331dee137c6c5931512d2442a022d04b008a41342a780631f1613a423c4063808a41340c8854f090e01fc26f80ef028e4bcc57595d8808b011482480331dee412c00685a902923f940bb80c5034e1e6441580630f8d011604085511b16137c0198ef7008a298426f8c810102362c26f80331dee0114826904b00fe052409f8fe502ee02147198267007e5a04017823b045a06f48de903b04521ecc339408587620fba040cd8b09be00cc77b8045209a412c88c83ee808b01fc2a7819103e200ac00c85ed02aa468c04793492226310c9004033a09605ac7ab84df010200cc0228fe5017a0214005904d060e3f2c2a781910b36320482184c307063e2c13485a30c3d0e0e2a78147065a08d499083591ab50c1e0228fe5010a4134005904b0b7a06540888773060d04463ca8110808b38cc02283b12222002a043c4df19590116822904b02d63d5c006800b008a410c82784c3010e139482640879a0244847fc8a9b000204049728a96810b38cc825800b09ca0e6a036c3ab10164462031c40d00c64112005d049018205ac7ab8033001a01b482580852086104c26183b90a921d7c0058382810b137c043403588d600d2036ce33209203040b58f57006601b4822842b2262411c2298469010a1d6c3b087f51056126422d912329723f942d6904c88b7168c2159131208e412482184430a6a116c2bd904c88b74b04245879f0b3101b6824816b1eae00cc235806d208600d622d8407006901b671984df086201b2183c16b1eae038c006904b255238cc02290428223137c640847d02d63d5c3c49285022240f45158281060d04460b58f5701c605c43c481310a6a137c640867320a2044423cd119208904460b8807300b211e40884673801a0a0c147903d03164102022c3ab008a10bc6b145bd9c663e2c274839b9c8e41120c5c0c324d505ce26f85bd02e6137c719842b00d505ce0b58f572086412482586731f1603840c58fe502e61dc20c5c6731f16412c1cd818b09ce41321cdd043209605ac7ab84c3001a137c46d839a8ce7329c0c3926d1c6518de20b904e8c67445471945bd995a38ca2cac4252575155688a904288ef10c4719445d952618e4548416b9c66137c8f8400d9c6600348249311001a412423b8fe502d6171c826904b0aaa10a41f7c4e5208905ae23b8fe502d648a47ab416ba09600348249115208611dc7f284df01f604842618f8b030e5cbc9d18ff902d615c40a68fcb07de411c03f847d1306333a1f7d04b07de3bdc22b8d0508ba14ec686904d225e1c2a0b5c0fb08ee3f9482581211f16137c0c393a307de515c0b5400d801a0fbe8e48e3287a7362c392400d89be0034821808783ea38ca01ac0c115120212006c4df001a10140358e32801b38cc77b845b006e16540098015008601047ff8f57209e17dc2aa83d3207a41e404380350ebe00347bd43d388b600dc1f785bd208a1fec21583d30986412a2dec75f07710fbe23b8fe507de487c7938b93209a13bc9248f8a88ef137c71984771f16047c8f88f568b2b137c892454988b62a6223bce3309be15247ab812508ee412a2a3c4df08ef4b9c8e09043249e41342aa8405086610ac8248477018a16b42a3858da3923bda2aac4df00d5152671984df10f5151e22d96330771137e71980d309be1a7227dc42b1c6513de2128e3289bf035471944bd9af61c92233d577293d11160a088d4887b000448944278666099412e808d0b790d360ca930c828b1bbc29740cf854e0cbc347970b09060d34067814488470fe434743f591ea438a1ccc7112b0d0d2e2ba85ce868f336c79143458b0254ac761433b862a04c2175c48119bd0ba62028caf07fe00ac08c8df085cb140427d8a5685c71b345b742c99c3238442078e12851b14d42cb40998132123c2e941bfa752) (ReplayFast.packedGroup 6 0x232c18392131226401c44a889f08f605dc3f9923114a209bc0618289239506c6080881114be06c41cd8a5483630404175881114be292c38a81b9020200042f8881114be484c44e8859112a20bc468933d03620cd41aa835312260fe42bf8a4f14ae23f42668a5283634cf424891bd054e0cbc4689257033203642dc8eb514ae08b40d88eb28737040400087c914a629442b48e4e837304040009213112a2344335836f066a495c0dc8a57051229421c1ca510ace3ab418e8a56867735c452d40bd94ba0cec52681010002484c44a8863147e0e0c05e8a5a870728fc2f881010002484c44a81bf1496335437b8a511d5a15a452989d900390cee52e83770676014631c805114b50cee51f8a5d0db2199c3888c650676296c528856903aa294a19dca5d2426225436c8a3f0cce1c4463295a9077a294452e82890ad2588c7568a5714a6528c527431394ba29340888a510d22296c31c953d12260f242bc8a53291e3ab43328a5d0c7236b2183ca5d149a04441b742eb837e0402171c7a1273651e216ece110533047c6f54273aa9e1a5201cc5e1050200e2073c669109d00e62ba85e1268a1b4c392803901ce198a01cc2730d2e503434e84a70cee17842768603252600e44c996cb05d6063c98442738bc2503413982992a9a4d1430184a3007a19f43dc92d713de15b42d085d2853309cc2f0940d268a180c01c899325ae35b48a482cd074a45dc189867d039627bc2d04281ad9e4d12139d3450bc2198c126916e84d35b4c9ce422b84560e92114d6ed281d07c67939138837b079c55d41a7a2c2304a0d1c2531b0d064e6958a588317179c3d141878e9e17cc26240f1a42e5804078417d8d9e2e7a0bdc0b5014a02ac4bf4175a86e18ba0b9c1a32e4e5be20b8c2ff023905be2f081f703d207acbda844d005d05ae1de92e4826b12bc483411d83f6000a088c335067a0ce4524893f1495040e2ef86031fb212ca079c17f2461014633c90e301e6073c08192d300a207b41268696820703cc33c8dbf0d2d03ce37d8303146623441c28a5f0db2438c1128679149a233ca488a590c8e1bfc85e901d112a224c44f8d2b0fae43f43f98691045a292c19c9377242248c4b599695056a43cc84a817108f60a6413783710efa064c7d440efa1c619e4b8588f481c7295c52f8711145e551c31040bda93e28ca047c08f0de21c5417196590e12459c65b82f709f202f40718a9f17e5038e65b871501c603bc5e2938514d103be38a81a1111e3f5452940e386fe32dc0718bc517a229a42c0918081c71c548ff888f067220d45348bfa817b1c546038bcb16fa074491f8c12811f1bc433296590e12301c17b8b7d1796301c1bf81d11825021e02883e70a4a355a040d6d32dc228aa03fc08d04c101e6bcd900480db5bdc68740638dde5972022c33904e100fe1fc817a807715c42224033852a0cf4508400b98e64252001ce33007e021c005904b00064124019904702d63d5c821803b0746104c22884c3079a1fdc3fa82dc80074c4401f842908fe000c7f280451f16061c9654045a09600fc21480031fca137c273800d209900fe71980031fca4bfc8228f8b1c6613a4825800ba3923bdc988800a801b171c87c40038006003403640038006003482485ad018a00cc823847302d63d5c202803f208a0114821803b0746114424a8e33104a10ac3fd874d2095011601f84f7208900fe01f8e32801b000c26f8e33001a00fcbac9044807f000c27284ef00c6412a006c429086601fa001ce33209a01140199047000611c48228469209200fc825816b1eae10a495d9043098600340ca92c125661c34015944d209e3394000811c801b05ac7ab904b098600cc823800d1f160384a1b80bd1ded00fe8258405257618dc8214003808a4134001803f0102412201fce330aaa01148258637000738cc01f905100f24104022904b209a00cc823816b1eae137c047800301e609b4139903d19fa05bc0c88fff1f96038c0779115209e410c2fb83a3116a0f443ff877681df05ac7ab904d007e414426f80792082023c00180f304e633f40c88fcb01c606547c58175008a412c824877109d2410c2ca904480070114825904d0066411c0b58f570006016482281032092165482184c308a203ba081c059208a412c0b58f57118210a49599043289a130c4e8408f818a030c04740f3807e414403c9041008a412c0ba8033208e01dc3b18791001a062c958808fa07a1a4c824403f807e410c0478ef70c66002a047ce33007e410c03c904104f60114825904d09be362c2ca904500b2023c82484811ca210bc19991130951023e0ba8033208e01dc00680c50b62472a01fc045209600cc823816b1eae00341de84c31c6600fc0018059208a02f477b808f01de11448248ff908522742077c033208e0e8c0b58f57007600341e687fd0eea040a05ec457131500fe019904700ee01e4820817504f638cc0b58f57007e023c77b80bd08ae5e9c3b2408f880a50da01fc045209601e48208e3302d63d5c26183bd209a00fc06280bd0186412477b903d209e023c3fb8801184a4114214911d0b823ffc30484e11345023e0199047074605ac7ab83d10bee4b5c7ff403f8066411c03b817504f638cc1d1816b1eae130c01d800d0ece1d9499487730ff647bc3c883cd08ae3bdc01f96810476062c954903d0012)) (q (ReplayFast.packedGroup 6 0x20c04e8c0b29d6227c3f9889321fa22543eb8c0d0dc22f2403c808f04e2466cb62837b0cd619b433780c305ca08c416742e5874a0eb460342cf976e30345e482252d2a0c3415a896302ee257c04d91d7232204c211fc083013a302ca75889f0fe6224c87e88950fae1b2c60687111792257c4b1808f04e2466c335866d0cde08fc5db96b3246221d40bb82910186026c8eb82cf044a5a5418682b51c2d0b3e03c91bd074a0ccc75a423f80f20adc8938c070f52481a047c079066a24fc14e408380f25e3c04e808f047e1bc48b384f901060a745ec8079181a1b84388860b196e2fcc367833301fe2f9c87683c30b9620cc4168c07101a43f46598a8d083e1cbc57d8e4c810708fc04780790da2027460693550aba0adc03c832b0de21c24161893f26ea0cd416b812b01065ddc1678bfc81072f6403c823b069e054c0a6815700420f8c041423f811e2f641f98ba30c1634241cd8ac8811f027430580792f1e02b403c8c0d17922fcc25682e5066603fc2cb8f372176439cb1f870517462f9c11f8bb71382023c1488c670d3908fe85d8bfd196e01e415b8167066a0b3c095937482970cac4a4409d86fe052a01fc367135e027401f414b98161b6c0a58bf30dfe225443187d717ce31fc603823f0dea1b4c2f0867b09b20e3499d93710e7a08945db8335243a0c241ccc2af0d9108fe30581d90731052ebc78079875e302411f8c0b166a0dfc60686e100f24d143c783b117922b248b79245052a0e943358a11066a00f203cc3cd075e302403c8bd9180e18ec2ed823f181620f41bf86d10aba32dc3928d0907e6437c79b84b52d12072c5f395932ebe0f1427c89fd14c24da40a8814b083602b439a829d24663fa21e6c3af181201e45ec8c070c76176c59a8667047e302c1bf8c0d0e225ebc7d34079847e302c1bf8c0d0e220ebc6048b35159201e41d18cb7079a301cbd786671bb50f3611f8c0b00f20e8c5f984ad0de2459c27c8cb706fe30343888b3525ca0ef44748be680f30ec45e48ac9075e302411f8c0b06fe30343708b35174601e4019916f007a19acb3493c10d2d0ec611f8c0b28d605b403ccac9075e30245d181fb180e5ebc0f7863d00f10ebe089823f18160ec417b83ae876308fc5078c0a875f08fc1c18c0a87332e8c56482fb023908fe59a83af073230241d883cd196e08fc4b2934518f6132426c43cd879a08fc1e9c4d911ea4d121e6c3991812301c31c97af0ba108fe11f83cd02da301a11fcb350df60ebc60683991812259411f80011b5a32dc1e883b18762301a1e8cc7b011108fe5e4823f075f19a45f3423f981a2e8c19e87110df6302436d895f12c608fc1e78c070c7255044898895113e15e43eb87f3075e556a1e7cb4901110ebe2bb8ba3240e255cae594af176d08fe19e87110d9632dc5f9823f2d090e663658b3512be258c1e78c070cce0ebc5d181010dbe2f241e88c0d0e220cf40ea8cb717e6535411fc8af0732469c8ff8519047d0f464b28384875f0f3c6038b3515925ebc1d786672f061f4c5e48335201209121d7c3cf2f5e2b240008b35180e199c37d8c0d242622543de90e3075e0894b0c8bc8879f25941c292d30df602241de8c0d18820f6c8e68bf2879b1bec1d5cbe70be20ebc60483ab079227f45f943b9996e36b21d8d7af240d0ebe605846d13e90eae1d583ad8cca2f9a1d5c3f118150e9e6aa800287471bc4383439baf36359a1c1c679145a286c34b4345a00a4074b0889db28f65d4a19dc2fb00050c764e78f4c82e3162c18e416bab5a57d2071c66b068902f61448894815b02b405e8a5900a20dfc52e40bd91a202b41c28a5b01c64d140b8816b060632cc58380bd075e19ec115417186b602b20b5c0ad022300e413e40e386fe02b205eca3302e22922056c0ad14a6297c5288111060e29640718a5b02d602f40dc8a4f0627149c121c4a31b7906e62b494ef2a26185a088c0ad0626297a056ca5f14a204440568a5d00a22d2452c40ad94a21cc4292928914b206e4251891f192e48a405641b98372090a088ca4f14be044452b803914b2038c0288a5b14ba1b842ed86170c76218405e886d07e62ac430d8a4903f628ca088ca5f2ba2293c0888a590926159c1a285890cd60cd401e9370862729740288a59060f00e40b5ccb714a6295c17284ad02d6296418384c5105e55ea183c3c914a105aeabd882f02d65232121c6e30e4e5cc452b85670cca37820dcc05114ba459c3788a490d821c9cb988a5b0da20cd419e833f149a292c194916b064228cc39293e30c7a07ec1219066822329442b385f10e220cec071ca5914a219940288a5d0d9a1bbc94384f901c6294c291870714ae293c2b38c3481c729640288a5d0dde29440719557017a51ac64140e394b215a40288a5d250e13e439386650d9a038a05ec0bd2aae04ec38740bd8222296c52c837f14be1c4452886650d9a1b4452783c5017a18ec52985730a461c94bd183ad1d59044652c9653149e02f4a548a52817b29441e2837f14be1c4433284ad09fa15a49f440518df6044405e8a5f00a206c6408810080a31bec08880bd14be28fc33385f100a20e0c0c985d0822306e40888a5f03620c7452b8a51070624a4332861d149506e60d8805114aa1c4c0888a5f14a23ab433289052f663192088c1b100a206c437d8313149629340888711119e) (q (ReplayFast.packedGroup 6 0x1740849493278602b46a2800d08bd04268ca912104d6090c1a2825b2ec2341c10983c30a06013c11f834707260aac084810b0159017689083c3009e5474279805c84b74654890826b04860d141e192950876547412d8306868b046408d802b252a5812121d195026e10fc056826b009e4654368916708321a3c35f8bdb17362f740f782430c7a07ec1a2410983ce5ebc0c9850702110f0e2bb833129f6459a1c4ced309d23cea183c0ad04cf013c133912084b71b44943825a85d311a4081410b82163e12135c6d107ad099e6a28393106d017602e80ac84b7084c05b895a8487079c8b88da3165906de7b98fbf023e3fea0b2d72d293a09720aed1c9245218ba084c10d1be1013e056804f0a162b04084824316110426056804f0a0e04240db8102821302b40278507020615dc056804f0a16482c560404f809e5aec0279287015a46545618abb159a2b14086810908ee05748b386bd02ca3f04212860282cb465409b415d95820f0c17483f321a63eec8a5811882132b0c5628569232a013c0db8103284e0c1c568404f95860cc4368930b0212099c8ca813702ca0574056804f10b60f8c7db404f8032465409b928722ce1af4550825b009a5c74027425b9a8a47240fa8ed10c463edc22b84351f7904261339195026e0574056810904b631ac1f18d45154207d212dc3310da24c2a084c26702ca465409b815d1f6e0424a52944e821302b4084882704b63512133d195026e4a1c0b2833102ba3f14014801500562bf44d48fb7104e4a5412dcaa1224904de08c90a7002a04da0b2d195015a043455d410b821a042c0de8e291fbe47c408f847882bb4484198919506ee0e241c981ad036606dc12d816502ba3aa40af83ec82bb08ec368927702ba09ac1338dba84d749dc72c426788fe099c135826d295a416223fc8b1006223fa0b2c165033202b40f7847f1f0a3ec47cd826d23c23b448e48df088ff282422e810d15b22b5c2b38af115be310c8b9447983de3d447aa810d0379119e23381ee80bb35141c9805d1e4511de1459128809f547494a8605009d0e3e0f79327071e4f0a12dd5c704b511ce2798d57252911c68e4929d04c911ae13280431c910e561ca811c88d3141c0564395851652741ca4467a392010c263423fa32a4a1c1538ea9047e4724791445f87fe37c474f84ef1d1511763668aca884b37c47c884250c263eea02ec45d290a048402e445d9b86371a141c28319e1116e7bc80ac88a751d420a8de91b99114628385ba889b000437f44458afe1a92221c4672bb9033e01c946b019d10be1e28aa8883700e456544138a2a381a206c8991c310c1e2c08abb060e2b146e084ad0cd645ec2dd43efaf1e4f0c635860680671b94019407f866601fa093c333024d0f36099900a876305c46cd40d982e226aa006c0d900190ebe2f58af682f305e4ba843ad831e350a03ec07d16d50eae36685ca8737145448b4375880a30fa195c3311f1d0ab61e082ac806f0cf4a7f4035806e00d2172c3390d4107de65981f6859f0004909429d84621aec790814a84074b4ca4884b30752080a115c22b268907de2f081f72f6a31f2067d70b0d1e120ca038d072c0a477492b867b019e0dd210ec0790106040c01f81c385fe111a01fc1030106087414e81031816000403c808312ca0b3c4d780292e161a3c86d849f007e30349098895105e4b945a483bd03850b3e03c80830206295c605800117b2147c1978a8d1d4214cca2f84d325c90a760818c0b0002020c03c89652f0630349098895105e0a749699491077a07a402a81c2853b040c041821d8756301a081c21d00f2020c197806d020508fea3b90f11d7d08a61c4828b1c1238ec09281231b8a492c6ef4103843a2f640418ac902063024321946b24422e8a081c21d17b201e40418ac9141e02b4943868f26225c2c34182f71746429c081810d180e19246fa421d80f2020ca358ba3015a429c347810d094a08742368c08843b2e8c564807901060a9c30581fb2f363e547c4863d043a301c7be8ddf03d644920e1cbf3196e37b4a4640c195d624fa041c0790106302433c91bd12ca03040e18c0725a65c0402a8c828387259403c8083181203041c28c0d17ce1a445db871521c60894366866503862e8cbb587dd0e3a572c19980ff03aa302a0e1c08318121bdc39b808318121bdc4b2807901821b541c28c0d0d222edc87182252eca179c5e4856f096a09442268af5055e372cb4a84f90fb2225c9af8b13181503065f38079010630244b28cb717e6023c6038385079219943678079010630243488bb70e2a5d9422090e3044a2f2411d8c0d053a217c38e888f103a1f7441a845f08c60c34b4a80c10d623fcc265913323fd023e3488228810701e44b28083011e000460586f11592190c31e8bd9180e027615c89af002a32cc8b386d1268a17849728cef085a45dc126869c811f020c047809d1815023eb0f8083011e01e44b28ac90c8618f45ec8c072f6a26ba04ec6411591023e6068ba317922edc047951911721f3c710408f976e2f245d18c0d0dd2020c33586112e1a1f3c3f780f281072f2403c823b12be027460686e10106302ca7588951126227c3eb90fd0f961fcc0478ba32a325314335866d0af208fc5db96b3246243ccb8681770186070a11fc079046217749a48fad0d864da485c408f847e) (ReplayFast.packedGroup 6 0xba68fc884300e601dc03a93650a864d844d842bd80e6263c4fd93eb140d096e0ab83ec84135cd4104424b9dfe3d2c30a8f3a841305ac104857500de149c90584a315020d2a104c209128e253449180710072259c943896d0bb618ec12588f0841313e4291968f065a25644a084ad0e2a00e44b38ff312a505ae0b5826b12e505ae104825b12e62574056807728d605ac49d426792da01c403a8267057a3bd477d86590c1e3c0a133c96d04ce01c403a8f110cb20c7215ec0710c22184c79f86591e11099e03b8071256a3bf212dc9730da22642104c1031431049e0d0938080fb016c36a8577221601f433281b100b6011c0938b69078a0fc40ea8b88824f01f40d8805b008e159c10481271681082608085f10412271400f8b5716e2075419e8b6d0c72244a104c5790be2082412d800f07962dc212dc567024d08262b385f1003e049e322851a80fb06c4597978f00b500be36184b9096a12dc0858143024e00ba02dc047196e016c5f9807d0412334a03ec05b17e6011cb108cb7036217c4332953d04b601f45b4425b8c8a104a03eccf50d22003a02dc04700b601f4b3988cc80fb016c288807d008e06c42f8825b003e1f7c0078b6318720cf401d880884b7016c65b820881e32ec4597803b17c9016e5f180f10c8a016a078c07d008e06c42f8801f001e2d9412d869119c5016e65b851a808f011c02d807d82022f0c08082df1789016e023810100b614142868a7680b7040402381b100b65e3c5ac405ba82208744498839008e04040d8807d00b603c459f8b5b2bea2902078c10100b622544228893008e05cc61880f114e905ce99a826721dd03c6080805b1072011cafa8bc680fb19942bb8047020206c437d930f0e2a306c5a380ad06660c04078964480b70cb4ae2807c808f016c0e2804680b705cc332805b0e2a4c3c10e41878a1a043462e405b972e2edc0b985670cca011c08081b100b6061c0ea8b52830f2edc2bb86fb06660c0405680f1021a35fca0a405b94d6224c41c86392a7a0ef405681a12bea016c07d809f2f1e2d320b9c04702e62ec4aa088930f96225431c85db0db606c40c3978f1685061e3eb86cb066e43cc78d970d156a44248e184b10f1605e20b9c04703aa321c6268d151afa02b2023c173057a011c0d88b2f0c7232dc174823100760c1c3139411112a20bc25688930dba06c459786cb030e0abc89e8be52c760872183c6911a150ba6a088895105e191c31c8cb70d960ba443a85f5291a2c02174c7110e2a322455c8c86857b18e465b86cb0cca0af416f8bf314d6225443a8715151e2ae464642bd857a0b7e36e82df09fe4d8a15ec665196e04040d88bf3282a1c4438982bd007630844868d24857b09f45c14173996e06c40b986650d3e0f2415e871305d22cc401d8bf085d3199434f83c90d4d0af665b8c6f18a105ce0d880470e062254449889d113e1f2c42c87f3057a0ba410e86dd17c62e745d88173125e25dc5f542e9857a06c44948b2e857b2fbc0238703112643f410e95a51739099e09584411515096e33281b10d965504a9e9207112a227c44b83c903be1f5c3f9825b1706315c1999549192200ec49c8d2684b718e41dc41fd866600ec658857f026a1b1435241738fae0cdcb86976321e605cc0fe837a847f19ac2bc8199052246f4114c3330ae2109c3ac812c841319143aa41b1847e08a40d8820904b6099c68f856714d6225466a81c5194101f655784bb028201f413bc2bd0649099e0ea822884b70824114823f036207546a74209847e08a40d886670d9608244bd8bef2a82225444b8cd5177e08bc49c8c04841308fc0d88208847f08fc00e823b0be207ba11fc23f0002096c36c87110cce2bfa11fc25b150e096c11f8bad1732199c3658711114a096c36c822919960cfc10e89ff178d096e11f866704b653541338505176d099e36587110cce21d445b87ed29aa5acc90885ab0439096e11f825b0002099c10e85670b5e38345324267976e159c2d78c1e84b71b6437f889321fa199c3888c65047e08742b38bb10487169c2d29210847f199c114821d0a0a06c400d83f7045f0cb425a84bb0282089c55b82bc845306c41148a79043a2fec5358895105e09d45f74229996e199c37d858329a906c60d8823b04f907ce05d827683cf0d4c44841b7821607ca0afd4751c25042e01685ef045e042a0add58903e5042e32f90130cc504262ed863d13c102ee0d680ba80bb057c9f3404f85fe0036943800d009e1c04328869c809f4654006810b00ba509c5509125002e084400c826b015a042402786d111be10a40ad863d1322165c5428d2e82b744848ca800d224a005c108826b015a042408584671ad647c4a13804f0da226442cb8625036e0e4c69b410b8216003202ec26b015a04248ca800d1ad601740868fc082174e1c5468aa125390176006846704d602b4084800d2392013c8ca8ea903ce40d2006c3c3001a459c9c386bd0502180c02e95e1019e07b202ec0ad232a4484027826b001a4e1c8b382e900ba5e6c1338331071e517c0ad82a724ae3a846c1821b04510426283810280bb04648539326801b0f0c0279195001a0f8c4d4811918d611cc02e802d075208443f88267054e064c6a58e2880bb0f0c00689a918d6465408c83eb002e0844183400d878609ac8ca8243068a096c2818d070426))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc4b640f7928e225407b80ff022a1f244b387bd00e201d44918667294e092208ac96712b2206c4a9811380ee01c4332937a81ff22544fe884501d503de07b834f02d903de44a80f70da600e44088895007e2114039807712f24d944c8895c81d701cc03b80ea81ef1f5c0398075127645344a040eb92b24cb44ae40cb92e605ac104837f020603dc4a380ff0196257408a81c501d625e419e807300ee4d9490796a881d701cc4cc898d124e261c4c2857f0cd20672065c0ff022a1b4437882b7028e032c07581492876044a0a4c147022a053c18d894701ee0cb403b807102923cbc0a98ee9029a4aaa0a9c07700e20de478c808101a636e20a4c115029e0cb40a4414f80e601dc0a7815519f5053e07586d1022a0adc378943b019603fc0a381138cb612fcac240eb81d604540a38235056e1bc407f80f7065a1b44037801500560e741af813d00de01cc03b81131a5202e467d80c91bfd044e09e8015014a512c14240cb822a15dc0758147056e1bc407b832d0196515c18d82ef0226059a075c11501d60cb40a78cfb02a64aaa0a7c07300ee053c0aad1c91bfd03ae08a8147046e0adc37880ff0da201bca1d865b2b0a03ac12f84be828f045415b86f101fe0cb43688325063e051c16a8155029e230c69491192892099a0aac0f701fe05548d5906103dd055608a832d056e0c7c07b80ff028e0b5ca9983250de21b44038807502923b2c77581552e3636d20aac8c300e2001c03a8ee51a52047c24483a5032505260ab92aa828f0adc196832523121bc4368807700e201d48378f0528763adc0a49073100e051c08140ff822a0cb407f4115928e045407b807300ea25044bc937706721f5c3f6837b2d66055414a8933034223220aac90b231623120a3cc6120e1045608a867b2ab90456376933b022a03dc0a381550e7601d40398fd10cbe01cc03a85e70bde25b4b8b8fcd0c2a143c7e44155abae1bb4368865922e6065c2a59154828f045437680f70da2051c32c955d22e617ec8aa4147822a055430f86ed0da201c403a94db2aba5bd40c7836b1cb63c1416886550d91045607b86d1022a051c68180f700e601dc03a8fcf050e19ec0ee41558da2051e0aa96b4822b1bb4368807700e201d47858cfb022a536c8b9854d0cae489208ac6ed00e201dc03a8f0b19f61b448aa8287031e17ec33d8dae81ef1b4403b807100ea096c58981150322092c7858cfb028e536caae96d5075a03dc7f34147857a096c1258cfb00e201dc03a8f0b022a051c7978b911999051e03b824b00e2096c0a38f47162606441078f42828f096c03880770496045467d8aa31e5e0af458981471d9e06447a1823b09de139c79c8f411fb23cd414d820725a62a1214dc07100ee4f2c2158db8840f01c403b80751e160014049860b0c523bf47a282c50bee081c77891fb27921f1478c821b053636e4774804301a24be215ecb13022a096c1258191228201c403b80b719f6051c7678f432a3e3cbc15e848d09de3ce215ec07700e23d0c1078f468497064408a8b1304b61b4403882bd016e02d4aeb8489090a0dc41748307028e4ee472d865b0d921bc4377831912da43c418e824a857b064408a8b1304b60af403a80711d72051c7658f0f223213bc78442e984b63ae40c8811506665574174923504c10ba6038825b00ea3c4c0c8955d1e1e2c4c1078f06857b064408a8b1304b601c432c955d057a1bc4377836d12da5c5c87883070496051c174430783225574589825b00e601c47708ee3041e3b7215ec65905790ba618e8318857b0644aae81151626096c36880712232113c694802b060e051cb6a8319063a0e2417482bd137d0ba6a6182e910a645ec2d9431d80e2083c79f84ef1da90c660388f311e5a13bc76643078322557408a8b1304b601cc0388ee11dc6083c76e8ec71db5083e3958a1d0af628320c8cb1304b601cc0388075041e06440cb8cfb1db219648b98596841f2c4c08a825b2c2644bc3688cfb23464ee42a680290d9216640388077016e123c24585e7041e25b208acb1304b61b4419b83070dda575c6948231022a0c6475c4307866e0c74589825b0da201c403a8307068a02441188eb91e1e0eb41a38d2923761bc4b30434784b601c403a847d28963c3477285ad02050d1612d8b13066e0456131834f0bba195408a430780e601c403a8d5b060d0cde12d807100ee01d41188f0a841f4c7c1078efc863b2c4c12d826302160d3c7bb430784623b6215ed69b1439096e589825b2f1e32dc4ac895d00e601dc389932d0d9a212cad5895284b7259c12d833709b1096e12d833300e601dcbc780ff060e0c741a782bd13d626dc4f493650afe212c45d94c5130a0adc9ba42bd868a199450989c326ea0adc15e4345868a32dc039807700e20d1c5018bf3265a0f249c143478d9a01dc038834713e60f24231881d296d0d1e039807700e24d942bf88491096207445d8463079226eca629375056e261a1a2c0731426281c4fd857f03390c76a5a8cb700e601dc50689f114021b3c9968843114a19941a78a22860f25e419980ff296a5e3c65b830705d2214c18e89e913e61b3c4528665140e5adc19bc25526890c764a3807300ee4d9442687dd0afe01d49bb89a10a26234a183c07300ee01d44df8a03176e2fcc3ed937685d301cc03a91f905d226f450693771349) (ReplayFast.packedGroup 6 0x50c1e9425f847a1bb45fc825f04e630440a1c929028509ce3768acf0de630542ed863d11de2fb212fc6ed159e1bcc60a8bed07a6304412bc5db0c7a23ba124c67b07a6449c0a1423d8dda160a08ac9b5022a08f478a41a5834a013c1e981a48457453c2db407ba926007203bc22b28d61bc48b3825700ee0f4c03d80391286136c633869d2dc225fa115c07707a601ec01c894309b608ac34a89dd049108ae115825f18ce0032115c83d00f701ec03b816c81ff205c07f41ff815a07fc560407b84be01ec03b822b0e2e179434492d329220f7c0f6422b84be1bc48b38077147601ecb7083d30da64d1499391ab022e0bd49e08b910bc24b943c7822b1cee22fa12fc07b00ee5b841e99661049101ee03d80f5801a3d2204ec36d007a5a1a03dc69d18ce01dc03d809d25ca134c3c783e4813b03d4382809d04af01dc03d8a3b0da64d14972878f04564c0a04ec0f505f2557c03b83d30d3a00e46838af3013903d603b83d300724e4438494fb013a42b41989668813b01dc124407b803246ac2f1963680ef1784659804f0da61814301828100ee0274391825704be09cc03d8277055a33b407a855319de1bb4617803c84ef1a7413b860484e7097c302809d04ae180c34e872300ee0a04659827304ef166c9c442738782156212fc83d0c0a027412b869d0c06013c84440778da64d5412f856f00ed02761a7978f0c0a00e402795c50c06027417c9121230610b434e93c92d6d027601c86f1013a558212fd40d04bd08aea068c2a82f712040bd41c38d2e1cfc450873c81e70bec03a8002819f08ac55f407581e62b3a027c04f28d6501c03a804f28d60b62027c04f019e070a027c68f088e4b94216804e84cf5e3c1e9425f8bc25ed411892bf19b24a0212dcd3f1391092e196839c849300f48b742478bce5d9433c92872a0a38c46d94241866601b2115cd3d1731083e139869684134f04856420781425b8485641ff82be3de4164840f0532373a099d723026606fc1b0801b065a0d741af97650cf2222c1fc844b0d3607fc8b48010826704cc4fa82070b6a0cd461d80eb113e1fcc44a800104122f6c1078cb52bba2c12107c0eb112a20bc1cd8bf48413218c0a6911b0bfe24f456081a7158a357c5614207966e2cc416f8b2e82674d142ef86d30dee0a04bb290e30e6e28a4099803d039e0b84677420181d6225400086cb10ea36b43898c0483ef0d243f3815683e71a3c622970a800b001471c419d800a1e920cbc0052bd50646002943c82df00143a4416b800a1db204dc0050135059e002876482cb00143b14157800a48320aac0051159054e0aa80011582078c0a981651ad905560aa86d50aea1c940b281d502ad05961998b2c82af199c6a941558002054e5ea885717a5053ea3b8164829b10bc43b4149941e30020a3d43708d50446393837f1809011e602804706fe300a023c35b02222f5c0238bff028719ec1154047976a011c38a8142808f0004446804682872f9433285f10dba1bfc632889516be218cbc781d50ea104464b5811103b6007c5b38cd1007219a49878ce8822304441c686fb27e20e140f782fb03b2050c58680471b0e24aa0a1cc591a8204745884115936a228c120900c81ab1e6c03580d5216650dc79490a52dce00d484e411395ba2c8c58c810d132e1604358883e81ff38fc74786151d4d03de6a48b1703f6316a079c1fb175103be85d86132145032e2408d18812b1b94a6c40938922207a03ac5e1054e4e742768423088e0bfc1aa81f280e70cb40a084bb0bc20a04160827680e31b3c963406f87de46aa002c0cb00e22254075807511ee01d403888b7112a032c07783770df61b7c37f806f067a5464a62866b000a182c3088073074a43c419d400580e2225406590f70f9a001404a80930ce221f48fd820109ce0b1a039c0cb00e22254aa0890e80df032c038889500ea01bc4b69541121e01d4039934525ca07dc01c80ef06ee09f448e406f80ea01bc1c2891c80eb01c444a80cb00ea03cc36f90f70dfe191c32580f71446279c01c8b4914f103de06580ef00e2225407986df0dfe192c32390f721aa25b42f38073116e1fb4a8c82e70cd64d24496893511162d245bf40f380ea032c038889521aa25b44cc80f7111629ac4c64075819601c444a90d512da01bc1c2407380e6250403888950f9a032c077807512761b7cb8692090dfe086c1488357123901ce07f807300ea03bc06586d929ae19ac03887ed01e503fe03880ef12fa22dca8c866b01fe259c2f09371074a0a04a87950b00e2225406590f709f201bc57e84ff134103fe03888950196484c32388fa81d71b7422640778bc6050a038c0ff00ee01c436a892b1246032c0d880eb12cd03fe03b8071108a03bc1bb80cb102a020c01d817312b903ae196912c80e301c44a940778fae03bc039807512824ddc78d830d12f224ec19a838080e3206c3de80cb0d9601dc038807501fe25642b480eb02264d1449a8669048e118443a829109221c449f28a2282271ef40ef8113124503ae075934512cd03ae08a88450fae03bc037807512ce24ec07590f302de250208ac8450fae03bc037807300ea259c07586d30bc207ac0f4834f19da25049bb8979061e1bd41cc411380e201d42df40ff9036044c4ac40f781960b3c06590d5190625b2077c8f10196251c07b801d21aa)) (q (ReplayFast.packedGroup 6 0x300c00080eb00a206344e3809b197e31b45e28cbd119a07f204dc18d03162ed408583331806000436c823101fa24fa02cc3392d2a0c3435782b5056604c43c691d71102055404d867100b2186a0c6c18b180603ac44990fd112a1f5c431800100a22ffc5e38bf106721a8433a8be48317300c075889321fa1c9c01c834f0316461c5da418b978e0146601818b00a204044fc80eb112a218c000978f17e231fc5f240519806062c0808001180207545f8805110ae2f920c5cbff268a013cb6d414da42622543eb8ffd029a5daa0bac3bd078a02a4007416b865a0adc575831f2e3e08d409c80b882bb227c3f988950fae5acc91887972d29054e0099354829b19ac0c5414780ee2ffa087c1e32dc5019e009872480cb0cfc15887d90fba225c3e788bd05da4d7a031d213113e1fcc10f965f2dd1015e68887c10cce2dd2025c0c30ce21fa4440816b0322015c1634023a4de2362009c06700c61b4c3908013008607bc99281cf1ca9004e0a3806300260534025806501f6008c36886d50b06018c36891c92aea0c0a032c06500c6004c36987210da2362412991c904c9012e031871f0e421b540ae80130e42043c13280650da61b440254147828e532c03140658046018c03280d100261b4c39086d108e227d4181414780c61c7c39086d502e9019636a80630e3e1c84032410fa392018a011c0630026008c0878147029b10cc34e4147983a365a087cd9d00461b4400786d5021e36442088146821f008c368800f0daa043c6c78417028f14a46cb410f80c61b4c36a920480471b4c36886d50046128c0078d9d07c6363c33c837480cf004c34b406380461b4436a8063152a3592031c6d10daa160c2518e9480471a74009c0630046004c36986d10549018e0098a308047004c00786d30da2018c3b58d6901a6229c0338da500320ffc6d3802308124c446d5406380261adc673956e8047003c36986d51b52101c53f401380c6008c00986d52b8245146ac409987aa34ca032d1c90c5d018e0318147021d018e0318e3d035a026436882ff0002361438f87210daa0534b06818d1b020194056414d9c7a1b4c03d40998daa1c7c3698721072e063c03d960c80c7018c71e81ad0da21c7c36987210daa0bc40f782531aba49cc31740638da21b4c03182f104a5018e17886d10e3e1b4c36a81ef00c633fc15183f90726260c6758695013214b46c441478556034c537410f8d6e5bbc62a40f9816a02944ea40658e3e1c8408f8d69228612f2031c6d30da207bc0d1404b84a635da00fcb7b10e9003e00f8bd5001e02b40ed84ad0a0201dc5ed8ff317a5007e0328bdd001e52a407c801f178202b40d0806303a2012c5d7406380c6003c0328bdd118e2f82025c1c500c5007e025801e81f3040c007406381f22484007401f801e03e400f820317b5007e056801f17c208745cd806310ba07145d7406380c62e6c10e80f9003e2f843728bd5001e003427c86d113222f5c0a6857f09e2211c416844121fa1ae43964063801e018c07ccbdd00cb043c1348ac100ca085c3058bc1001e01dca93832f054e3afc0a393e30fe101965608377042e0194199827280cb003c03b80f917b60ddc370821702a608145cd828500ca246c4574285929e09de0178262840b003c03b80f917b60ddc10b801f058607ec19e81a9040a2ebc15788dd0542052a139c00f0da216042c38083015e2f5a134c00f00ee2b045ed863d0bb6054c007807717b6077c0ed891b1f4d085e007807702a6076c5ed8ac102122cb20a9c21702a5007e0078077003d054e0a98be107a6007a0a9c153165a085e2ae83ed001d06e638d93d311da284445c821710de18620d4c5db067e0ac437081fb0c7a06a410287cd0fa22ad443884eb0c35054e2ae800f02a60cb495541539582003c03b8bdb02a60ddc032844282a7003c2ae86d122ae2f02087c99b001d012ea35800e805f022c046893f056e2bac9ba91d1027a1ce2007c1b917b6007c5ef802f0202043c00786d5053a240c5e98bd503b624da017cbdf0372054c13480eb112a2f6c00f81db005e0bac0258b6305122da2025cbdf007614c46c6830318e900be5ef81b917b609cc0a9826901d6224c87e889503b62cb419985312816012c0178107289e0874ac88289086e44343ef427397be06e40a980eb112e2f6c36581db196e246c427415382a62f6a134cbdb0362054e0a980ac84bf15e409641b984920222007cbdb001e24ac03e414380b619ec9f881c281e703ac44a86cb21ae21d202dc6b500b6271c02d803901e6050c37981b917d60b7c60741b981e6069402d81710d7a1ad433d82cd0cba06e425193e504d215d42278725005a38ba0dcc6bd059a089402d80f3037206940b88b5f02861bd436b86b514fa24ac86b823d11c6446c9e28b9c847b2f2c5d2892f177106e631f888d003d03ce1ad86ed0dea1bcc0dc80f3182106e6376805b17da1bcc60a81430dea06e411e8bde81e7305487d80f2847b128c60a82fb00ea0e9a0a1c05b00721bb45fc8bf500b605c435a81430aea442c00f8b730c8a2d7c217869e8287223402dc6f504be016c11e86ed29d209cc37a81a50d7a0b340a1822517fe2e945e5892f139a2ee2139c1430dea1b5c35e9179112a225c42282730d7a19ecb8c42738a6a06946898c5b198624e416686a9044a25ac4978bb68287) (q (ReplayFast.packedGroup 6 0x3b636180ec82230f64570405980b2180206cc4fd001d033625785650ff102e61988066812f0ccc0cb4027a84e149c0078097042e087c50a8027043e085ca1381110b8a163c2c880970a4e148c06c92c125724b2c01680190766547450f86ed03da579405c8f1f029a45ca05cc00f08b61fc4056882708a6383a013c21f042e044404b94270a4e003c50a80b9004e4ae205cc283022216442c780b9019a087c10b94270b8a025c293800f0a46285495c802b2a3a082210fd4270a4e50dc08885c500d2507400a82098412058a088c1110dda1d0404b8a1f070e5972088d55d0dda1d0404b94270a4e003c088821712de285210bd4270a4e148c10b41118dda56cc50f82d10221025e04b8a1f03220be204bc9010dda509c2e1955d0d2601dca118af927ea025a10bc07707c50826376857519c20ec2102cdfb0a7639f2101c24f00cd07f613383d083c716d400441db82e20022009c013221503b600980ec83a7004c48c41d180261dea0e7c01313210726009967e8347004c34040af802602ba0cbc01313ed064600983d6831f004c950418d80260bf20c5c013138d06060098180830f004c3154173802645520aac0132e95053600997848293004c7d041478026275a098c013142d044600993048213004c8fe41038026074a080c0130d9103f63668e1c81cb29ac8b681728183156c49f8231018227747d24057806e1bec02b81430111015e01b978f268a004c1e980390bc24b948b78281007a49148bb856f00ae5d0ca1291b92159015e8b7803d007259a410440378042003c02b86fb006e0f8c0728515078e0402072c037173e004c37d800f004203f401b83e300ae0c040a180e500fa0cf4217908b12560db207ec0370042050c00786452cfa1c0c44a8bfb1b622fba01bc00f0042191408481032426227c3f9889321fa225438884c101ca01f42d1811101fa2e7401b833d2a3211ec0568b2f12a2147cac089a706f622cc0cb85870ad5044600780210c8a04240819213112a218c44987cb21fa1f5c072975f0d5e071417280ad172e0cf48ba410980260084072807d138e042433386650f7629140e2818716950426009802100fa05c400480e5001e042449580ad1762061c5ce41098c8a0f142b1869e8207015c01081c506da1bec18080e5001e19147bf909482030c044a540e58042003c322805701fa142436e80e481fb004c01089c700f9039637e8ff7112a218c5e183c51a4617fa010c05717962e9405681871772004c6e88020817f4cc4041409b971e577458f40218286304c0568ba5001e1a1c0a1809b112a20bc0108bf5166e0e6c5f4402180ae2f2c009800f0d0e050c04d889f0fe6224c87e8895105e597ca8c9521298a0a443358199034215e48de822900122fd427889c70041026e9af8c3280af003c08081a518262b2c3259213112a20bc02b406580260cc4153846513ee002202bc013066227f44fb8bf5001236645f44033867a00cc8358244804b00947f5404795a6397a004c057178e011c0888008808f019405680470012003404d852b180a2e84081885d038a2ed204dc26b0011014676b800e808f014400480470a4e448402380090a4e0034b2c82f8808f2ffc20280470e4e0024032809b001a13e429281031e6e02b45f886e31742043425684f5107603945f2409b80ae2f1a032c057178e51ac004405780ae051c004405987b20f8455340578026015c0048111180a2e8456380592cb2003c3248063176a01944e38b3280cb043c3d68d2c80c7004c4954059802600245638111180a1c441238c010c7a0164599910b2f1e15745f283ab17e101660048ac70222301438895cb0211015e563805705860ccc02c860b029e18f40fd80090222301419e83772f1e41741b68fad04622fc45f290b90cca0f2433582e280b33004004929b141d015e59982c3158e1ec41bb800905f20522028c07700130024602814304ce2ffc00480471806014431f86db0dfe2254431861717c901460048c051806050c02b8009180a050c1338bfe8013300c004805900c608ecb6e8c590136324c0288d412efe2c42028cc0300b20144004806304765b7404d8c5919260ac465f833d21c6089403283088137004c028805918060024031823b2dba32fc62c833d125604c2031c01300b2300c028800900c6271c04d8cbf18b234ec19e93308137026c031805100120d3c2f096b72a160bec0478c2315c602fc64a80028137004c6018063138e016404d833901fa04c69988d3a81fb026c6018009158e023c5d087571801026e02c8c0300a2002465f8c3115da023cbbf8cc080c70164b6e8b8480b3004c601800900fa271c5998c0300a2002402c8ba1178e2b1c323829503c6053403140598026300c004807d12562ed202bc1d51801002660180eb113e1fcc44990fd113621c444a87d700020b0c36c80510136015c07e8b5b12622d348369231008a48440bb826f018611ec02c816719761e1c00481c902625bf207ecc0301d6026cb6e8bff01fa22543888b5f2b01015e00980fd0136300c07588950e221b2c4958cb72dba015c43a40fd838a01445e3809b1666300c07e81d501d6227c3f9889321fa226c43888950fae000416186d90cce2ed460080ad1a5a41b49188045242219b4903819f23ee05dc149805881fb1c9c1e78bfe8137004cbc680130316) (ReplayFast.packedGroup 6 0x2c402280050042017c37d8099015e007417d90e31ba65cb45578368815f02bc1fa4099815e02c40f780b1008a050c00286fb0132007487186791ba60894b968a29171a1afc113823c800b001415b85d7015f0ccc03385711ba5001600286f7016202bc44580630b0902be37b85e702025d9490e9105088212ac0758895108a011405782510012567409340af8dee179c0809765243a441425580eb196e04d409985d6800b062c0588129000a08742c08143016202ba002c0b101d6179c37b8101095604a40a18cb7008a0f5409a889d10b2225441780010c165d942a8937510ca08742d994d3000a34d468e84590989001644e88590b6e16cc0628893107243f436c92bd233609ecb8286711102001427a4135912a21140228009150a20c429e41298bce1bdc08084ab01d62254422804504a20024ace97650dce1104093ca850a7903c64838b7a818f42dc2188a0a8163179ca4890e30502023c92240af808a304a04fc045177102766968b36812b01145e54065808a1c6c032407d808a01f46a68d2d170d01f60228e0d034245f45c740658ace563457382431969017e04a805f069e02549a293fd00e6017e37d805f012a23cc0fe405f808a2b2c0a18ad100fa168c02f935f112e2b1455e8ae9196e1b2c4278ac3268a4d7c44990fd00fa19a4556806503d207ac2f08135157e002412f9210812b0114565407d843a011420d405384920252025c09f00110116058804b008a062c03e40458096062c00080eb112a218c02981df015e031c04e8bc300a6077c00080eb112a218c063809d02862fbc02980c7000203ac44a886303be027402580f1043a1444075889f0fe62ec48348d4724620114b59823f001103c60258333000203ac44a8863013a08ec18282b7007e111407840c7800203ac44a805303be049a029c04b0316031c0a1804b122203ac44b86cb0012014c0948bef0d9603ac44b8053176202bc5f1803f17861444834412984ee012a063c097009502be00e804b065e031c5f18665025202bc0a6412981d622540ef8001018e049e5f1864f05122fca063c1df009600040758895018e0f240a18bef054e0cbc075889321fa065c0e48009007e37b423240c790c617f42ff85db0cca11b45f540b1af1e012e4fc804a80f3154c004407183960022025c04b27e204a2025c04b036202c40638b4f00e22edc1448b4a80e3012c0d880c7169e01c409380eb112643f405881b10d962cf488d8079048621d2094c04b0362049c00080b110c6031c0a1867b0dea0d9c0e881d5096a07740aa9717059a17642f783bb077a135c597404b824e031c02581710dea068a093c0c70be200dc03e80bd009502c606385f1112a22dc075803700fa128c4458575017a576c054941109f2173caa08579057e29c48bf40a98aea019c25180a90a42247ca4a91d902b24dfca3780b10d86497432e40bd828605c48758221292a121ca22940880e3031c03e81b116ba03ac5a780bd16b1012e88d86cb00960754056812900e22cac5e18127179904a63658bef167a305c093d5412b52225c0fc4071818e01c409380a9123e52541de81990af254f447c8bbb174e000483641278be2003c01b86450a3e0f14075953d220622544498bbb0fae43f41724071818e2cbc4a88bb117d60ce4aa08639240e56a4221906d02f2244c1b781e503c2066c0cf84a308f619bc007815d02ce0efc15a816e8097446c063804b17862ec45f78be3067201c40078645038e2b0a038c339094602b40bc85190002191c31c841d1739012e094804b178a357c1e4800f2a7a222c5e6404b8e22031c36581270fda1fbc3f98875112e01c40758bb300962e7a094c2df17f5049e06381290002049c6d68569166104a638885f1006e222c0948bb3172e2eec2b4955a82531a349184127818e00040758dad112a224c2b4886321fa2ecc4aa8339242248c4022906d02f211ec14b829302ee128c0ab800f1102185c33840c780c601f4063821d196e157c0049301187608ba063c2010cca018c0d88b77040217c4522820104120024031807d01d6227c3f9889d10b21e0400082c3060a3fdc28e935b286234840d08127018e09b41158129030615f40fb420980c601f400085f10b6a41947fb8e1b14890806031807d01d6225400081b10d9636b443a8713001230ec2da8a471716386c5b041f9877a0f1449c800f294600220e3d213113e1fccaee8b2e82f3401c6d68913033215748d840c3858630b4655409d8cca14fa04ad345281a0274039c0732db9012e19e86df056208040fc87cf2e1a0b2c45480c3012a221c3ea82790fba1f5c45e87ed233648c423d804a81871b7c0fc87cf2e1a225c37f833d05620b2c9af82010b5e1b2c06184e72e1a395c10d817881870cf43e782cb0e3214dc29c8e5711f221e4061821b0246071c4cf879d2f5107e619e87d9117207e4185919b0a6e0022100c33d0402002410487d911720c2c29b919a8413080400482b10dbe1c6436588970f9e1bfcb86860d0c2221e429c809484030ac419e86df0e321b2c0fc88970f9e4d7c37f970d05961834271887883f30cf42ae87d911720c2cbb5919b15ca04ac11285790cd622220bcc2b1067a5c3416581f924620df40618123133e1e543c991fb0f0e22140bc84e7214107e6158886b0fd507b6004871303f105360a18b5f0401)))) (q (q (ReplayFast.packedGroup 6 0x2fc2ed8027043a007c03d85670c7a1e9a01ec0272f1e32da013c027011205c4013804d00b65afc33d803d10e64cec85c804906a205ca026c67b02e200242b18027007200046b693f1007a0cbc19483910346241400786bd017e1a5432e84911edd00f60b880090ac600e4000867b009e1acc345803d009a02fc35e805b0a4219746b6800f0882024ca97404f8cf605c401c81d1009e016c882873f03460d641b18317046e18d410a81d3017e07bc05e82fb203d013e33d81711ada013c882873f0622068a027c17103a219ec35e86f3059a197405f90f122320c040f8404d82e219ec439803d0d7a016c166865d0ae64e4c10196ca807b05c44b586b3216a5afc01e402f80c608c449490e3017e01342ad835f005e46ec13182a913ca4f8406083cd0cee17b43308ca50896027482f402f809a156c017404d8462438c05f804905f60a2c03a800280930724197978f009233dc299806d00ce013c7c0809f1d0101260458049045a035405a9407054e02ec0f3832f00ce013475482ff00b901360458049045a03541538255012e013404880ba81ab501c2c940c98cca022204bc04904aa013c2634049865e0a9c027826104ba012404b81b68117013c153832f00ce0324252808b03660372064c0c908d5031e03e80c58076087403d80890dc6159c2c09656800300046084075800201d205fc001182902f6000825281630004b1340af8002326204fc0010d55027600087b481370004651409980022de204ac001185102360008974811300045f640838002345a03ec001179d01ee0008bbc80cb00045d4405f80022fe202bc0010ca5014e0008d50808b000469c403f8002323a01dc001183100860008b3a803f0004567401d8c76003a008c13f0011001625a80088003004401d801f003a00040028bfb17660084075889321fa062c027808313da2f12002c01d00761bec1e74001803a00e402280eb112a20bc00084c1003e00742f08005268a2e54a06803b00be1bec65b803f0a22022402786030572382cb5b8101049a04ec0634045803a007c027805700be01143208005003e00742f09345172a1bec17d96b7049a062c301821d0a22031a022c01f003a17840029345172a1bec17d800300765adc126801106da017c53890750436425201ec22d0cfe42e200ec01f0666004401e9407054e073c00e807b021606dc75a808d009a08b419581ad03e500f6022803b1826007c0c58011008a00f45db8ae70b0200440228c71003e062c0088bb7008a239c0d08a6c807b007c0c5804517960ce405f401f807a00ec0228c13007a00140228c0f003e00f4008805f008a5dfc5dc401f807a007c0228ba4807b05b4029801f807600440758895105e019400f85e12dba05b401c86030582198c32f803d0ae232dc1de866b066a426c13884ab14f213145fd401f80760044022886500ca03ac44b86cb17d2007c5a88c8501cd007e01d80eb112a0194008804510ca27d400f807d0129007e02286cb193a007a03ec0eb113e1fcc02f80450139019637d803b079e07bc2bb80b900ca005c000800500be01f4583830301aa289203ec6fb00760f3c022801100ca03ac5578ab301520024ace80f309561b0c078821c80cb15dc05c800100ca1bec18180691cd5019637d803b079e0114008886501d6227c3f9889321fa225402f86cb015208740328875148a027c03e8094807700ec03fd3f108a900ee02b81a5002200ec05e827c80775e3c0a14011865a00440d58142802300441a7899c806f5cb4108828b2ef1004601b8011000a017c37d803b13ea07bc17d807f27c641e203fc037007627d437d801105f607bc002805f00fe1b1c360814920f101fe196831f06e60c947d6828f028242e201dc03713ea006c00880372dc2598401d82352da639c447a8a1b05221bec0228005153a017c17d8a211cbe53ac62581c5031a227c0f687f316f619a45e5965f168900ee00880372dc25984b698a1b065a051c002805f008a1bec18f832303de0bec36281410006197c33183cd0b3a03dc34981c101ae1dfa01bc011065a001402286fb029e062c01b82a705f600ec001800901ca03da01bc23111ba01fc01d81b680230cb40a380eb112a21141968851056e06fc01b800500be011437d80af01364f8c11b80b10ae20504b9187e3066a02642bc812d0022479c1c589b881630114002803701d6225442280af0162026c9f182b7037e1bec5428099066a5c7c09c950c813303ac44f87f3008a0262058c0eb113e1fcc02281bf065a214400a802b04962a1419a8099887a026204dc0eb113e1fcc44a8845008a06fc15b8037065a017c192831f025604f40a083350012026c335865f0cc23c94361844115664cb45c095dd178902be1968851056e00ec118802f26ea0024a9991bb025604f44f2867d23a2251433086c315661104ace932d0a8234d42bf8bf2806f0cb402f800f0c96127401b80eb10a2226c3d780af04ee00bc0ef91bb0522088a057c49d006e0adc002832d01621af42f78c8b187a02bc24e8037037e0d7410740b1893a00dc0df80af0cbe08d410740af865a127401b81bf028e07bc42882b700be003c32580450cd619f40b5809b066a5c8c26e8a852912069c81b409b81d6227c3f9804504e2026604d8cc88043001402f8b9f17665dfc5fb4005808a02c400280211116) (ReplayFast.packedGroup 6 0x48a47f84089824a04847f88e65234a3e8a041d12100010206006833318ee099203ec00d17a101eeb73941d009501d600083a3000214948908073801a0be2032c33d298a22f43f984a31b25015e3328c4880335b9c988806b00d23d7c7b180a5003203e41fe8f6080a7049c02b80f700a5015e02b8e8c80a30ff402840579d0e14ec6fe400d8002015c198800d141e01b45f586f1173a0e54561400d8002015c03280ad062608744fe8be3007a2fbc6e08581095a254465b800d09f20bdc5ce810d08a2456cbb8846f10820d041a187832e1e0594410849680db1c240004057807a015c4fe800f00e601b45fd407380ae01cc0368c1280e7000402b800d09f209d4416883900e60004a35806d175501ce0008065015a0c4c10e95f50251015e01e800100ca02b4a3583832f3601dc189821d001a13e44fe813702520a342bd84b100ae04345cf8ba5037a2aec7588ba680af00040f78065001a13e47c38fc31f26069c02b87be80db00040328313043a27f465b800d09f21a3cb85849101c5007600e8c7e80cb00044fe800d032214aa030c0f11279016e18a805a80af184410c945305e6015a019d1ad0065017e7168e2301ce3892024c0491d3a39fc0738e888093012407580f71cf5012674280f91d1d011609380450092014e0308e00809303ac10240459d3603ac741403b80ea0002019c0b91cc500be507800080432c6428381128017002c2158e5e803703d4000400f80ee000600d808d013a027c00d800f015202c4022803d011e0002007c04901260264007802f01061c4c0108000805f02c40498099007a026c00d8005001e0004aea83bd00e6003c0408088804302240368072803f199402f400f807a00ec04f802f004201ec022800f00a6179c05e801f00660192007c0ad01ba025c04f80c5000202fc3b5947910d2203c007407b816201ea022c04500f9031601e80c5005e0082062c01b018a02a4058807b01ae02fc0298089000201b4056803d007602c403d804500fa0ce41b680650602422c086973d02323e72062c03d0162011403e80010cce023e36680c480bf01b47fa4055800a0152022c9fd003500fe0599196803700f4022801b013653a4047803b00be08742c1803f0afe0334044403f825201f4022803f025a00f40178021007653a40478cb70e2221d43f6812f00f5011602f94e9008a0222097cd2d003d011601e8044825b0cb4a2f80b0825706d463141298662032403341018b0e28e205cce6b01ee3992057ce6101f2398a039c0bd22690186749853b1d35014e18280930bad011601d8569011e0114031805312c219ac2ba808f020202e403e817f221d014e017803b0dc21b9405f85d700c90116022819100f9011619c806300f500fe047807d019215d4389857729d2014c044803d007e006c0228061176e02bc0664061867200ea022c061007500fe2bb94e900a6006c064803f178a011419c80618aba22bc75e87130aba229487e88af0d460182029c03d0aea014c06440618aba0184399866b2f21006e049803d003601cc058c1c500c6000465b8583043a02c402f948d105e00f4abd803a8037245400d405b80b642a2085c10b1ef1049e7528e971c0904467098e1101ee3862085c0f705b902567d1811f1fe1016e858853b1fa500e601c824700b501e600a96a7038a035202ac0c700f100e602d8039085a0f7421084a5093e128c88a803d025e0a7c01483af198e27f417d80ad023217241cf81bb089233cc0ac81890642025472f40398072012600080f1003d00e600f803900b65c046839491222a012402a81110c621a4c085405580b604bc0e680552959042e2ef94f51d89012602d949107c20124342405b821602fc093810b017e0f6c02d8000824f03cc00f410b824e01d60858075003a2b32085c0f30215049e2168707001a3752085c0f100ee303a081c52f028a1c22029c5870af6014a041c55f0ac6020a04bc0890072000404b80b082031c4438981db0075015e2028056801f107c00740f9880e003a07bc40f001d03ce321800e81e3192400740eb882a003a073c40b001d039628b800e81bb142c00740d787e6003a06ac535234500262ab80088197151400440c98ae20022063c56f001102ee2b68008815300f405440ab815603e204ec07703f9024e01e802f812619ac04e802f0bb902760c5821d013a159c044409d80760274a92804900fa01ec0c5821d01760ce40478581115d03060c5821c8127062c10e80890ace02ec024807d013a5494000803b0e22023c144809281771b8c01d40938126258204ec34f00720274a74808f0092031a04ec08d03f9023e04e808f013f0324000408f807a00ec03e808d03fa00e42f0860300be087404483bd0cd200841a7808f00f602fc19c809f231e002204fd0d9116e20bca6684f0813b012401086690111025e01e8174812722dc19a83392a3201ec49f806481171bc498891668103159c10e407f80ee2f2a03ac077159501b61e2800e80bb1034007404f978a2cc407e8ac4807b013c03f803c80b718f400f404f9952009c494804f06ca028405980a706ae1a4c0e187430d82032c19391470101013e027964d0d7a13b2027c3571396036c640404d8206056a01ec37f0112092425080bf00025494332804d017a012401e801f00ca01ec03e8715223d013600086650942)) (q (ReplayFast.packedGroup 6 0x515c00c401589aa058c00a8e2a800b006c014807b00660014038805528ae44c401184d50031001600280c70b4600e42d1803300f6006c01480c7000a00dc01184d5090e167c0ca8019803202b201cc17b010900de2459131010900ce2d181d7005200cc038945700f6012c01ac03908b500ce02a9131002201ec00280c7003600a42d180c509aa0174007804d2f1e00be027805e8053168c09d81370d3a5e3c0734019805200640af40298222042ca3a40018022182c3358697000200a49f1802f01da197a000c0330cd61a5400880010c1631a407f40338cd61a5c34a80db0922004405680c5019a13e401b860b026a00fc04b8cb7006646f4583803504b2087201fd717015619742f684028077035c86e4037814a00c406b80f30c1619ac00d8d091d1e4c44380869a806300c4062800f00ea033405d84f9013e095c05c40358cd61a5c34a860b0e4e0cd4395905f069a0a34076865d0cbe032c10140338cd61a5c393813d022e09fc01f825b0e56417a018c09d05860042001c0e9000500be16d800280530b54001402785a6000a012c0c50021008e21c80488043038c58d40199bae03dc6e74017a3d2087200ac0c525ca4d14a068058802301cc001400b8116000a003d437238201aca65941d014226ca001c08d0106005c00381192e820344017803d0006002c08080108017000c00381190056005408d80a725065d04017803d2126092c08640038106005c0038119005200bc08d80b3042a000c05a802b0806005405392832e82034401e800b01de092c008857b0245005e00780070232524c00a802f2e4a4a0c01e836915a20244017803b212900260228008802703240094007805e005c10e8007013a02b405280a9004e047442e80370131001e00b80190062087404180bf196e001c55d808309f202b40d085b710a643f4a628040800f005c00c8031043a020c05f8cb7006600840038bf68043020c05f84f902fa0094533871100ae57e2003c017000e087401080228067005c00380190062087404180bf196e02b42898855105e3f1c07d8ad51cd200f404a4031802e08742c080410047008c013c0cf00fa07640014023800e008c013803d182e04746be8037177d009e01e8aab023a0a2c01b80ae804b00f462b4023807a2eaa010c1fb067a00940014019800e005c01e800f003211745688711004600845048031004e32dc4138875202e22dcbd781bd2b4a03e2013c03d004d00c6007803d07c6009e0e280b1008d0086007978f07c60082011c019000e003c04181ef09e65e3c0438021904e398200cc017001e00640f7978f0225006600b8007001e28941098211016e341c01692ad00a1001e04183b7004200f40419311006247248e08017000e0064011870101a6000c21586950262004c064828d1b92459410c9019006a3bb200cc5d50105001e01080170032001a010c00f2392010c0f79275066623fa00cc0ad007a020ca6580eb026e023c036818504261b04b8f812f00160082003c0ad001e020c9888031239247040b18027003210ac00380331fda3fbc01a8ee6800f3d8400380351ebd00ce10e811f03423dc405e4019815a020c8e08019104e3e7c08f8fec804f470405f81c52ece309c03540258516397a00bc5750106034401380332622532ca1b870100d64704b7b80691ae65074a0d8163014603840958017065a376411c8da1022a030c0128a428067018c041809b01a2009c01985c30b9a037406f8ad51cd23794a8e84ef2566398a06ec0270162397a057c0df1cbd00ce09980af0106026c0688103006502be018808301360344057810308024b0409080b7016a506c06e8a0a826704cc0138063008d04ce01380630161016e2bc858700b504861088213005a06ba047c0e1011d030e0618121189d01be037815a81d30b4c0c3408b826603a2027c141032500060458000801b003402740c3801a030a023c00d008d0506006862c827f0034103413d801a083a067c00d019d04ee0068d30827300348b14137801a112209ac3a30001021e04380008267003409d4131801a4b82097c00d15a504b60068ec8825300346914127801a052a092c00d2a9d048e0068980824300346164117801a4f02089d183000104360068a7081bf003406f40f9801a11d207ad75b000103ae006971a81d3555c00040e7801a45a2071c00d2da50386006966881bb003409840d18a4e0002066d167000103163788000817f149400040bd801a2bba05dc00d178902e60068bc2816300341b640a9801a2f32052c00d157d027e0068bca813b00345cc409b8a46000204cc00d1759025eb2c800080ef091c0004057800201dc02b8c52812b0034394407f801a0004078807e812705440334091801a317c55f408f801a4c4a044cff31585016e05d85ce808300f45684031815a39940188ff1008242bc09181251f46478c7b140418002023c04480310a4a287c04880951ec60104b8e951d224a03a405284db00b60042048d1c90062478c539408f8062023a044c00100620224293808fa83a01a40358f63002a028408b8094806300c4046d391000100c6000800d01a2472491491a5299649dc89281f51ec63e8c80d80170062426409080e1215e149c21584492e3642cc84f820d01220e84001908f1d3208640ce4089800242bc64f80891ec6485c7d181231cca) (q (ReplayFast.packedGroup 5 0x25c2518abb00b60192004c003000a00f45688ac500160872002c0050012003c03b8c0e800b0024003860b001a087400d80d101e6003c06b8011166e0a546848004802334241208e8e801b000c004800f17ea00f46098001001737040564009800600f403b800900162fec60b965b001a02b407280131066219c0084013800600f400c8bfa802300745f7400d8006002401e800b17f6596c00380131679002e001800901e201dc003800b00222cc45fb800d293d00460058009002202b40788077000e596c07280131672176c3708001002a446c2fc4015800e218443490fd106a1cbc27883350672078c594401381e20184006c7ab021d002e001800901e201dc0058cdd000602b45fb965b01ca1c44356866517d5002e0048011000e1c44078800b001a0cd419c801f127e2ec2006c001000e4f4c45e87f3015a0df40d080c0801700043708007001203c400583390371002e001855d02a62ecc2b080128013004400180090e22002c03b8007012e02b465b821d001a03f459c80011b81002e00580ad004a033400486e309f2000c003821d034232dc009857b0f86298c1f440098006009406684f900ee00f45fd8c170bb618f44778bee800f01dc0528007006202a2003c007001e027a003c003014a01fc00380bb0be204a4b2d81ef16a9001e01e800f014a027c00a80170006029404f8077015218f405d8007004220cc4338008800f000c05d8d09000d00560018077015201f409680bb2cb6005406680c50d821af4276809d024e06a404c4021800602ec27c801989e2004a00bc09f00fa006c00ac003017613e40688cb7043a55ec4178a690171002663f80b8800f036401d4005800a1c0474740059cba1e6c8424003838a00f403a80030022031407a821c8007002400d80070b460014014800328ae005401a97672c0a08ca00ac1050029000e2d180290aee002400d800700ce0ccc001801702c6394402e97670d86180c0f7802e802f15dc00d806709aa134408381610022006c0038029000601742d18577018a05a4199800f031e00ba001c0090922004400d85770b4600142af871309f237bc1fd92b3005a00ac25b83b51cda180cbc7806f0006082c09289d315a21174504857f002d0056b0280d48013006c00385770b4600141468015003213540498008803300640088577000a00a473683ff226e02d409c80230c9a0082011d45701aa060415d97a08033003c00d8011000e008c26784d5005200542bb85a3000a0a34062804d0066515c0ff877f004e04246b0801880670a340294019818a15dc0268023010204fc03c83e6802b004400d8007005244c401184d5002a) (ReplayFast.packedGroup 1 0x3007a003c0008005158a2b2c568871101b212b40444001800a001c01e8ad100ee2b34000800901a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35192 : (runProg 6 (evenMask 217) (s35192,get4 s35192 0) p35192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h43 h64 h76 h78 h84 h90 h102 h107 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35192 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7492,(R u1 Z6 1)⟩,⟨Z940,Z4587,Z940,Z940⟩,⟨(R Z1816 u107 107),(R (R Z5392 u26 26) u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2596,(R Z6774 u4 4),Z2596,Z2596⟩⟩,⟨⟨Z247,Z3823,Z7701,Z247⟩,⟨(R u71 Z1163 71),(R Z4842 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5530,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2856 120),(R Z6859 u4 4),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4140 u84 84),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5138 u84 84) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u43 Z2246 43),Z5700,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6969 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4318,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5271,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2407 43),(R Z6226 u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3437,(R Z7205 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7531,(R u65 Z27 65)⟩,⟨(R (R Z995 u4 4) u28 28),Z4688,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1845,Z5421,Z1845,Z1845⟩,⟨Z2652,(R Z6797 u4 4),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R Z7750 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z4882 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2064 120),Z5580,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2939 57),(R (R Z6879 u4 4) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z550,(R (R Z4190 u26 26) u90 90),Z550,Z550⟩,⟨(R Z1496 u125 125),(R Z5185 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2279,Z5761,Z2279,Z2279⟩,⟨(R u126 Z3206 126),(R Z6994 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z777,Z4383,Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R Z5319 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u107 107),Z6614,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3501,(R Z7250 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R Z7588 u28 28),(R u65 Z63 65)⟩,⟨Z1082,(R Z4771 u76 76),Z1082,Z1082⟩,⟨Z1871,Z5448,Z1871,Z1871⟩,⟨Z2675,(R Z6817 u4 4),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3911 u26 26) u90 90),Z7771,(R u7 Z338 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,Z5627,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4259 u26 26) u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1571,Z5210,Z1571,Z1571⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨(R (R Z3260 u125 125) u128 128),Z7023,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4446,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R (R Z5340 u26 26) u90 90),Z1717,Z1717⟩,⟨Z2482,(R Z6733 u4 4),Z2482,Z2482⟩,⟨Z3545,(R Z7288 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R Z7616 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),(R Z4799 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1948,Z5498,Z1948,Z1948⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6840 u4 4) u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4027 u76 76),Z7831,(R u1 Z389 1)⟩,⟨Z1378,(R Z5102 u84 84),Z1378,Z1378⟩,⟨Z2188,Z5666,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z6929,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4286 u26 26) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1592,Z5246,Z1592,Z1592⟩,⟨(R u62 Z2354 62),(R (R Z5991 u4 4) u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z871,Z4506,Z871,Z871⟩,⟨Z1758,(R (R Z5362 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6752 u4 4),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3608,Z7408,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7503,(R u1 Z15 1)⟩,⟨Z958,Z4642,Z958,Z958⟩,⟨Z1820,(R (R Z5398 u26 26) u90 90),Z1820,Z1820⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6780 u4 4),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z271 u14 14),Z3833,(R Z7728 u116 116),(R Z271 u14 14)⟩,⟨(R u71 Z1171 71),(R Z4848 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R Z5541 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z6864 u4 4),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4162 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5150 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u43 Z2250 43),(R Z5711 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6975,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4332,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5293,Z1638,Z1638⟩,⟨Z2429,Z6386,Z2429,Z2429⟩,⟨Z3445,Z7216,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,Z7536,(R u65 Z31 65)⟩,⟨(R Z1046 u53 53),Z4704,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1851,Z5429,Z1851,Z1851⟩,⟨Z2658,(R Z6802 u4 4),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z3875,(R Z7754 u28 28),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R Z4889 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2078 u102 102),Z5590,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2943 57),Z6884,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),Z4200,(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u126 Z1530 126),(R (R Z5194 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2289 u107 107),Z5768,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3230,(R (R Z6999 u28 28) u116 116),Z3230,Z3230⟩⟩,⟨⟨(R Z782 u14 14),Z4396,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1689 65),(R (R Z5325 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z6682 u116 116),Z2459,Z2459⟩,⟨Z3508,(R (R Z7255 u28 28) u116 116),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R Z7592 u28 28),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1909 117),(R Z5454 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2682,(R Z6823 u4 4),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z361 71),(R Z3983 u76 76),Z7777,(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2160,Z5642,Z2160,Z2160⟩,⟨(R (R u121 Z2964 121) u125 125),Z6900,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4264 u26 26) u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1579,Z5223,Z1579,Z1579⟩,⟨Z2330,Z5838,Z2330,Z2330⟩,⟨Z3319,(R Z7032 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z828 1),Z4452,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1729,(R (R Z5345 u26 26) u90 90),Z1729,Z1729⟩,⟨Z2491,(R (R Z6738 u4 4) u28 28),Z2491,Z2491⟩,⟨Z3551,Z7320,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3782,Z7631,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z4812 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5510 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2792 62),(R (R Z6845 u4 4) u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4046 u76 76),(R Z7852 u116 116),(R u65 Z418 65)⟩,⟨Z1387,(R Z5114 u84 84),Z1387,Z1387⟩,⟨(R u43 Z2198 43),Z5680,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 Z3033 57),Z6940,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4292 u26 26) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1598,Z5251,Z1598,Z1598⟩,⟨(R u62 Z2365 62),(R (R Z6022 u4 4) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,Z7140,Z3386,Z3386⟩⟩,⟨⟨Z897,(R Z4523 u102 102),Z897,Z897⟩,⟨Z1762,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z6756 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7440,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7515,(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4650,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1826,(R (R Z5406 u26 26) u90 90),Z1826,Z1826⟩,⟨Z2620,(R Z6786 u4 4),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),Z3854,(R Z7737 u28 28),(R u7 Z305 7)⟩,⟨Z1182,(R (R Z4854 u76 76) u102 102),Z1182,Z1182⟩,⟨Z2030,Z5550,Z2030,Z2030⟩,⟨(R u117 Z2866 117),(R Z6868 u4 4),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z514,(R Z4168 u84 84),Z514,Z514⟩,⟨Z1475,(R Z5166 u84 84),Z1475,Z1475⟩,⟨Z2254,(R Z5726 u102 102),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6980 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4350,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,Z5305,Z1646,Z1646⟩,⟨Z2437,(R Z6542 u28 28),Z2437,Z2437⟩,⟨Z3469,Z7223,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3710,Z7560,Z35⟩,⟨(R u117 Z1058 117),Z4732,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1859,Z5435,Z1859,Z1859⟩,⟨(R Z2662 u116 116),(R Z6807 u4 4),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3879,(R Z7760 u28 28),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5062 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5600 u102 102),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4221,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5198 u26 26) u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5774,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R Z3234 u64 64),Z7006,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z794,Z4419,Z794,Z794⟩,⟨(R u65 Z1698 65),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z6715 u4 4),Z2472,Z2472⟩,⟨Z3515,Z7261,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7596 u28 28),(R u65 Z71 65)⟩,⟨Z1105,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z1105,Z1105⟩,⟨Z1925,Z5466,Z1925,Z1925⟩,⟨Z2690,(R (R Z6829 u4 4) u28 28),Z2690,Z2690⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7792 u116 116),(R u71 Z365 71)⟩,⟨Z1368,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1368,Z1368⟩,⟨Z2166,(R Z5655 u102 102),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6913,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4269 u26 26) u90 90) u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1583,Z5229,Z1583,Z1583⟩,⟨Z2339,Z5852,Z2339,Z2339⟩,⟨Z3326,Z7049,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z845 65),Z4473,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,(R (R Z5351 u26 26) u90 90),Z1736,Z1736⟩,⟨(R Z2503 u128 128),(R Z6743 u4 4),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3577,Z7342,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R Z7647 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4825 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6850 u4 4),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5122 u84 84),Z1391,Z1391⟩,⟨(R u43 Z2208 43),Z5686,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u121 Z3048 121),Z6953,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4306 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1603,Z5257,Z1603,Z1603⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6031,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3413,Z7158,Z3413,Z3413⟩⟩,⟨⟨(R Z913 u84 84),(R Z4551 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u43 Z1770 43),(R (R Z5374 u26 26) u90 90),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2560,(R Z6760 u4 4),Z2560,Z2560⟩,⟨Z3618,(R Z7448 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7524 u28 28),(R u65 Z23 65)⟩,⟨Z974,Z4667,Z974,Z974⟩,⟨Z1835,(R (R Z5417 u26 26) u90 90),Z1835,Z1835⟩,⟨Z2635,(R (R Z6791 u4 4) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨Z1199,(R Z4863 u76 76),Z1199,Z1199⟩,⟨(R Z2054 u56 56),Z5570,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z6874 u4 4),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4184 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1485,(R Z5173 u84 84),Z1485,Z1485⟩,⟨Z2258,(R Z5738 u102 102),Z2258,Z2258⟩,⟨(R u62 Z3182 62),Z6986,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z758,Z4367,Z758,Z758⟩,⟨(R Z1656 u128 128),(R (R Z5314 u26 26) u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2449 u107 107),(R Z6558 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3475,Z7239,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,Z7565,(R u1 Z43 1)⟩,⟨Z1070,(R (R Z4762 u76 76) u84 84),Z1070,Z1070⟩,⟨(R Z1867 u116 116),(R Z5443 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2668,(R Z6813 u4 4),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z333 71),Z3883,(R Z7765 u28 28),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R Z5072 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4254 u26 26) u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1557,(R (R Z5203 u26 26) u90 90),Z1557,Z1557⟩,⟨Z2302,Z5788,Z2302,Z2302⟩,⟨Z3256,Z7016,Z3256,Z3256⟩⟩,⟨⟨Z804,Z4430,Z804,Z804⟩,⟨(R u65 Z1704 65),(R (R Z5334 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2478 u64 64),(R Z6725 u4 4),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3524,(R Z7270 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z7601,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z4793 u26 26) u76 76) u90 90),Z1114,Z1114⟩,⟨Z1936,Z5482,Z1936,Z1936⟩,⟨(R u117 Z2761 117),(R Z6835 u4 4),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4010 u76 76),(R Z7813 u116 116),(R u71 Z369 71)⟩,⟨Z1374,(R Z5095 u84 84),Z1374,Z1374⟩,⟨Z2183,(R Z5661 u102 102),Z2183,Z2183⟩,⟨(R u57 Z3019 57),Z6920,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4275 u26 26) u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1588,(R Z5236 u102 102),Z1588,Z1588⟩,⟨(R Z2346 u125 125),(R Z5958 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,Z7098,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z853 65),Z4489,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R (R Z5356 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2507,(R Z6748 u4 4),Z2507,Z2507⟩,⟨Z3593,Z7367,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3800,(R (R Z7695 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z4837 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z5522,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z6854 u4 4) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z436,(R Z4132 u84 84),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5130 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z5692,Z2242,Z2242⟩,⟨(R Z3069 u107 107),Z6962,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4311 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5266 u102 102),Z1614,Z1614⟩,⟨Z2401,(R Z6130 u28 28),Z2401,Z2401⟩,⟨Z3422,(R Z7192 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z919,Z4564,Z919,Z919⟩,⟨Z1797,(R (R Z5380 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2581,(R Z6766 u4 4),Z2581,Z2581⟩,⟨Z3633,(R Z7466 u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7498,(R u1 Z9 1)⟩,⟨Z941,Z4623,Z941,Z941⟩,⟨(R Z1817 u107 107),(R (R Z5395 u26 26) u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6776 u4 4),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z268 u14 14),Z3824,(R Z7703 u116 116),(R Z268 u14 14)⟩,⟨(R u71 Z1165 71),(R Z4843 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z5531,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2857 120),(R Z6860 u4 4),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4142 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5141 u84 84) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2247 43),Z5707,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6970,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4322,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,Z5276,Z1633,Z1633⟩,⟨(R u43 Z2408 43),(R Z6310 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3439,Z7206,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7532,(R u65 Z28 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4691,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1846,Z5423,Z1846,Z1846⟩,⟨Z2655,(R Z6798 u4 4),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z4883 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u120 Z2073 120),Z5586,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2940 57),(R Z6880 u4 4),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R (R Z4191 u26 26) u90 90),Z553,Z553⟩,⟨(R Z1497 u125 125),(R Z5186 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2280,Z5762,Z2280,Z2280⟩,⟨(R u126 Z3209 126),(R Z6995 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z778,Z4384,Z778,Z778⟩,⟨(R u1 Z1666 1),(R (R Z5320 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6615,Z2454,Z2454⟩,⟨Z3503,(R Z7252 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R Z7589 u28 28),(R u65 Z64 65)⟩,⟨Z1088,(R (R Z4773 u76 76) u102 102),Z1088,Z1088⟩,⟨Z1893,Z5449,Z1893,Z1893⟩,⟨Z2676,(R Z6820 u4 4),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3978 u76 76) u84 84),Z7772,(R u7 Z342 7)⟩,⟨Z1341,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z1341,Z1341⟩,⟨Z2151,Z5632,Z2151,Z2151⟩,⟨(R u121 Z2961 121),Z6897,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R (R Z4260 u26 26) u90 90),Z641,Z641⟩,⟨Z1572,(R Z5211 u102 102),Z1572,Z1572⟩,⟨Z2320,Z5827,Z2320,Z2320⟩,⟨(R (R Z3261 u125 125) u128 128),Z7024,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z823 1),Z4447,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1723,Z1723⟩,⟨Z2485,(R Z6734 u4 4),Z2485,Z2485⟩,⟨Z3546,(R Z7290 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3776,Z7627,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u118 118),(R Z4800 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1949,Z5502,Z1949,Z1949⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6841 u4 4) u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4030 u76 76),(R Z7838 u116 116),(R u1 Z392 1)⟩,⟨Z1381,(R Z5107 u84 84),Z1381,Z1381⟩,⟨(R u43 Z2193 43),Z5667,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6931,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4287 u26 26) u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1594,(R Z5247 u102 102),Z1594,Z1594⟩,⟨(R u62 Z2356 62),(R Z6002 u4 4),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7132 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z877,Z4508,Z877,Z877⟩,⟨(R Z1759 u102 102),(R (R (R Z5363 u26 26) u90 90) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2541 121),(R Z6753 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z7410,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3652,(R Z7510 u116 116),(R u1 Z16 1)⟩,⟨Z961,Z4644,Z961,Z961⟩,⟨Z1821,(R (R Z5401 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2613,(R Z6782 u4 4),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z287 78),Z3835,(R Z7733 u28 28),(R u78 Z287 78)⟩,⟨(R u71 Z1172 71),(R (R Z4849 u76 76) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5545,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2862 117),(R Z6865 u4 4),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z493,(R Z4163 u84 84),Z493,Z493⟩,⟨(R Z1470 u30 30),(R Z5151 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u43 Z2251 43),(R Z5712 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3120 u128 128),Z6976,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4342,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5297,Z1640,Z1640⟩,⟨Z2430,(R Z6410 u28 28),Z2430,Z2430⟩,⟨Z3446,(R Z7217 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7537 u116 116),(R u65 Z32 65)⟩,⟨(R Z1049 u53 53),Z4706,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1853,Z5431,Z1853,Z1853⟩,⟨Z2659,(R Z6803 u4 4),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),Z3876,(R Z7755 u28 28),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z4897 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨(R u57 Z2944 57),Z6885,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z599,Z4206,Z599,Z599⟩,⟨(R u126 Z1535 126),(R (R Z5195 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5769,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3231,Z7001,Z3231,Z3231⟩⟩,⟨⟨Z783,Z4400,Z783,Z783⟩,⟨(R u65 Z1692 65),(R (R Z5326 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,(R Z6694 u116 116),Z2461,Z2461⟩,⟨Z3509,Z7257,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7593 u28 28),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 Z1911 117),(R Z5458 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2686,(R Z6824 u4 4),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z3985 u26 26) u76 76) u90 90),(R Z7780 u116 116),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2161,Z5646,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6905,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4266 u26 26) u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1580,(R Z5224 u102 102),Z1580,Z1580⟩,⟨Z2332,Z5841,Z2332,Z2332⟩,⟨Z3320,Z7035,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z830 1),Z4462,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1730,(R (R Z5346 u26 26) u90 90),Z1730,Z1730⟩,⟨Z2493,(R Z6739 u4 4),Z2493,Z2493⟩,⟨Z3572,(R Z7322 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3783,(R Z7633 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z4813 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z5511,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R (R (R Z6846 u4 4) u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R Z4048 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5115 u84 84),Z1388,Z1388⟩,⟨(R u43 Z2200 43),Z5681,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6947,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4294 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1600,Z5252,Z1600,Z1600⟩,⟨(R Z2370 u14 14),(R (R Z6023 u4 4) u116 116),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3388,Z7141,Z3388,Z3388⟩⟩,⟨⟨Z909,(R Z4527 u102 102),Z909,Z909⟩,⟨(R Z1763 u102 102),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2548 121),(R Z6757 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7444 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7520 u116 116),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z4651,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,(R (R Z5407 u26 26) u90 90),Z1829,Z1829⟩,⟨Z2623,(R Z6788 u4 4),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R Z7738 u28 28),(R u7 Z309 7)⟩,⟨Z1184,(R (R Z4857 u76 76) u102 102),Z1184,Z1184⟩,⟨Z2041,Z5560,Z2041,Z2041⟩,⟨(R u120 Z2914 120),(R Z6869 u4 4),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z531,(R Z4170 u84 84),Z531,Z531⟩,⟨Z1476,(R Z5167 u84 84),Z1476,Z1476⟩,⟨Z2255,(R Z5732 u102 102),Z2255,Z2255⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6981,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4352,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5306,Z1649,Z1649⟩,⟨Z2441,(R Z6543 u28 28),Z2441,Z2441⟩,⟨Z3470,Z7224,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,Z7561,(R u1 Z40 1)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1862,Z5436,Z1862,Z1862⟩,⟨(R Z2663 u116 116),(R (R Z6808 u4 4) u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3880,(R (R Z7761 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),(R Z5067 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5601 u102 102),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z2948 57),Z6889,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z623 u14 14),Z4227,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5200 u26 26) u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2294 u76 76),Z5777,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3235 u64 64),(R Z7007 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z798 78),Z4420,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1700 65),(R (R Z5330 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),(R Z6718 u4 4),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3517,Z7262,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7597,Z88⟩,⟨Z1107,(R (R (R Z4789 u26 26) u76 76) u90 90),Z1107,Z1107⟩,⟨Z1928,Z5467,Z1928,Z1928⟩,⟨(R Z2691 u56 56),(R Z6830 u4 4),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3995 u76 76),Z7799,(R u71 Z366 71)⟩,⟨Z1369,(R Z5088 u84 84),Z1369,Z1369⟩,⟨Z2173,(R Z5656 u102 102),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6914,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1584,Z5230,Z1584,Z1584⟩,⟨(R Z2342 u125 125),Z5855,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z847 65),Z4476,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1738,(R (R (R Z5352 u26 26) u90 90) u102 102),Z1738,Z1738⟩,⟨(R Z2504 u128 128),(R Z6744 u4 4),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3579,(R Z7357 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3793,(R Z7649 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z4826 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6851 u4 4),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5126 u84 84),Z1392,Z1392⟩,⟨(R u43 Z2209 43),Z5687,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u121 Z3055 121),(R Z6957 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4307 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R Z5258 u102 102),Z1604,Z1604⟩,⟨(R u126 Z2386 126),(R Z6062 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,Z7167,Z3415,Z3415⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4559,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u43 Z1773 43),(R (R Z5375 u26 26) u90 90),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2563,(R Z6761 u4 4),Z2563,Z2563⟩,⟨Z3619,(R Z7449 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7526 u28 28),(R u65 Z24 65)⟩,⟨Z977,Z4668,Z977,Z977⟩,⟨Z1839,Z5418,Z1839,Z1839⟩,⟨Z2637,(R Z6793 u4 4),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R Z7744 u28 28),(R u7 Z317 7)⟩,⟨Z1203,(R Z4866 u76 76),Z1203,Z1203⟩,⟨(R Z2055 u56 56),Z5571,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6875 u4 4),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4186 u84 84),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1487,(R Z5178 u84 84),Z1487,Z1487⟩,⟨Z2259,(R Z5741 u102 102),Z2259,Z2259⟩,⟨(R u62 Z3191 62),(R Z6990 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z764,Z4372,Z764,Z764⟩,⟨(R Z1657 u128 128),(R (R Z5315 u26 26) u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2450 u107 107),(R Z6559 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3491,Z7244,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R Z7568 u28 28),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z4763 u76 76) u84 84),Z1076,Z1076⟩,⟨(R Z1868 u116 116),Z5444,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2669,(R Z6814 u4 4),Z2669,Z2669⟩⟩,⟨⟨Z334,Z3885,(R (R Z7766 u28 28) u116 116),Z334⟩,⟨(R u121 Z1277 121),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5616,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6893,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4255 u26 26) u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1558,(R (R Z5206 u26 26) u90 90),Z1558,Z1558⟩,⟨Z2310,Z5817,Z2310,Z2310⟩,⟨Z3257,Z7019,Z3257,Z3257⟩⟩,⟨⟨(R Z809 u76 76),Z4431,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1706,(R (R Z5335 u26 26) u90 90),Z1706,Z1706⟩,⟨(R Z2479 u64 64),(R Z6727 u4 4),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3525,Z7274,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7602,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R (R (R Z4794 u26 26) u76 76) u90 90),Z1119,Z1119⟩,⟨Z1937,Z5488,Z1937,Z1937⟩,⟨(R u117 Z2764 117),(R Z6836 u4 4),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4012 u76 76),Z7827,(R u71 Z370 71)⟩,⟨Z1375,(R Z5096 u84 84),Z1375,Z1375⟩,⟨Z2185,(R Z5662 u102 102),Z2185,Z2185⟩,⟨(R u57 Z3020 57),(R Z6922 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4282 u26 26) u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1589,Z5239,Z1589,Z1589⟩,⟨(R Z2347 u125 125),(R Z5962 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7119,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z4491,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,(R (R Z5357 u26 26) u90 90),Z1752,Z1752⟩,⟨(R u57 Z2509 57),(R Z6749 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7368 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,Z7697,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z4838 u76 76) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z5524,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6856 u4 4),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z440,(R Z4135 u84 84),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5132 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u43 Z2243 43),Z5693,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3071,Z6964,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4312 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5267 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u43 Z2402 43),(R Z6162 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3425,Z7198,Z3425,Z3425⟩⟩,⟨⟨Z926,Z4567,Z926,Z926⟩,⟨(R Z1813 u107 107),(R (R Z5381 u26 26) u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2582,(R Z6771 u4 4),Z2582,Z2582⟩,⟨Z3635,Z7483,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R Z7499 u116 116),(R u1 Z13 1)⟩,⟨Z942,Z4624,Z942,Z942⟩,⟨Z1818,(R (R Z5396 u26 26) u90 90),Z1818,Z1818⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6777 u4 4) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z269 u14 14),Z3825,(R Z7716 u116 116),(R Z269 u14 14)⟩,⟨(R u71 Z1167 71),(R Z4844 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5536 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),(R (R Z6861 u4 4) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4144 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1447,(R (R Z5142 u84 84) u102 102),Z1447,Z1447⟩,⟨(R u43 Z2248 43),(R Z5709 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3107,(R Z6972 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z733 71),(R Z4327 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,Z5286,Z1634,Z1634⟩,⟨Z2409,(R Z6342 u116 116),Z2409,Z2409⟩,⟨Z3441,Z7211,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7534,(R u65 Z29 65)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1848,Z5424,Z1848,Z1848⟩,⟨Z2656,(R Z6799 u4 4),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3873,(R (R Z7752 u28 28) u116 116),(R u71 Z322 71)⟩,⟨Z1222,(R Z4887 u76 76),Z1222,Z1222⟩,⟨(R u120 Z2075 120),(R Z5587 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2941 57),(R (R Z6881 u4 4) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z559,(R (R Z4192 u26 26) u90 90),Z559,Z559⟩,⟨(R Z1498 u125 125),(R Z5192 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2282,Z5763,Z2282,Z2282⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6996 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z779 u14 14),Z4391,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1669 1),(R (R Z5321 u26 26) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2455,(R Z6622 u116 116),Z2455,Z2455⟩,⟨Z3505,(R Z7253 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7590 u28 28),(R u65 Z65 65)⟩,⟨(R Z1098 u30 30),(R Z4778 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u53 53),Z5452,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2680,(R Z6821 u4 4),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3979 u76 76) u84 84),Z7773,(R u7 Z343 7)⟩,⟨Z1358,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1358,Z1358⟩,⟨Z2157,Z5637,Z2157,Z2157⟩,⟨(R u121 Z2962 121),Z6898,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R (R Z4262 u26 26) u90 90),Z644,Z644⟩,⟨Z1574,Z5216,Z1574,Z1574⟩,⟨Z2323,Z5831,Z2323,Z2323⟩,⟨Z3317,(R Z7025 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z825 1),Z4448,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R (R Z5342 u26 26) u90 90),Z1724,Z1724⟩,⟨Z2487,(R Z6735 u4 4),Z2487,Z2487⟩,⟨Z3547,Z7308,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3778,(R Z7628 u116 116),(R Z189 u76 76)⟩,⟨(R Z1128 u118 118),(R (R Z4802 u76 76) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1950,Z5508,Z1950,Z1950⟩,⟨(R u62 Z2789 62),(R (R Z6843 u4 4) u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u76 76),(R Z7844 u116 116),(R u1 Z398 1)⟩,⟨Z1384,(R Z5109 u84 84),Z1384,Z1384⟩,⟨(R u43 Z2194 43),Z5670,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 Z3031 57),Z6934,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4288 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1595,Z5248,Z1595,Z1595⟩,⟨(R u62 Z2360 62),(R Z6014 u4 4),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,(R Z7133 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z883,Z4510,Z883,Z883⟩,⟨(R Z1760 u102 102),(R (R (R Z5365 u26 26) u90 90) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2542 121),(R (R Z6754 u4 4) u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,(R Z7413 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7512 u28 28),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z4647,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,(R (R Z5402 u26 26) u90 90),Z1823,Z1823⟩,⟨Z2617,(R (R Z6783 u4 4) u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u78 Z290 78),Z3837,(R Z7734 u28 28),(R u78 Z290 78)⟩,⟨(R u71 Z1174 71),(R (R Z4852 u76 76) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z5546,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2863 117),(R Z6866 u4 4),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u43 Z503 43),(R Z4164 u84 84),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1471 u30 30),(R Z5152 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u43 Z2252 43),(R Z5715 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3121 u116 116),Z6977,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z742 71),Z4343,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,Z5301,Z1643,Z1643⟩,⟨Z2431,(R Z6442 u116 116),Z2431,Z2431⟩,⟨Z3447,Z7218,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R Z7544 u116 116),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4708,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1855,(R Z5432 u102 102),Z1855,Z1855⟩,⟨(R Z2660 u116 116),(R (R Z6804 u4 4) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3877,(R (R Z7757 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5593,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,Z4207,Z615,Z615⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5196 u26 26) u90 90),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5772,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3232 u64 64),Z7002,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z787 78),Z4404,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1694 65),(R (R Z5327 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2463,(R Z6713 u4 4),Z2463,Z2463⟩,⟨Z3510,Z7258,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R Z7594 u28 28),(R u65 Z69 65)⟩,⟨Z1103,(R (R (R Z4786 u26 26) u76 76) u90 90),Z1103,Z1103⟩,⟨(R u117 Z1914 117),(R Z5459 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2687 u56 56),(R Z6825 u4 4),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z3986 u26 26) u76 76) u90 90),Z7787,(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2162,Z5652,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6908,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4267 u26 26) u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1581,Z5227,Z1581,Z1581⟩,⟨Z2334,Z5842,Z2334,Z2334⟩,⟨Z3323,(R Z7036 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),Z4466,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R (R Z5347 u26 26) u90 90),Z1734,Z1734⟩,⟨Z2498,(R Z6740 u4 4),Z2498,Z2498⟩,⟨Z3574,Z7336,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3784,(R Z7641 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z4820 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z5513,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,(R Z6848 u4 4),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),(R Z4124 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5119 u84 84),Z1389,Z1389⟩,⟨(R u43 Z2204 43),Z5682,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u121 Z3045 121),(R Z6949 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4295 u26 26) u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1601,Z5253,Z1601,Z1601⟩,⟨(R u126 Z2377 126),Z6029,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,(R Z7143 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4532 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),(R (R (R Z5371 u26 26) u90 90) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6758 u4 4),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R Z7445 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7522 u28 28),(R u65 Z21 65)⟩,⟨Z969,Z4654,Z969,Z969⟩,⟨Z1830,(R (R Z5410 u26 26) u90 90),Z1830,Z1830⟩,⟨Z2632,(R Z6789 u4 4),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R (R Z7739 u28 28) u116 116),(R u7 Z310 7)⟩,⟨Z1193,(R Z4861 u76 76),Z1193,Z1193⟩,⟨Z2052,Z5561,Z2052,Z2052⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6871 u4 4),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4172 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1481,(R Z5171 u84 84),Z1481,Z1481⟩,⟨Z2256,(R Z5733 u102 102),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6982 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4362,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),Z5312,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2443,(R Z6550 u28 28),Z2443,Z2443⟩,⟨Z3471,(R Z7225 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7562 u116 116),(R u1 Z41 1)⟩,⟨(R u117 Z1064 117),(R (R Z4753 u76 76) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1865 u116 116),Z5438,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2664 u116 116),(R Z6809 u4 4),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R Z7763 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1254 57),(R Z5068 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),(R Z5602 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z6890,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z625,Z4231,Z625,Z625⟩,⟨Z1553,(R (R Z5201 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2295,Z5778,Z2295,Z2295⟩,⟨Z3254,Z7010,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z799 78),Z4422,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1701 65),(R (R Z5332 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2476,(R Z6719 u4 4),Z2476,Z2476⟩,⟨Z3519,(R Z7263 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7598,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R (R Z4791 u26 26) u76 76) u90 90),Z1108,Z1108⟩,⟨Z1930,Z5468,Z1930,Z1930⟩,⟨(R u117 Z2757 117),(R Z6832 u4 4),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4002 u76 76),Z7808,(R u71 Z367 71)⟩,⟨Z1372,(R Z5089 u84 84),Z1372,Z1372⟩,⟨Z2177,(R Z5657 u102 102),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6916,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4273 u26 26) u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1585,Z5234,Z1585,Z1585⟩,⟨(R Z2344 u125 125),Z5856,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3337,Z7091,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),Z4484,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R (R Z5353 u26 26) u90 90),Z1740,Z1740⟩,⟨(R Z2505 u128 128),(R Z6745 u4 4),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3589,(R Z7358 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3795,(R Z7688 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z4830 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5519,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u56 56),(R Z6852 u4 4),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5127 u84 84) u102 102),Z1393,Z1393⟩,⟨(R u43 Z2212 43),Z5688,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u121 Z3057 121),Z6959,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4308 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1605,(R Z5260 u102 102),Z1605,Z1605⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6066,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3417,Z7179,Z3417,Z3417⟩⟩,⟨⟨(R Z915 u90 90),Z4560,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1788,(R (R Z5376 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2572,(R (R Z6762 u4 4) u116 116),Z2572,Z2572⟩,⟨Z3620,(R Z7450 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R (R Z7529 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z983,Z4671,Z983,Z983⟩,⟨(R Z1840 u4 4),Z5419,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2638,(R Z6795 u4 4),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z318 71),Z3863,(R (R Z7746 u28 28) u116 116),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z4867 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2056 u56 56),Z5572,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z6876 u4 4) u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4187 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1490,(R Z5181 u84 84),Z1490,Z1490⟩,⟨Z2261,(R Z5742 u102 102),Z2261,Z2261⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6992 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z768,Z4374,Z768,Z768⟩,⟨(R Z1658 u128 128),(R (R (R Z5316 u26 26) u90 90) u102 102),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2451,(R (R Z6562 u28 28) u116 116),Z2451,Z2451⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7578 u28 28),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z4767 u76 76) u84 84),Z1077,Z1077⟩,⟨(R Z1869 u116 116),Z5446,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2670,(R Z6815 u4 4),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z336 7),Z3886,(R (R Z7768 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5625,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4256 u26 26) u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1560,(R (R Z5207 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2316,Z5818,Z2316,Z2316⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7020 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z811,Z4439,Z811,Z811⟩,⟨Z1712,(R (R Z5338 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2480 u64 64),(R (R Z6729 u4 4) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3528,Z7279,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R Z7603 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1939,Z5493,Z1939,Z1939⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6837 u4 4) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z386,(R Z4022 u76 76),(R Z7828 u116 116),Z386⟩,⟨Z1376,(R Z5097 u84 84),Z1376,Z1376⟩,⟨Z2186,Z5664,Z2186,Z2186⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6923,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4283 u26 26) u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1590,Z5240,Z1590,Z1590⟩,⟨Z2348,(R Z5974 u4 4),Z2348,Z2348⟩,⟨Z3373,(R Z7128 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z856 65),Z4492,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,(R (R Z5358 u26 26) u90 90),Z1753,Z1753⟩,⟨(R Z2530 u53 53),(R Z6750 u4 4),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3596,Z7402,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,Z7698,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z4839 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),Z5526,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6857 u4 4),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z444,(R Z4136 u84 84),Z444,Z444⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5133 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u43 Z2244 43),Z5696,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3092 u64 64),Z6965,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4315,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5269,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z6194 u28 28),Z2403,Z2403⟩,⟨Z3427,Z7202,Z3427,Z3427⟩⟩,⟨⟨Z932,Z4568,Z932,Z932⟩,⟨Z1814,(R (R Z5390 u26 26) u90 90),Z1814,Z1814⟩,⟨Z2584,(R Z6772 u4 4),Z2584,Z2584⟩,⟨Z3637,Z7489,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R Z7502 u28 28),(R u1 Z14 1)⟩,⟨Z943,Z4627,Z943,Z943⟩,⟨Z1819,(R (R Z5397 u26 26) u90 90),Z1819,Z1819⟩,⟨(R Z2611 u118 118),(R Z6779 u4 4),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z270,Z3830,Z7727,Z270⟩,⟨(R u71 Z1169 71),(R Z4847 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5537 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),(R Z6863 u4 4),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4150 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1461,(R (R Z5143 u84 84) u102 102),Z1461,Z1461⟩,⟨(R u43 Z2249 43),(R Z5710 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6973,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4331,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R u43 Z2413 43),(R Z6362 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3443,Z7212,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,Z7535,(R u65 Z30 65)⟩,⟨Z1044,Z4702,Z1044,Z1044⟩,⟨Z1849,Z5426,Z1849,Z1849⟩,⟨Z2657,(R Z6801 u4 4),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),Z3874,(R Z7753 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z4888 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u120 Z2076 120),Z5588,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2942 57),(R (R Z6883 u4 4) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4195,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1499 u125 125),(R (R Z5193 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2285,Z5767,Z2285,Z2285⟩,⟨Z3211,(R Z6997 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z780 u14 14),Z4392,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5322 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,(R Z6646 u116 116),Z2458,Z2458⟩,⟨Z3506,(R Z7254 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R Z7591 u28 28),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R Z4783 u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1897 u53 53),Z5453,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2681,(R Z6822 u4 4),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3980 u76 76) u84 84),(R Z7774 u116 116),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2159,Z5638,Z2159,Z2159⟩,⟨(R u121 Z2963 121),(R Z6899 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z651,(R (R Z4263 u26 26) u90 90),Z651,Z651⟩,⟨Z1578,Z5222,Z1578,Z1578⟩,⟨Z2325,Z5837,Z2325,Z2325⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z827 1),Z4450,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R (R Z5344 u26 26) u90 90),Z1726,Z1726⟩,⟨Z2489,(R Z6737 u4 4),Z2489,Z2489⟩,⟨Z3550,Z7309,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3780,(R Z7630 u116 116),(R Z190 u84 84)⟩,⟨Z1129,(R Z4803 u76 76),Z1129,Z1129⟩,⟨Z1977,Z5509,Z1977,Z1977⟩,⟨(R u62 Z2790 62),(R (R Z6844 u4 4) u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u76 76),(R Z7849 u116 116),(R u65 Z415 65)⟩,⟨Z1386,(R Z5110 u84 84),Z1386,Z1386⟩,⟨(R u43 Z2196 43),Z5671,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6936 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4291 u26 26) u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1597,Z5250,Z1597,Z1597⟩,⟨(R u62 Z2362 62),(R (R Z6021 u4 4) u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z7137,Z3385,Z3385⟩⟩,⟨⟨Z887,Z4511,Z887,Z887⟩,⟨(R Z1761 u102 102),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6755 u4 4),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3611,(R Z7424 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,Z7513,(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1824,(R (R Z5403 u26 26) u90 90),Z1824,Z1824⟩,⟨Z2619,(R Z6785 u4 4),Z2619,Z2619⟩⟩,⟨⟨(R Z296 u102 102),Z3839,(R Z7736 u28 28),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z4853 u76 76) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5549,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),(R (R Z6867 u4 4) u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u43 Z509 43),(R Z4167 u84 84),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R Z1472 u30 30),(R Z5156 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2253,(R Z5725 u102 102),Z2253,Z2253⟩,⟨(R (R Z3123 u116 116) u128 128),Z6979,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4347,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,Z5302,Z1644,Z1644⟩,⟨Z2435,(R Z6538 u28 28),Z2435,Z2435⟩,⟨Z3449,Z7220,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7549,(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z4730,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1857,Z5433,Z1857,Z1857⟩,⟨(R Z2661 u116 116),(R Z6806 u4 4),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3878,(R Z7759 u28 28),(R u71 Z328 71)⟩,⟨Z1235,(R Z5061 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5597,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4212 u102 102),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1541 126),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5773,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R Z3233 u64 64),Z7003,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z788 78),Z4416,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1695 65),(R (R Z5328 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2467,(R Z6714 u4 4),Z2467,Z2467⟩,⟨Z3512,Z7260,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3746,(R (R Z7595 u28 28) u116 116),(R u65 Z70 65)⟩,⟨Z1104,(R (R (R Z4787 u26 26) u76 76) u90 90),Z1104,Z1104⟩,⟨(R Z1919 u102 102),(R Z5463 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2689 u56 56),(R Z6826 u4 4),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z3987 u26 26) u76 76) u90 90),(R Z7789 u116 116),(R u71 Z364 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2164,(R Z5653 u102 102),Z2164,Z2164⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6911,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4268 u26 26) u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1582,Z5228,Z1582,Z1582⟩,⟨Z2336,Z5846,Z2336,Z2336⟩,⟨Z3325,Z7044,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),(R Z4472 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R (R Z5350 u26 26) u90 90),Z1735,Z1735⟩,⟨(R Z2501 u128 128),(R Z6741 u4 4),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3575,Z7337,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3787,(R Z7646 u28 28),Z194⟩,⟨(R u7 Z1139 7),(R Z4821 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z5514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,(R Z6849 u4 4),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5121 u84 84),Z1390,Z1390⟩,⟨(R u43 Z2207 43),Z5685,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u121 Z3046 121),Z6950,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z705,(R (R Z4296 u26 26) u90 90),Z705,Z705⟩,⟨Z1602,Z5256,Z1602,Z1602⟩,⟨(R u126 Z2380 126),Z6030,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R Z7150 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4534 u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6759 u4 4),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R Z7523 u28 28),(R u65 Z22 65)⟩,⟨Z971,Z4666,Z971,Z971⟩,⟨Z1832,(R (R Z5411 u26 26) u90 90),Z1832,Z1832⟩,⟨Z2634,(R Z6790 u4 4),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z315 7),Z3860,(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨Z1196,(R Z4862 u76 76),Z1196,Z1196⟩,⟨(R Z2053 u56 56),Z5566,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z6872 u4 4) u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4182 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1484,(R Z5172 u84 84),Z1484,Z1484⟩,⟨Z2257,(R Z5736 u102 102),Z2257,Z2257⟩,⟨(R u62 Z3181 62),Z6983,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4366,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u128 128),(R (R Z5313 u26 26) u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2448 u107 107),(R Z6554 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3472,Z7235,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7564 u116 116),(R u1 Z42 1)⟩,⟨(R u117 Z1067 117),(R (R Z4761 u76 76) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1866,Z5441,Z1866,Z1866⟩,⟨Z2665,(R Z6811 u4 4),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),Z3882,(R (R Z7764 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u121 Z1274 121),(R Z5071 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R Z5607 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4232,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1554,(R (R Z5202 u26 26) u90 90),Z1554,Z1554⟩,⟨Z2299,Z5782,Z2299,Z2299⟩,⟨Z3255,(R Z7014 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z800 78),(R Z4427 u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1703 65),(R (R Z5333 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2477 u64 64),(R Z6722 u4 4),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3522,Z7268,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,Z7600,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R (R Z4792 u26 26) u76 76) u90 90),Z1113,Z1113⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨(R u117 Z2758 117),(R Z6834 u4 4),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4006 u76 76) u102 102),(R Z7810 u116 116),(R u71 Z368 71)⟩,⟨Z1373,(R (R Z5091 u84 84) u102 102),Z1373,Z1373⟩,⟨Z2180,(R Z5658 u102 102),Z2180,Z2180⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4274 u26 26) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1586,Z5235,Z1586,Z1586⟩,⟨(R Z2345 u125 125),Z5868,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),Z4486,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R (R Z5355 u26 26) u90 90),Z1741,Z1741⟩,⟨(R Z2506 u128 128),(R (R Z6746 u4 4) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3591,(R Z7359 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3799,(R Z7693 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4831 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5521 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u53 53),(R Z6853 u4 4),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4131 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R Z5128 u84 84),Z1427,Z1427⟩,⟨(R u43 Z2213 43),Z5691,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u121 Z3059 121),(R Z6961 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4310 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5261 u102 102),Z1606,Z1606⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6114,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3420,Z7185,Z3420,Z3420⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4562,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1794,(R (R Z5377 u26 26) u90 90),Z1794,Z1794⟩,⟨Z2576,(R Z6763 u4 4),Z2576,Z2576⟩,⟨Z3632,(R Z7459 u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7530 u28 28),(R u65 Z26 65)⟩,⟨(R Z992 u28 28),Z4672,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1842 u4 4),(R Z5420 u102 102),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2651,(R (R Z6796 u4 4) u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R Z4876 u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u120 Z2062 120),Z5576,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2938 57),(R Z6878 u4 4),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z547,(R Z4188 u84 84),Z547,Z547⟩,⟨(R Z1495 u125 125),(R Z5182 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2262,(R Z5746 u102 102),Z2262,Z2262⟩,⟨(R u126 Z3205 126),(R Z6993 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z775,Z4376,Z775,Z775⟩,⟨Z1659,(R (R Z5317 u26 26) u90 90),Z1659,Z1659⟩,⟨(R Z2452 u107 107),Z6570,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3500,(R Z7249 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7579,(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z4768 u26 26) u76 76) u90 90),Z1079,Z1079⟩,⟨(R Z1870 u116 116),Z5447,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2674,(R (R Z6816 u4 4) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z337 7),(R Z3895 u76 76),Z7769,(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),Z5626,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4258 u26 26) u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1566,Z5209,Z1566,Z1566⟩,⟨Z2318,Z5821,Z2318,Z2318⟩,⟨(R (R Z3259 u125 125) u128 128),Z7021,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4443,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R (R Z5339 u26 26) u90 90),Z1715,Z1715⟩,⟨Z2481,(R Z6731 u4 4),Z2481,Z2481⟩,⟨Z3534,Z7287,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3773,Z7615,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6839 u4 4) u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4026 u76 76),(R Z7830 u116 116),Z387⟩,⟨Z1377,(R Z5101 u84 84),Z1377,Z1377⟩,⟨Z2187,Z5665,Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4285 u26 26) u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1591,Z5242,Z1591,Z1591⟩,⟨(R u62 Z2351 62),(R (R Z5990 u4 4) u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,(R Z7129 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z864,Z4494,Z864,Z864⟩,⟨Z1754,(R (R Z5361 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R Z6751 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3606,Z7407,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3822,Z7700,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4841 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),Z5527,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6858 u4 4),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z455,(R Z4138 u84 84),Z455,Z455⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5136 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2245 43),Z5697,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6968,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4316,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5270,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2404,(R Z6195 u28 28),Z2404,Z2404⟩,⟨Z3430,Z7203,Z3430,Z3430⟩⟩,⟨⟨Z938,Z4570,Z938,Z938⟩,⟨(R Z1815 u107 107),(R (R Z5391 u26 26) u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2586,(R Z6773 u4 4),Z2586,Z2586⟩,⟨Z3641,(R Z7491 u28 28),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35192 ok35192)
