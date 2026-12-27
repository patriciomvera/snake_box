import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s25866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128649974415367) (lf 57349) (lf 57349)) (node (lf 792728653582860428) (lf 1035922479140732972) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 123153356161100) (lf 119311307530437) (lf 119311307530437)) (lf 1859795)) (node (node (lf 81000834017446539126980612) (lf 116557293224020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 1144008871808794668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843421) (lf 720657313366802452) (lf 1843421) (lf 1843421)) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 8053489688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115221553312) (lf 1144046255204073524) (lf 106115221553312) (lf 106115221553312)) (node (lf 127558517031076) (lf 107764488667204) (lf 127558517031076) (lf 127558517031076)) (lf 3342687)) (node (node (lf 2617548835) (lf 126450682724392) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104460) (lf 8634058116775067467840) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1941677) (lf 972878685588357156) (lf 1941677) (lf 1941677)) (lf 131950455947288))) (node (node (node (lf 1204363) (lf 1053942375476805639) (lf 1204363) (lf 1204363)) (node (lf 12819243183) (lf 864785691555921964) (lf 12819243183) (lf 12819243183)) (node (lf 14967054487) (lf 1008922872817385556) (lf 14967054487) (lf 14967054487)) (lf 2023607)) (node (node (lf 1302663) (lf 123153356161035) (lf 1302663) (lf 1302663)) (node (lf 12886417590) (lf 1035933474257109044) (lf 12886417590) (lf 12886417590)) (node (lf 14967070879) (lf 792716006916489238) (lf 14967070879) (lf 14967070879)) (lf 3326251)) (node (node (lf 1794203) (lf 131948912115736) (lf 1794203) (lf 1794203)) (node (lf 1613893) (lf 1080963973643829302) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1044942874817134660) (lf 131407277777063) (lf 131407277777063)) (lf 3342703)) (node (node (lf 11611185315) (lf 1144019866924613672) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 1144019866925072448) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 1044936280029069354) (lf 132507192090799) (lf 132507192090799)) (lf 126452897726504))) (node (node (node (lf 10000375941) (lf 1080969471201902603) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672337) (lf 1144008871808401452) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 8855473103149164445786) (lf 53332287332377) (lf 53332287332377)) (lf 140204243140798)) (node (node (lf 11879456909) (lf 1144046255204073483) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 123151745384500) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 972865489569775648) (lf 123710025179297) (lf 123710025179297)) (lf 3227975)) (node (node (lf 2214846491) (lf 1080983764853276696) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453701) (lf 8634085132875273601078) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243881) (lf 1044953869933412440) (lf 62129454243881) (lf 62129454243881)) (lf 3506553)) (node (node (lf 26940786663461) (lf 8053686312) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192721) (lf 1035947767908483144) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372022478413690945710) (lf 1044949475108126800) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 981879282806915083))) (node (node (node (lf 9195012228) (lf 119856096297036) (lf 9195012228) (lf 9195012228)) (node (lf 1080969475564880016) (lf 8634058105779951190060) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287405265141786) (lf 1144037459111116896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326221)) (node (node (lf 10403094675) (lf 864785690750451736) (lf 10403094675) (lf 10403094675)) (node (lf 17114325167) (lf 1080983764853276724) (lf 17114325167) (lf 17114325167)) (node (lf 1859779) (lf 936839991085629478) (lf 1859779) (lf 1859779)) (lf 3244369)) (node (node (lf 14966579351) (lf 864785690750451752) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 105561169920064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 972878684514615316) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9328459800)) (node (node (lf 15771984035) (lf 1053968763756265512) (lf 15771984035) (lf 15771984035)) (node (lf 5704933395) (lf 1144042956669141064) (lf 5704933395) (lf 5704933395)) (lf 132507057856689) (lf 105557411659787)))) (node (node (node (node (lf 286739) (lf 131948911951883) (lf 286739) (lf 286739)) (node (lf 1062946280693858444) (lf 1144008871808237612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 128650914381900) (lf 121510599237781) (lf 121510599237781)) (lf 2023543)) (node (node (lf 774698310208405636) (lf 1053962166686400519) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091735) (lf 954863182198259764) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701903) (lf 101165002981396) (lf 69825498701903) (lf 69825498701903)) (lf 3211553)) (node (node (lf 18143619768341) (lf 1080963973643681816) (lf 18143619768341) (lf 18143619768341)) (node (lf 5570617411) (lf 8043645207327418089526) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 122058139828318) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 11476967587) (lf 139646432870440) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 8486511185782886891584) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929871) (lf 855785095410728998) (lf 62129856929871) (lf 62129856929871)) (lf 94560953106439))) (node (node (node (lf 1597587) (lf 100064887242806) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 8486367059599694495788) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 9371981933915436531796) (lf 14161600663) (lf 14161600663)) (lf 206716307046488)) (node (node (lf 1695903) (lf 1053968763756265483) (lf 1695903) (lf 1695903)) (node (lf 12819194011) (lf 1144019866924613684) (lf 12819194011) (lf 12819194011)) (node (lf 9371954918371161129118) (lf 936831194992607254) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244337)) (node (node (lf 14832378011) (lf 123151745384472) (lf 14832378011) (lf 14832378011)) (node (lf 46734143692805) (lf 1080963973643862070) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407143526567) (lf 972886380290703430) (lf 131407143526567) (lf 131407143526567)) (lf 3457393)) (node (node (lf 56627600613411) (lf 123151745351720) (lf 56627600613411) (lf 56627600613411)) (node (lf 16040714443) (lf 128649974612040) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 909831590682116158) (lf 140203907735759) (lf 140203907735759)) (lf 9329115176))) (node (node (node (lf 13221666949) (lf 1144019866924613643) (lf 13221666949) (lf 13221666949)) (node (lf 91882494582086001678942224) (lf 1035922479140929580) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769417) (lf 1053962167626055770) (lf 66526963769417) (lf 66526963769417)) (lf 3227907)) (node (node (lf 14026940553) (lf 3489988632) (lf 14026940553) (lf 14026940553)) (node (lf 96114251527134608588390430) (lf 8053686324) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709890896033) (lf 765702105733611556) (lf 123709890896033) (lf 123709890896033)) (lf 3457353)) (node (node (lf 4228112411) (lf 1053965465221333016) (lf 4228112411) (lf 4228112411)) (node (lf 57729796874311) (lf 1035927977907241014) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 6272586616372495335436) (lf 66528037642313) (lf 66528037642313)) (lf 3416479)) (node (node (lf 10920940892388331929636) (lf 1053958868151468072) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101553901350691461298454544) (lf 1144034160575987784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662138960) (lf 8781587032269226901566) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1008900883859898412))) (node (node (node (lf 106507) (lf 131950455947340) (lf 106507) (lf 106507)) (node (lf 1499315) (lf 8634085127377715462188) (lf 1499315) (lf 1499315)) (node (lf 122610245066907) (lf 1080992561483350122) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 12013723795) (lf 1080958476085461016) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588483047582) (lf 1053965465221333044) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 882798994580340778) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 53330676293657) (lf 1008900880973791272) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314768067) (lf 1080969471202000960) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 8781587010278994346006) (lf 131407411962027) (lf 131407411962027)) (lf 100059182202887)) (node (node (lf 26941055131661) (lf 1080992560946429992) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 981901273039798348) (lf 14295916691) (lf 14295916691)) (lf 1085498367919587504) (lf 9328721972)))) (node (node (node (node (lf 1138821) (lf 9329115188) (lf 1138821) (lf 1138821)) (node (lf 7449485359) (lf 7822239236948668891180) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217428) (lf 139646433427532) (lf 990910679573217428) (lf 990910679573217428)) (lf 8523800679)) (node (node (lf 1187979) (lf 1144034160575987723) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 1080963973643681844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664121374) (lf 936830095480979476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211559)) (node (node (lf 1261056276323049492) (lf 1053947873035026456) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 14161584323) (lf 864791192066850870) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 891817188951375934) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)) (node (node (lf 12013854883) (lf 1144014369366392872) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 8855473088855513284672) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 936849888703545382) (lf 69826438324327) (lf 69826438324327)) (lf 100059182333963))) (node (node (node (lf 2483134469) (lf 954868679756480519) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 9371810775139363586092) (lf 1450033) (lf 1450033)) (node (lf 999917878626533526) (lf 1080980466855444564) (lf 999917878626533526) (lf 999917878626533526)) (lf 69826438225983)) (node (node (lf 2214731789) (lf 126451891093515) (lf 2214731789) (lf 2214731789)) (node (lf 12752076954) (lf 123151745351732) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315920) (lf 936833394015862810) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 10805747853) (lf 139646433067032) (lf 10805747853) (lf 10805747853)) (node (lf 116561454579844) (lf 8634031089679745056822) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394278) (lf 936859782294929482) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391859)) (node (node (lf 88859811084653856798556166) (lf 8053653544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 981901273039798344) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 972885284000301124) (lf 140203773485231) (lf 140203773485231)) (lf 819749693805658123))) (node (node (node (lf 319495) (lf 123154362794056) (lf 319495) (lf 319495)) (node (lf 132504104607919) (lf 1144008871808434220) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272277) (lf 1144034160576233562) (lf 15101272277) (lf 15101272277)) (lf 3514795)) (node (node (lf 7674638256168252833928) (lf 116553870016536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114341567) (lf 1035944469373550644) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 909817293809729572) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244363)) (node (node (lf 10805829787) (lf 1080990361923141656) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745221) (lf 1080963974181027894) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145191) (lf 882806691430170636) (lf 16175145191) (lf 16175145191)) (lf 3441023)) (node (node (lf 1400875) (lf 1080983764853276712) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 123153356161096) (lf 123159329751184) (lf 123159329751184)) (node (lf 1657386792259289136) (lf 8781587035567761784900) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1080958476085461003))) (node (node (node (lf 1155211) (lf 139646433067019) (lf 1155211) (lf 1155211)) (node (lf 1466515) (lf 8855473077860397006892) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 765688911594078220) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227927)) (node (node (lf 46732801122309) (lf 105557411659800) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362477601) (lf 1053968763756265524) (lf 4362477601) (lf 4362477601)) (node (lf 15906660549) (lf 882802293115224112) (lf 15906660549) (lf 15906660549)) (lf 3359067)) (node (node (lf 12953329823) (lf 1144008871808172072) (lf 12953329823) (lf 12953329823)) (node (lf 1053962173196812426) (lf 8265096213702441074752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071986469458493610) (lf 909828290536620064) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 9060286488)) (node (node (lf 3288702989) (lf 1144046255204073512) (lf 3288702989) (lf 3288702989)) (node (lf 14698569923) (lf 1080980466318344268) (lf 14698569923) (lf 14698569923)) (lf 974947) (lf 116557561364532)))) (node (node (node (node (lf 1138823) (lf 981884780365135879) (lf 1138823) (lf 1138823)) (node (lf 7449468967) (lf 8855256905078282829868) (lf 7449468967) (lf 7449468967)) (node (lf 14967054547) (lf 9371927890719907987540) (lf 14967054547) (lf 14967054547)) (lf 2089207)) (node (node (lf 1695889) (lf 1053965465221333003) (lf 1695889) (lf 1695889)) (node (lf 12886417590) (lf 105558217064500) (lf 12886417590) (lf 12886417590)) (node (lf 17114603743) (lf 1071938084302340116) (lf 17114603743) (lf 17114603743)) (lf 3326247)) (node (node (lf 1302683) (lf 116553870278680) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 981884780365283382) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 909834885995774020) (lf 131407277777123) (lf 131407277777123)) (lf 3457387)) (node (node (lf 8338730055520019054755) (lf 981890277923356712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 1053947873974894656) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 1071957877524906022) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 5100601351))) (node (node (node (lf 9463472261) (lf 981890277923356683) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 1008900880974020652) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568218308758) (lf 8634085152666482901082) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 140204310388927)) (node (node (lf 5436088337) (lf 128650914381835) (lf 5436088337) (lf 5436088337)) (node (lf 532525) (lf 8053653556) (lf 532525) (lf 532525)) (node (lf 1585320401054597152) (lf 101165808287776) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326271)) (node (node (lf 120957017735316) (lf 1080980466318344216) (lf 120957017735316) (lf 120957017735316)) (node (lf 12027628456416746422278) (lf 8634058111277509328950) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870067985174806694) (lf 999913475613114448) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249)) (node (node (lf 1035923583015338118) (lf 123151745384488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418185) (lf 1080980466318344264) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 972888582535184458) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 94562832187403))) (node (node (node (lf 1368199) (lf 9060679752) (lf 1368199) (lf 1368199)) (node (lf 132504104607889) (lf 8855392013067104190508) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1053965466160939104) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195149)) (node (node (lf 1812127763) (lf 131948911853592) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117023) (lf 1144030862041055284) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181492323) (lf 792724803009511462) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 10671579287) (lf 131949449314328) (lf 10671579287) (lf 10671579287)) (node (lf 12101532535098593321028) (lf 1008911876090298432) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61030076604459) (lf 1044936278015803404) (lf 61030076604459) (lf 61030076604459)) (lf 123154362793995)) (node (node (lf 11611234467) (lf 1053965465221333032) (lf 11611234467) (lf 11611234467)) (node (lf 131956429430928) (lf 126451891093576) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507192074449) (lf 8781587036667273412678) (lf 132507192074449) (lf 132507192074449)) (lf 1144008872412823596))) (node (node (node (lf 1155085) (lf 1008922874092453972) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 1053936878858616876) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 936825697434468364) (lf 15101305051) (lf 15101305051)) (lf 3424537)) (node (node (lf 30238247673875) (lf 123151745187864) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288670369) (lf 1080992560946430004) (lf 106115288670369) (lf 106115288670369)) (node (lf 15637979301) (lf 972874285662797872) (lf 15637979301) (lf 15637979301)) (lf 3490139)) (node (node (lf 15100813457) (lf 5100699688) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 954868682172563520) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941739) (lf 7969849211738563002400) (lf 1941739) (lf 1941739)) (lf 119855827861528)) (node (node (lf 130304007577771) (lf 94563100688428) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972254741) (lf 1053962166686400588) (lf 48933972254741) (lf 48933972254741)) (lf 1666396739890462770) (lf 123151745187851))))) (node (node (node (node (node (lf 155653) (lf 128651921014836) (lf 155653) (lf 155653)) (node (lf 1062946280693907620) (lf 1053936877918650412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 1144037459110920268) (lf 119311307530389) (lf 119311307530389)) (lf 1859763)) (node (node (lf 9887797121270329483274) (lf 116556286296075) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11437512780695877238806) (lf 864791188308672564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810645) (lf 738671711876317204) (lf 1810645) (lf 1810645)) (lf 3293467)) (node (node (lf 12282159251) (lf 139646432870424) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 139646433427508) (lf 4765294659) (lf 4765294659)) (node (lf 129757540286628) (lf 108864000294982) (lf 129757540286628) (lf 129757540286628)) (lf 3375457)) (node (node (lf 2885984291) (lf 128649974415400) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 8855419045659984740416) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 8560199067492894195748) (lf 1957999) (lf 1957999)) (lf 9060679704))) (node (node (node (lf 1335435) (lf 1053942375476805643) (lf 1335435) (lf 1335435)) (node (lf 16040468655) (lf 7822284272944942678060) (lf 16040468655) (lf 16040468655)) (node (lf 14564253847) (lf 9371954912317672259668) (lf 14564253847) (lf 14564253847)) (lf 1693419988264484952)) (node (node (lf 1433735) (lf 123154631426144) (lf 1433735) (lf 1433735)) (node (lf 1573049) (lf 1053947873035026484) (lf 1573049) (lf 1573049)) (node (lf 140202699612367) (lf 101165137199126) (lf 140202699612367) (lf 140202699612367)) (lf 3391789)) (node (node (lf 14698111123) (lf 8053653528) (lf 14698111123) (lf 14698111123)) (node (lf 46734143692867) (lf 100063611781174) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288199) (lf 1071964472581406788) (lf 135805324288199) (lf 135805324288199)) (lf 3375473)) (node (node (lf 11611185285) (lf 5100863528) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 116553870311496) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 8560199070791429079082) (lf 140203907735783) (lf 140203907735783)) (lf 128649974317063))) (node (node (node (lf 11074117765) (lf 105561169854475) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446953) (lf 954857684640301100) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 1035947769116541018) (lf 66526426865737) (lf 66526426865737)) (lf 140203706269886)) (node (node (lf 14026940557) (lf 139646433427467) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672799) (lf 126450682921012) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025113761) (lf 999887087334047776) (lf 123710025113761) (lf 123710025113761)) (lf 3260743)) (node (node (lf 2214846487) (lf 119854821228568) (lf 2214846487) (lf 2214846487)) (node (lf 48933166964805) (lf 8855446061760190873654) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 1071975467697684568) (lf 66527500755017) (lf 66527500755017)) (lf 3539321)) (node (node (lf 57727112241189) (lf 139646433067048) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553310987325458780586000) (lf 1053962166686400584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 1044953873154637912) (lf 1974385) (lf 1974385)) (lf 1008900880973791239))) (node (node (node (lf 9664798854) (lf 123154362794060) (lf 9664798854) (lf 9664798854)) (node (lf 1080969475564863632) (lf 8855419034664868462636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610379350227) (lf 1053968764695822438) (lf 122610379350227) (lf 122610379350227)) (lf 3162383)) (node (node (lf 12013707411) (lf 94562832187416) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 119854821228596) (lf 17114325151) (lf 17114325151)) (node (lf 1859747) (lf 972868788104658982) (lf 1859747) (lf 1859747)) (lf 3260753)) (node (node (lf 14966841503) (lf 94562832187432) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 1144019866924679232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 828753600967917590) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94560952975371)) (node (node (lf 8633859947400709554314) (lf 1080990361923141672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1745107) (lf 131949449314376) (lf 1745107) (lf 1745107)) (lf 132507057660081) (lf 105562444922932)))) (node (node (node (node (lf 548883) (lf 131950724382772) (lf 548883) (lf 548883)) (node (lf 3288719403) (lf 7084369473998944649260) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1144042956669141068) (lf 119311307415701) (lf 119311307415701)) (lf 8523817079)) (node (node (lf 647179) (lf 1053962166686400523) (lf 647179) (lf 647179)) (node (lf 135802102669463) (lf 981884780365135924) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 855765302188163092) (lf 69825498701855) (lf 69825498701855)) (lf 3244321)) (node (node (lf 48929945346069) (lf 105557948629016) (lf 48929945346069) (lf 48929945346069)) (node (lf 6644359235) (lf 8486367065097252634678) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616103) (lf 127555697967208) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 12013838499) (lf 100060390408232) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 8634085138372831739968) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 882806693175001126) (lf 69826572574823) (lf 69826572574823)) (lf 94560953106443))) (node (node (node (lf 1597603) (lf 1144014369366392839) (lf 1597603) (lf 1597603)) (node (lf 12819226791) (lf 8633941012189639344172) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 8855491114249139077204) (lf 14966907031) (lf 14966907031)) (lf 1941725)) (node (node (lf 1695919) (lf 1080990363466727526) (lf 1695919) (lf 1695919)) (node (lf 12013887643) (lf 5100863540) (lf 12013887643) (lf 12013887643)) (node (lf 1843297) (lf 972859992011636758) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 10403094669) (lf 126450682920984) (lf 10403094669) (lf 10403094669)) (node (lf 46734412128261) (lf 100063611813942) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941383) (lf 999907978054975558) (lf 135805726941383) (lf 135805726941383)) (lf 3482023)) (node (node (lf 56628003282983) (lf 126450682888232) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966972615) (lf 131948912148552) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 999903583229689918) (lf 140203907735727) (lf 140203907735727)) (lf 139646432772103))) (node (node (node (lf 13221798021) (lf 116557292929096) (lf 13221798021) (lf 13221798021)) (node (lf 91882494649641645491191824) (lf 1053936877918847020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287234073) (lf 9371999951612480929882) (lf 53332287234073) (lf 53332287234073)) (lf 3318163)) (node (node (lf 11879587985) (lf 105557411561496) (lf 11879587985) (lf 11879587985)) (node (lf 12953575607) (lf 139646433067060) (lf 12953575607) (lf 12953575607)) (node (lf 123709622460577) (lf 792723703497883684) (lf 123709622460577) (lf 123709622460577)) (lf 3490121)) (node (node (lf 4228112407) (lf 1080987063388209176) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 9371981917422762115126) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642281) (lf 828753600296828940) (lf 66528037642281) (lf 66528037642281)) (lf 3359103)) (node (node (lf 1333122667058085924) (lf 1080980466318344232) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 132506252353743) (lf 1035951066443415624) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792662138928) (lf 8191327250706466537534) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1035922479140667403))) (node (node (node (lf 221195) (lf 131948912148491) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 8855446056262632734764) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 1144042956669255786) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 94566053412888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1080987063388209204) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 891806193835098154) (lf 15772442819) (lf 15772442819)) (lf 3424597)) (node (node (lf 10625612834976808763408) (lf 1053936877918584872) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981897982089117834) (lf 105561169952832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411765419) (lf 828753601236353050) (lf 131407411765419) (lf 131407411765419)) (lf 100059182202891)) (node (node (lf 24741897609229) (lf 128650914381864) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 1008922871206674508) (lf 1794259) (lf 1794259)) (lf 1085498367919390896) (lf 9060319284)))) (node (node (node (node (lf 1204357) (lf 139646432870411) (lf 1204357) (lf 1204357)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 8634058127770183745620) (lf 972894631594852500) (lf 972894631594852500)) (lf 8523800631)) (node (node (lf 1187975) (lf 1144034161448697946) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 100063611633716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357932668928030) (lf 972858892500008980) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227943)) (node (node (lf 1269787) (lf 1080969471201902616) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 9371810780636921724982) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 936853185225162814) (lf 65427854647335) (lf 65427854647335)) (lf 3359083)) (node (node (lf 15235080355) (lf 105557948629032) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 1035933475465379904) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324303) (lf 972878685722574886) (lf 69826438324303) (lf 69826438324303)) (lf 105557411561483))) (node (node (node (lf 4630618117) (lf 954868679756480523) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622125) (lf 94563100852268) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621060246) (lf 9372026969911710318676) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1720444884563640414)) (node (node (lf 3288473613) (lf 126453166309478) (lf 3288473613) (lf 3288473613)) (node (lf 11946770586) (lf 126450682888244) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457315872) (lf 738678308946083872) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522871)) (node (node (lf 14832377997) (lf 1008922871206674456) (lf 14832377997) (lf 14832377997)) (node (lf 1630279) (lf 8855392018564662329398) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 972888579313958986) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424627)) (node (node (lf 127005875298467) (lf 139646433034280) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750412361) (lf 1008922871206674504) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 1044942878038360132) (lf 140203773452495) (lf 140203773452495)) (lf 864785690750451723))) (node (node (node (lf 581639) (lf 123154631229512) (lf 581639) (lf 581639)) (node (lf 106114751766673) (lf 8043735273822407524396) (lf 106114751766673) (lf 106114751766673)) (node (lf 15034163412) (lf 8855473106447699329120) (lf 15034163412) (lf 15034163412)) (lf 3547567)) (node (node (lf 1204243) (lf 119852807553048) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 1053958868151468084) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976446263456) (lf 936838891574001700) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375437)) (node (node (lf 10805829783) (lf 1144040757645852696) (lf 10805829783) (lf 10805829783)) (node (lf 57730333810761) (lf 9372026953419035902006) (lf 57730333810761) (lf 57730333810761)) (node (lf 16108036326) (lf 909828289194442764) (lf 16108036326) (lf 16108036326)) (lf 3473791)) (node (node (lf 10994466657705893576714) (lf 119854821228584) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 131955422773392) (lf 1144037459110920264) (lf 131955422773392) (lf 131955422773392)) (node (lf 132507192107241) (lf 8781623064364780814404) (lf 132507192107241) (lf 132507192107241)) (lf 1080958477897957420))) (node (node (node (lf 1269899) (lf 1008922871206674439) (lf 1269899) (lf 1269899)) (node (lf 3557072917) (lf 1035922480349102124) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253801626) (lf 792710509358350348) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277079)) (node (node (lf 14295408787) (lf 4832264216) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389105) (lf 1080990361923141684) (lf 106115691389105) (lf 106115691389105)) (node (lf 15235326117) (lf 891809492369981488) (lf 15235326117) (lf 15235326117)) (lf 3391835)) (node (node (lf 15100813471) (lf 100059182432296) (lf 15100813471) (lf 15100813471)) (node (lf 8634058124478159274122) (lf 8486457142587358347328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1062978719843958954) (lf 936849888300892192) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9328721944)) (node (node (lf 11068262641749675245580) (lf 819749693805723692) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 1144030862041055308) (lf 14698569875) (lf 14698569875)) (lf 974931) (lf 119852807651339)))) (node (node (node (node (lf 1204359) (lf 981884780365135883) (lf 1204359) (lf 1204359)) (node (lf 7449600047) (lf 819749698234925100) (lf 7449600047) (lf 7449600047)) (node (lf 14564352199) (lf 8486511196778003169364) (lf 14564352199) (lf 14564352199)) (lf 17114783927)) (node (node (lf 1302667) (lf 1080987064931844192) (lf 1302667) (lf 1302667)) (node (lf 12886417590) (lf 954868679756480564) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862863) (lf 720658412878430230) (lf 140202833862863) (lf 140202833862863)) (lf 3457321)) (node (node (lf 14698143899) (lf 123151745351704) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 1008906378532159542) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 936856483760046148) (lf 128108608643271) (lf 128108608643271)) (lf 3506539)) (node (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 9371999937318829768768) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 7674737338654227218470) (lf 132507192090855) (lf 132507192090855)) (lf 116557292929064))) (node (node (node (lf 10000343173) (lf 1008911876090232843) (lf 10000343173) (lf 10000343173)) (node (lf 26941055115281) (lf 1053936877918814252) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777753) (lf 8855446081551400173658) (lf 1777753) (lf 1777753)) (lf 140203773386943)) (node (node (lf 5436219409) (lf 128652189565034) (lf 5436219409) (lf 5436219409)) (node (lf 434221) (lf 139646433034292) (lf 434221) (lf 434221)) (node (lf 123710025212121) (lf 882793497022201888) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 120957017735308) (lf 116556286296088) (lf 120957017735308) (lf 120957017735308)) (node (lf 12027736546106338197510) (lf 8855419040162426601526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 1044949471886901328) (lf 1908841) (lf 1908841)) (lf 3424633)) (node (node (lf 1035927981061849222) (lf 126450682921000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 116556286296136) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 1044946176573243466) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 94567060308012))) (node (node (node (lf 1630343) (lf 139647037456456) (lf 1630343) (lf 1630343)) (node (lf 864788446912544912) (lf 954857687056285740) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275482) (lf 9371999954911015813216) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244301)) (node (node (lf 3422740499) (lf 8053391384) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 1008926169741606964) (lf 12819292335) (lf 12819292335)) (node (lf 7181459491) (lf 101166210940966) (lf 7181459491) (lf 7181459491)) (lf 3490125)) (node (node (lf 12819095707) (lf 1144046255204073496) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 1035933474257174592) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 8560199054298754662412) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 126452897726475)) (node (node (lf 15772000427) (lf 1080987063388209192) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 1144040757645852744) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 8191291228506517274698) (lf 132507192074417) (lf 132507192074417)) (lf 1144008871808172043))) (node (node (node (lf 42334217707533) (lf 1035944471588290644) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307581975) (lf 9371999926323713490988) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853205) (lf 972854494453497868) (lf 14832853205) (lf 14832853205)) (lf 3490073)) (node (node (lf 30238650343447) (lf 126450682724376) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115624272048) (lf 128650914381876) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906414757) (lf 1044931879700856880) (lf 15906414757) (lf 15906414757)) (lf 3162463)) (node (node (lf 15101075617) (lf 116553870114856) (lf 15101075617) (lf 15101075617)) (node (lf 44535388872717) (lf 9371900858127027437632) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 828753601907441700) (lf 15906726061) (lf 15906726061)) (lf 123154362794008)) (node (node (lf 95119232770189) (lf 954857684640104492) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 1080983764853276748) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023651) (lf 123154631229492))))) (node (node (node (node (node (lf 286725) (lf 128649974415371) (lf 286725) (lf 286725)) (node (lf 1062946280693907596) (lf 1080958476085526572) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 126451891093580) (lf 117112149942421) (lf 117112149942421)) (lf 1728691)) (node (node (lf 11611021453) (lf 1144030862041055243) (lf 11611021453) (lf 11611021453)) (node (lf 101717107957927) (lf 100060390408244) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 747678911131074580) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 12282224791) (lf 864791188308672536) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 864791188845625398) (lf 5033730115) (lf 5033730115)) (node (lf 129757942939812) (lf 114361558433872) (lf 129757942939812) (lf 129757942939812)) (lf 3408225)) (node (node (lf 2886000675) (lf 131948911951912) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920055308) (lf 981890279936835648) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929895) (lf 828755801064947750) (lf 62129856929895) (lf 62129856929895)) (lf 8053260299))) (node (node (node (lf 1597579) (lf 1080963975187660854) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 8043645201829859950636) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 8634112170965712289876) (lf 14967005383) (lf 14967005383)) (lf 206716307161192)) (node (node (lf 1695879) (lf 1144037459715145824) (lf 1695879) (lf 1695879)) (node (lf 12819259563) (lf 1080969471201902644) (lf 12819259563) (lf 12819259563)) (node (lf 17114587343) (lf 882787999464062998) (lf 17114587343) (lf 17114587343)) (lf 3178801)) (node (node (lf 10805797013) (lf 139646433034264) (lf 10805797013) (lf 10805797013)) (node (lf 46734412161093) (lf 1144014369366540342) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 909835985507401798) (lf 128108608413863) (lf 128108608413863)) (lf 3408241)) (node (node (lf 94569074278532) (lf 116553870278696) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 119852807848008) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058063) (lf 909828291610361904) (lf 132507192058063) (lf 132507192058063)) (lf 131950724382760))) (node (node (node (lf 13221601413) (lf 105562445381696) (lf 13221601413) (lf 13221601413)) (node (lf 62125695639569) (lf 981879282807177260) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972287513) (lf 9371981937213971415130) (lf 48933972287513) (lf 48933972287513)) (lf 1148553160883421374)) (node (node (lf 10805715081) (lf 139647305891960) (lf 10805715081) (lf 10805715081)) (node (lf 11732417495893667069982) (lf 128649974612020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890961617) (lf 1044923083607834656) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 4228128799) (lf 1144034160575987736) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 1008906380142968886) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 1044957168468295774) (lf 66527500754985) (lf 66527500754985)) (lf 3187075)) (node (node (lf 57727649128487) (lf 1008922871206674472) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553901283135817486237712) (lf 1080983764853276744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 1071984267011932264) (lf 62129856716849) (lf 62129856716849)) (lf 1008900883591462956))) (node (node (node (lf 9664798852) (lf 126450682920971) (lf 9664798852) (lf 9664798852)) (node (lf 1466419) (lf 981879284820557868) (lf 1466419) (lf 1466419)) (node (lf 122610379350219) (lf 1080990362460094566) (lf 122610379350219) (lf 122610379350219)) (lf 3211535)) (node (node (lf 14161191059) (lf 954857684640038936) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 1144034160575987764) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 1044926382142717990) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 1318945) (lf 954857684640038952) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 954868679756578880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245323) (lf 936849887629803542) (lf 131407546245323) (lf 131407546245323)) (lf 3489857543)) (node (node (lf 1417261) (lf 126451891093544) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 1144046255204073544) (lf 14698586323) (lf 14698586323)) (lf 132506789224625) (lf 9060286516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 819749695013699628) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 131949449314380) (lf 121510330671253) (lf 121510330671253)) (lf 8121147495)) (node (node (lf 647199) (lf 119854821228555) (lf 647199) (lf 647199)) (node (lf 105015642841239) (lf 1008906378532012084) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 882786899952435220) (lf 69825364451407) (lf 69825364451407)) (lf 3277089)) (node (node (lf 48930482233367) (lf 954868679756480536) (lf 48930482233367) (lf 48930482233367)) (node (lf 13356277955) (lf 8633941017687197483062) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 130854232850542) (lf 57731273252903) (lf 57731273252903)) (lf 3359079)) (node (node (lf 15235063971) (lf 1008906378532012072) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1008911877701107776) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574799) (lf 891813892429758502) (lf 69826572574799) (lf 69826572574799)) (lf 9060122664))) (node (node (node (lf 7158066364012550996100) (lf 1144014369366392843) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 8855301941074556616748) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 1053958869091172436) (lf 16577716375) (lf 16577716375)) (lf 1933532)) (node (node (lf 7600842271574581133446) (lf 1080990361923141643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12752142506) (lf 116553870278708) (lf 12752142506) (lf 12752142506)) (node (lf 53332689952801) (lf 1044917586049695766) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 14832328853) (lf 131948912148504) (lf 14832328853) (lf 14832328853)) (node (lf 14295802051) (lf 1144014369366573110) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 1044943974328762438) (lf 131407143297191) (lf 131407143297191)) (lf 3506545)) (node (node (lf 56628540153895) (lf 128649974579240) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 8053686344) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 909834889216999492) (lf 140203773485287) (lf 140203773485287)) (lf 139646432772107))) (node (node (node (lf 1105927) (lf 119856096297032) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 1080958476085723180) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1080983765390327898) (lf 66526963769369) (lf 66526963769369)) (lf 3350935)) (node (node (lf 14027071633) (lf 4832165912) (lf 14027071633) (lf 14027071633)) (node (lf 12953575599) (lf 981901273039798324) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 101166076723236) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162443)) (node (node (lf 6375596055) (lf 123153356161048) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 8855491097756464660534) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129453998121) (lf 7453232280287582666764) (lf 62129453998121) (lf 62129453998121)) (lf 3383707)) (node (node (lf 1333122667527872550) (lf 1144030862041055272) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 132506252353681) (lf 1053965465221333064) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792661942320) (lf 7674755369545411149892) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053936877918584843))) (node (node (node (lf 352267) (lf 8053686283) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 1008900882584829996) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 1144046255204139120) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 1220629) (lf 1144008871808172056) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 123153356161076) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 972870987127914538) (lf 15772442787) (lf 15772442787)) (lf 3473749)) (node (node (lf 10625756950164884619280) (lf 1080958476085461032) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1053955576127045770) (lf 1144019866924712000) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458690250) (lf 936849887898239002) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 105557411430407)) (node (node (lf 3020251149) (lf 1144042956669141032) (lf 3020251149) (lf 3020251149)) (node (lf 1728707) (lf 1035944469373550668) (lf 1728707) (lf 1728707)) (lf 1085498367650955440) (lf 5100699659)))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 1335429) (lf 1335429)) (node (lf 4228243499) (lf 8264961094718503436332) (lf 4228243499) (lf 4228243499)) (node (lf 990909030104334484) (lf 8855419056655101018196) (lf 990909030104334484) (lf 990909030104334484)) (lf 7986798647)) (node (node (lf 1302673) (lf 1035951068658057312) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 1144014369366392884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 999880490264281108) (lf 15101321435) (lf 15101321435)) (lf 3260711)) (node (node (lf 1270031589404983306) (lf 1144019866924613656) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 13624729795) (lf 100060658991158) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 972881982244192318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391851)) (node (node (lf 12013887651) (lf 105558217064488) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 9371981922920320254016) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324271) (lf 999900283486847014) (lf 69826438324271) (lf 69826438324271)) (lf 9060286504))) (node (node (node (lf 4630683653) (lf 954868683447631936) (lf 4630683653) (lf 4630683653)) (node (lf 62125695688745) (lf 954857684640268332) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108004269683425430) (lf 1144030862041350228) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1720444884563640382)) (node (node (lf 5435957261) (lf 1144040757645852683) (lf 5435957261) (lf 5435957261)) (node (lf 104465551409306) (lf 128649974579252) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457250336) (lf 747685508200841248) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277119)) (node (node (lf 14832279693) (lf 1035944469373550616) (lf 14832279693) (lf 14832279693)) (node (lf 56629748359235) (lf 954863184614424630) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076843046387410583718) (lf 1044946173352017994) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3252619)) (node (node (lf 127005875364007) (lf 116553870311464) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434569) (lf 1035944469373550664) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452463) (lf 1044943977549987910) (lf 140203773452463) (lf 140203773452463)) (lf 864785695783780396))) (node (node (node (lf 1122439) (lf 126450682888203) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 8265096202707324796972) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1035951067651424352) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1543675923) (lf 123151745089560) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117047) (lf 1080980466318344244) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013430876934635680) (lf 1044925282631090212) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391821)) (node (node (lf 12819112095) (lf 1080992560946429976) (lf 12819112095) (lf 12819112095)) (node (lf 99135754527527676485877828) (lf 954868679756546112) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 936849886958714892) (lf 1925227) (lf 1925227)) (lf 3506559)) (node (node (lf 90068884478223274941366282) (lf 1144034160575987752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670224) (lf 1053968763756265544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107217) (lf 8781650085962545086532) (lf 132507192107217) (lf 132507192107217)) (lf 94566053412875))) (node (node (node (lf 1400971) (lf 1008922873824018516) (lf 1400971) (lf 1400971)) (node (lf 1387137825643986964) (lf 9371981911925203976236) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 882782501905924108) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293463)) (node (node (lf 14295408773) (lf 5100699672) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389089) (lf 126451891093556) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906709701) (lf 909823890879496240) (lf 15906709701) (lf 15906709701)) (lf 3440987)) (node (node (lf 123708011454623) (lf 105557411659816) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388921925) (lf 8634031095177303195712) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 972878685319921696) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060319256)) (node (node (lf 97318390292645) (lf 864785690750517292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1008926169741606988) (lf 1744981) (lf 1744981)) (lf 811091) (lf 123151745187847)))) (node (node (node (node (lf 1335431) (lf 1008906381149601846) (lf 1335431) (lf 1335431)) (node (lf 11879702699) (lf 9371765739143089799212) (lf 11879702699) (lf 11879702699)) (node (lf 14967054535) (lf 8634085149367948017748) (lf 14967054535) (lf 14967054535)) (lf 2023655)) (node (node (lf 1433739) (lf 1080987063388209163) (lf 1433739) (lf 1433739)) (node (lf 12886417590) (lf 981890277923356724) (lf 12886417590) (lf 12886417590)) (node (lf 14967070927) (lf 738672811387944982) (lf 14967070927) (lf 14967070927)) (lf 3195179)) (node (node (lf 1269907) (lf 126450682888216) (lf 1269907) (lf 1269907)) (node (lf 15235375299) (lf 1035927976699035702) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 972885280779075652) (lf 135805726957799) (lf 135805726957799)) (lf 3285391)) (node (node (lf 29139809902627) (lf 1080969471201902632) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027448523) (lf 1080969471739166784) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 8560226090190170095654) (lf 140203907735787) (lf 140203907735787)) (lf 123151745089543))) (node (node (node (lf 11074084997) (lf 1035933474257109003) (lf 11074084997) (lf 11074084997)) (node (lf 62125695672361) (lf 1080958476085690412) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332425) (lf 1008926171352268890) (lf 53332287332425) (lf 53332287332425)) (lf 140204243271902)) (node (node (lf 9731940489) (lf 131949449314315) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 116553870311476) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 891800696276959264) (lf 123710025212113) (lf 123710025212113)) (lf 3547567)) (node (node (lf 120956615032972) (lf 1144030862041055256) (lf 120956615032972) (lf 120956615032972)) (node (lf 15503777987) (lf 981884782378696758) (lf 15503777987) (lf 15503777987)) (node (lf 66528037642343) (lf 1071971069651173456) (lf 66528037642343) (lf 66528037642343)) (lf 3449251)) (node (node (lf 1035927981531652230) (lf 128649974612008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192777) (lf 1144030862041055304) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762365821102) (lf 972891881070067792) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 94563100622859))) (node (node (node (lf 79174032212100) (lf 139646433034251) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080969475564880044) (lf 9371900847131911159852) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558297154224209946) (lf 1080987063925211232) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260685)) (node (node (lf 5570224147) (lf 139646432772120) (lf 5570224147) (lf 5570224147)) (node (lf 12819292319) (lf 1035947767908483124) (lf 12819292319) (lf 12819292319)) (node (lf 1892579) (lf 882796795557085222) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 14966579355) (lf 94561490010152) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 1053947873035092032) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545429098538) (lf 828753600833699860) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 2684551175)) (node (node (lf 11745452195) (lf 123153356161064) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 1080992560946430024) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 8781650092559614853200) (lf 132507191877809) (lf 132507191877809)) (lf 1144008872681259052))) (node (node (node (lf 9887652990688889487364) (lf 1035944469373550603) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65424633159703) (lf 1080958476622889004) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810651) (lf 1044912088491556876) (lf 1810651) (lf 1810651)) (lf 3162395)) (node (node (lf 84022336846697872777953286) (lf 128649974415384) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624272032) (lf 1144042956669141044) (lf 106115624272032) (lf 106115624272032)) (node (lf 129757943185604) (lf 1071953477465129008) (lf 129757943185604) (lf 129757943185604)) (lf 3244383)) (node (node (lf 123708011454609) (lf 119852807651368) (lf 123708011454609) (lf 123708011454609)) (node (lf 1495239061920104516) (lf 8265123235300205346880) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974509) (lf 8560036937906308562980) (lf 1974509) (lf 1974509)) (lf 123154631229464)) (node (node (lf 97318390243469) (lf 981879282806980652) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 119854821228620) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2023635) (lf 126452897726516))))) (node (node (node (node (node (lf 548869) (lf 128652189450292) (lf 548869) (lf 548869)) (node (lf 1062944631225090188) (lf 94566053478444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 1144040757645852748) (lf 121510599237829) (lf 121510599237829)) (lf 135255098540210)) (node (node (lf 11610988677) (lf 1035947767908483083) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957911) (lf 100060658843700) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701915) (lf 792714907404861460) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 819742003734659206) (lf 1008906378532012056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 118759604944984) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 11208532131) (lf 8053489704) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 9371927879724791709760) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 828759099599880230) (lf 69826572574827) (lf 69826572574827)) (lf 139646432641035))) (node (node (node (lf 1335443) (lf 1080963973643681803) (lf 1335443) (lf 1335443)) (node (lf 12819226795) (lf 8265006130714777223212) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 8855473099850629562452) (lf 14967005335) (lf 14967005335)) (lf 206716307161176)) (node (node (lf 1433759) (lf 1144037459110920203) (lf 1433759) (lf 1433759)) (node (lf 12819259547) (lf 105561169854516) (lf 12819259547) (lf 12819259547)) (node (lf 17114587295) (lf 891795198718820374) (lf 17114587295) (lf 17114587295)) (lf 3211569)) (node (node (lf 10805797005) (lf 119852807847960) (lf 10805797005) (lf 10805797005)) (node (lf 42336097181701) (lf 1053942375476985910) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407143526599) (lf 936857583271673926) (lf 131407143526599) (lf 131407143526599)) (lf 3441009)) (node (node (lf 1368103) (lf 119852807815208) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 123151745384520) (lf 14966972619) (lf 14966972619)) (node (lf 132507192058031) (lf 972878686393663536) (lf 132507192058031) (lf 132507192058031)) (lf 9060679720))) (node (node (node (lf 11074183301) (lf 1144019866924613639) (lf 11074183301) (lf 11074183301)) (node (lf 91880723694654925561987088) (lf 1008900880974053420) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865689) (lf 8855491117547673960538) (lf 66526426865689) (lf 66526426865689)) (lf 3195139)) (node (node (lf 11879456905) (lf 94560953106456) (lf 11879456905) (lf 11879456905)) (node (lf 11732696719620923834398) (lf 131948912148532) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709890961569) (lf 747687707224096804) (lf 123709890961569) (lf 123709890961569)) (lf 3424585)) (node (node (lf 6375612447) (lf 1035951066443415576) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852103) (lf 9371954895824997842998) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273269289) (lf 1071984263790706792) (lf 57731273269289) (lf 57731273269289)) (lf 3219847)) (node (node (lf 57727649128485) (lf 1035944469373550632) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553901350691461298487312) (lf 119854821228616) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 7969930293024530235454) (lf 62129454063665) (lf 62129454063665)) (lf 1008900880973791243))) (node (node (node (lf 1138699) (lf 128649974611979) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1144040757646000230) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 10403111059) (lf 1008900880973791256) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 1035951066443415604) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 792727002032767018) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 53328528744465) (lf 981879282806915112) (lf 53328528744465) (lf 53328528744465)) (node (lf 120410416439491) (lf 981890277923455040) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245291) (lf 1044936278686892054) (lf 131407546245291) (lf 131407546245291)) (lf 9328558104)) (node (node (lf 26941055131685) (lf 1144040757645852712) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 139646433427528) (lf 14295916739) (lf 14295916739)) (lf 1085498367919587536) (lf 4832264203)))) (node (node (node (node (lf 1106053) (lf 8053489675) (lf 1106053) (lf 1106053)) (node (lf 4228259887) (lf 819749695282135084) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217476) (lf 1144046255204073548) (lf 990910679573217476) (lf 990910679573217476)) (lf 8121147447)) (node (node (lf 81605370723245044590002182) (lf 119856096542810) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 100617327796375) (lf 1053942375476805684) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393756454942) (lf 891794099207192596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326241)) (node (node (lf 1261056275853262868) (lf 1008911876090232856) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13624713411) (lf 8855301946572114755638) (lf 13624713411) (lf 13624713411)) (node (lf 56631493189671) (lf 882809989696618558) (lf 56631493189671) (lf 56631493189671)) (lf 3424615)) (node (node (lf 11476983971) (lf 1080963973643681832) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 9371954901322555981888) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 909828290939273254) (lf 69826572574767) (lf 69826572574767)) (lf 3489988619))) (node (node (node (lf 1409392645) (lf 105562176553024) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 864785694508711980) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568621060294) (lf 9371999948313946046548) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2089087)) (node (node (lf 1187857) (lf 126452897874022) (lf 1187857) (lf 1187857)) (node (lf 12752142490) (lf 119852807815220) (lf 12752142490) (lf 12752142490)) (node (lf 53332287299617) (lf 891797397742075930) (lf 53332287299617) (lf 53332287299617)) (lf 3522869)) (node (node (lf 14832328845) (lf 8053686296) (lf 14832328845) (lf 14832328845)) (node (lf 14295801989) (lf 8265096208204882935862) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266394310) (lf 1071965572093034566) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359091)) (node (node (lf 88858040197222780681601030) (lf 131948912115752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 139646433067080) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485263) (lf 936856486981271620) (lf 140203773485263) (lf 140203773485263)) (lf 94561490010123))) (node (node (node (lf 188423) (lf 123151745351687) (lf 188423) (lf 188423)) (node (lf 132503030849709) (lf 94566053675052) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426767385) (lf 9372026973210245202010) (lf 66526426767385) (lf 66526426767385)) (lf 3482023)) (node (node (lf 14027202705) (lf 5100601368) (lf 14027202705) (lf 14027202705)) (node (lf 12953575583) (lf 1008922871206674484) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 882795696045457444) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195211)) (node (node (lf 6375858207) (lf 1144037459110920216) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 9371999931821271629878) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 7453250294686092181516) (lf 66527500509225) (lf 66527500509225)) (lf 3408255)) (node (node (lf 1333122667527872548) (lf 1035947767908483112) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 131956429430990) (lf 1080987063388209224) (lf 131956429430990) (lf 131956429430990)) (node (lf 13577312605488242360368) (lf 7969930296323065118788) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 1080958477629521964))) (node (node (node (lf 614411) (lf 9329115212) (lf 614411) (lf 614411)) (node (lf 1466531) (lf 9371954890327439704108) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 738667313829806092) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211543)) (node (node (lf 46732801155093) (lf 100059182432280) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356162593) (lf 1144037459110920244) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638225061) (lf 101166882029616) (lf 15638225061) (lf 15638225061)) (lf 3490133)) (node (node (lf 10625756967207516225552) (lf 94566053412904) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1053962173398212746) (lf 8043735284817523802176) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071986469458690218) (lf 828753601639006240) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 105557411430411)) (node (node (lf 26941055082509) (lf 131949449314344) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 1053958868151468108) (lf 1728659) (lf 1728659)) (lf 1085497268139327664) (lf 116553870114827)))) (node (node (node (node (lf 1597573) (lf 100060658843655) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 8633895976193365557292) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573102740) (lf 981901275053113428) (lf 990910679573102740) (lf 990910679573102740)) (lf 17114783975)) (node (node (lf 1433745) (lf 1035951066443415563) (lf 1433745) (lf 1433745)) (node (lf 9076653868811560468630) (lf 105557948629044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862875) (lf 1044916486538067988) (lf 140202833862875) (lf 140202833862875)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 5100863512) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161600707) (lf 954863182198407222) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 891820487486259268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441003)) (node (node (lf 15235113123) (lf 954868679756480552) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 8855491103254022799424) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 1044936279760633894) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 9328721960))) (node (node (node (lf 4630814725) (lf 981890277923356679) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 981879282807144492) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568620961942) (lf 8486511200076538052698) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1720444884563509310)) (node (node (lf 3288604689) (lf 1080992560946429963) (lf 3288604689) (lf 3288604689)) (node (lf 532533) (lf 131948912115764) (lf 532533) (lf 532533)) (node (lf 12986944728738332016672) (lf 792721504474628128) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3309887)) (node (node (lf 87971266199692) (lf 1053958868151468056) (lf 87971266199692) (lf 87971266199692)) (node (lf 56630151028807) (lf 9371900852629469298742) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266164902) (lf 972891877848842320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375481)) (node (node (lf 819750800901554310) (lf 119852807847976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750395977) (lf 1053958868151468104) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 936859785516154954) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 94567060275244))) (node (node (node (lf 1237127) (lf 131950724382792) (lf 1237127) (lf 1237127)) (node (lf 132503030833297) (lf 8634031084182186917932) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 9371981940512506298464) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 1812111379) (lf 126450682626072) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117039) (lf 116556286296116) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 1071946880395362340) (lf 1859683) (lf 1859683)) (lf 3440973)) (node (node (lf 14966595743) (lf 128650914381848) (lf 14966595743) (lf 14966595743)) (node (lf 12101532535098593321030) (lf 981890277923422272) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61030076801099) (lf 972878683977744396) (lf 61030076801099) (lf 61030076801099)) (lf 9059893259)) (node (node (lf 11745468587) (lf 1035951066443415592) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898670224) (lf 1080990361923141704) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192107185) (lf 8560226107782356140102) (lf 132507192107185) (lf 132507192107185)) (lf 94567329103916))) (node (node (node (lf 1663115) (lf 1008922871206674443) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 8855491092258906521644) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 891789701160681484) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231)) (node (node (lf 116558232961156) (lf 116553870114840) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691323553) (lf 1144040757645852724) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906709669) (lf 936845488643768368) (lf 15906709669) (lf 15906709669)) (lf 3473755)) (node (node (lf 12953329809) (lf 4832264232) (lf 12953329809) (lf 12953329809)) (node (lf 44535388921869) (lf 8855392024062220468288) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 1044936279357980704) (lf 16175177963) (lf 16175177963)) (lf 116557292929048)) (node (node (lf 97318390292621) (lf 94562832252972) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1035947767908483148) (lf 46734814781461) (lf 46734814781461)) (lf 679987) (lf 123154362794036)))) (node (node (node (node (lf 1597575) (lf 1035927979182309430) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 864785691287486508) (lf 11879702695) (lf 11879702695)) (node (lf 16577716441) (lf 8855446078252865290324) (lf 16577716441) (lf 16577716441)) (lf 16577781943)) (node (node (lf 1695883) (lf 123154362990688) (lf 1695883) (lf 1695883)) (node (lf 1515702) (lf 1008911876090232884) (lf 1515702) (lf 1515702)) (node (lf 17114587355) (lf 747680010642702358) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 14698111123) (lf 128649974579224) (lf 14698111123) (lf 14698111123)) (node (lf 8338874188302428700867) (lf 1053942375476953142) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 999906878543347780) (lf 131407277777095) (lf 131407277777095)) (lf 3309935)) (node (node (lf 29140078370853) (lf 105561169854504) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448519) (lf 9372026958916594040896) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 8781587019075087368230) (lf 132507192090831) (lf 132507192090831)) (lf 123154362794024))) (node (node (node (lf 13221568645) (lf 1053947873035026443) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 94566053642284) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 9371954915616207143002) (lf 66526963769429) (lf 66526963769429)) (lf 140204243271870)) (node (node (lf 10805715085) (lf 131950724448368) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956087) (lf 119852807847988) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 936836692550746144) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 120957017686156) (lf 1008926169741606936) (lf 120957017686156) (lf 120957017686156)) (node (lf 1035941177349128326) (lf 9371927874227233570870) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454243913) (lf 999917873659625560) (lf 62129454243913) (lf 62129454243913)) (lf 3473785)) (node (node (lf 8486322024707295297670) (lf 131948912148520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750363153) (lf 1008926169741606984) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762097385646) (lf 999913478834339920) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 954857684640038923))) (node (node (node (lf 79174032212100) (lf 139647305891912) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080961229026328720) (lf 8265123224305089069100) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558295504352788506) (lf 9372026976508780085344) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293453)) (node (node (lf 10134659219) (lf 94561490010136) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 1053962166686400564) (lf 17114325175) (lf 17114325175)) (node (lf 1925347) (lf 891803994811842598) (lf 1925347) (lf 1925347)) (lf 3211601)) (node (node (lf 12819095703) (lf 819749693805658152) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1080969471201968192) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 936849887495585812) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060024344)) (node (node (lf 15772016811) (lf 1144037459110920232) (lf 15772016811) (lf 15772016811)) (node (lf 5704933443) (lf 128650914381896) (lf 5704933443) (lf 5704933443)) (node (lf 132507057856721) (lf 8781695128555888640080) (lf 132507057856721) (lf 132507057856721)) (lf 100059182432267))) (node (node (node (lf 9887797105876965343236) (lf 1053958868151468043) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 9372026947921477763116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305045) (lf 675621317093015572) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 10256524826167014998022) (lf 131948911951896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115624206496) (lf 131949449314356) (lf 106115624206496) (lf 106115624206496)) (node (lf 129757943185572) (lf 104465953783870) (lf 129757943185572) (lf 129757943185572)) (lf 3318163)) (node (node (lf 1008911880453079184) (lf 123151745187880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12248998395249496195084) (lf 8486484164185122619456) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177901) (lf 882806693040783396) (lf 16175177901) (lf 16175177901)) (lf 126452897726488)) (node (node (lf 130304007577741) (lf 1008900880973856812) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522401300) (lf 1144034160575987788) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2023603) (lf 126450682724363))))))
set_option maxRecDepth 524288 in
private def p25866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a41594ec98afe081a763c2cf01593b1611081631d413b0e0b18e069d8316fc2de84e50ae53afe25783c29d7b0c0c19c46898cb21a2275cc3af1d71381e1178e069d77137c2b94eb98c763a3a75bc37b00fd3ad6257816c9d67177c3164eb189ee18b274ec30d0661001e00383389cab198c72a4e8f845e16fa743ce150349398630c863c9c17030c0444313862600b24adc1330c591d3618983110c0d1d2630c84990c791d1e38484b08e8b03dc241813a8e7b03341e8473587ba0c941fd47338c420a42397c0691d391a9602886a48e5702c4730451b80b6146a390c38d1d0d1c7e10b8e8e8e3b14ec70540fd828603f238cc21312b504560358114835f01440d7408180d202020eac06d03a9045e035811680fb01a403e436380de0d8a19cc05306710cee029833a836301440d84101809e040207fc04f01fd0d86037836080ff01a403f408380d2020a387c3bb06f90d9603783648e171cf439946d58e7a1c3a363c73d0d8d19e639e86788d9b1d2436a46a38e921a8a006c7350019198e3a286628d7b1d1436646af8d7a1aba384c70b0e111be638586f88ddf1c2c37746db8e161b6a365c70b0d951c4e39587188e231cac38846d98e561b62364c72b0d9117e63a685f88e1b1d3438947018e9a1c3235dc6bb0e411bfe35d87008dcb1aec372468d8dfe1c7a324c71d0d19191e3a386468bf31cbc2fc400d8c920032323c64700193abe0a08eae9c4b01d47124e2380ea388a1b5c07706d502260388088836f01640db436d80ee0db21b8c07706e106ee02c81ba837301640dc41bd80b206f20f1c07503c50cfe02d833e820f015c08341bf80b206fa34bc15300ae1a5a757c06b01ae0452756c4eb00593aae2548ea987d611d2753c57b04093a962ce86428d6f1bfc35b467d8e8a19f207ec0d5021203f2751c07302ba3a82334c2290b81023e334808e80bf00e402a805e9c0b00f47024e03807a380a750c0cf1d3f0e840564e9d9cbe020274dc0c700c701540314065807e01921e2c5c507893a661af89a69d2f0be40bf46bf8d7e1b3e3a386ce9d2b01d410e80ac86df01dc1b74e9384ae02b272dc08f1cb603fa748c45106610dce03b83729d1f052403580d904f63992746c09904c119b6336808e9d17102c2294dfd895a37f2331c663011d1a9635281b08e631d2439885f89d1317941304e87895a0f2235ac71d0d69395e006808f1cae191a34fc6ff0d3d3a162ed8dfe8d8b1aec3624e8385e6176c1304e5f9cbe023a740c04303f639fe0c481a48ccb1994047467f811e19fc08a4dfd811e0f246fe86628e5301643944e7d87ba0fea0e9c06d03a539ee37286bb0cc1197e34f86ff0cbd39e63058e77890e1aca326c64d0dc91a6e395869a9c8b0f742238e448ca319443774729843e1ca273ac60b0c491bce3a486f29ce712cc1ec86268e771cf439d466b8cd6023a374c7490dd139c60bd82fe8e971d343a58e3e9cdf0e8c0564e6d875e12a2144c05702be0a22735c2b7146139a601e8e0e9ccf015406480628d271cd4349406180aa00ec0304e65809e023c72d81008cb31d1c32c495b80da01440c2895b03aa1a4434ec7470d39398e0bd83009cc30504047807f1cbf198c3a286568c9b023c326866c8ccf199c04746c18e6a1b024adc185036125564a8895b0b222552700c03d1c011a9e32c87470d4d397603b839d0159396672c808e8ce31cd43384e5b8ce21cd43334e598cd2148c07e46818e3a1a0233fc67f1caf1d1c3324e558d0e05b2729c0b71c9f05ac0478e4f0d0d1a5e06f81068c97192c34b4e518e9e1c563a4871485130a2408346a58d2e023c325866a848f091c04786a51c9f1d143314729830e06da327c64f0e51393630586351c97379c3114e49802e391e01581a480bb00fc02e405f817a017a6f4c60b1bd138762d1863e8d6711241de85491c39194e32986b2832306440c986069c8b0ff4721c6ef0c4e194632887408cab19543a54e418c1a150c3114e3f8c1618da356c7490d59195632a87370c4d38f630586269c7706340164e398dd60ff2358c74d0d6138de25886e90e921c1271ac3dd07f91cce39985f88dd71cf4375467b8ca219ea373c6e70de31d343784e338de21d3439b4e318196096a717c17b09a938b615782b104de078a715c2ff1c53096412880ac9c4f174c3164e25832e08a40f14e23844a078a710c6330b92387e3a5874d0e4538763118e1b89620f6639d873d0e0d0f3e1e7809907b138662a589629c2f004c01483309c2b062c0c482b29c270abc15980750312089c0f14e1185a20aba707c05500c110de18a84369c1b01dc1d2831506e5382e7058d37069234a2705ce0b1a760d2c6934e0b86a60d1c696467380b6187419f45238e3a19ca28dc33f0a36148c3034e09813e0294016418d831606343034e07875e02b2702c0c51c011bee3a286fa9c070154063805e9c03015402f4dff81960be41304dfd8e8a1b7221bc077074a0daa218c4370bfa10c26fdc4bd0c5937e621984310c3a37da6f9c077061e37ca6fbc39f1beb016c186833e80bb0154064805c9be70e741b54df18c1e11343134def86be157a6f6c35f08bd37ae30585350a7214ec2c18de98c4a18d46f3c7371bcb1d343a54de38a9e112431443e98c1e189a1f3c3e707d200b20dfc18f044a06fa0e4c1ad039137861dc83bd1801) (q (ReplayFast.packedGroup 6 0x754350869d0d7619941228596847708f411d868d0b2d37de24c87491db211447cb8f811f42133434b828d07c610bc2078df70a4e181a0b9c1731f793f2638986f69f8f168c7e2c6170c793f0e30686229f830f8c7dfc6210c0d3ef624084d09f77186c16a86409f730fac237856508713c662438f190bea17cc2ad8e510c653c662438f191f613ede30586229f6b18ac09d813900820222795c4ff09fa012c7954fb38c4210ba7d8c48708b13ebe2c284d90ab53eb611885ca9c3b185c70e4fab86ee36ba7d4c3bb06be36da7d3c3b90b913e9603b807308fa11ca7d1c5d907ad3e861f184990c3210ca7cfc4850b06190a768c5771da13e7607b813c8aeb15cc2ba85770b7d3e6e2cd85e89f3301c403a858104093e1e038807504aa3e1a7c9c07100e63e4a7cbc47f08a23cfa346c68d0cd5207e307860d103d3e562a586249f2712040bd813a9f230d7c2ad4f8f86be11627c6c4411c693e2e03b807308f63e2a3a2c071004200440398745026d3e2e1f284748047004401181a49f131d5438484b48a3314643034f878afe081223bc3eb093e11da768c07700ea3b42329c60f0502189c32987429f0b1bbc7c1c74107d13e0624c84ce9eff121c22d4ea980ee01cc7544f7d813a024412f4f7b8b3a17aa7bcc225031e06e27bbc21f1ee5065e0228088832b06540cb86069eeb01b4105866a9ee7061c0dc436587220c1c19d86bf06c93dc606783d49edf0e541838f6d8a220cea7b5c6110c6905560aa80ac9ed3032c0ab80ac9ecf08740f1825f0aee15b23a5c74b0e6d3d7602b8f5c9e5f0fac7974f659eaa02b403982b29ec73c542ae4f618b963d7e327873e9ebb016c2184f5b875a18f27acc45706c1197e0f4865e9eaf011c07b465f80fa197c0e94f5580ea089c0564e5b809e396a7a9c04b00593d4627386a78c3e181a0c1c20b0306079c0ea424986ee07bc04086a7049115961d285649e9b17cc3114f478aba0af40e882ac9e331be43aa86f70e26161c2ad85f10c65098e0ff80c101110976131809704b922d6165859384d20ab2246c48d0b2618ca443c8870601225e6f28632910f3b1426a487d88fe18b2432c47f081d21561f584708fff161c31a47cb8aee18b22b2c315067d0dfe42a8565116a01ac03780691e32225c3e5837f10fa11ec4328f47110d1f2e3ff8f4f0f953c6678c88551e9a3d3e2c0862c9e9b11fc1bf887c9e9715f42f74f498af618b2795c30f06613a4e2be862c86ff3a4c795806f00d21bdc36c8865076e0c941bf4f47876e3ca437b86d9070112ce24384b29e8b11ec1f284109e87048409e46d38da6157a209c3e308253d0630084ff09fa012c18883309e7f0f8c2084f3d890218b279dc4790c593ce60ed82b28abf161c2af4f3789be15b2386c17b05f91b4e38686d29e5b1c142584f29890e117271cc06b00de3c241ee8e390de93c4e39c8626915b11f479748a989c61384016483d87ca11ba2b2cf290c5a3ca42b286f70e261b6437a873b1e26225c037806900da15e42c088a910ca1f2c2b08381057217c41d8883d02f622b426a4f299e263a4e24088969a9f01bc036855e8eb7093c749456580d601bc79683db0aca117c44345658aca3c4c44b84991e5a17f431e859d0b523ca43ad806700de01a403683f11a9e0db42394d4f8bfa18f42d485ab0c8211b40ad80ad079a0aa42688f071a9d3cce2d585a9015a05cc1e684d082f316ac056417382f205cc0564f2d9e26225c24c8f291e5a221c797c12108e122c639d83e8915b10ec31388b08acb22b478988971e5201bc034806d1e5a221c24b88650aca11cc23785fd0c8218f42c18f331152157c38d86db1e5d3cce0ad822f1e26225c3ad806700de01a403685af015a18b42b38d4f01863c1c26845659e26225c24b8f330c3218f42b2862c9e6b15e43164f339cc20ea42dd822f1e6318643204f2f87020ee442a4f2d9e26225c794806b00de3c2422e845f10fa12141ed861908a210bc2668df7081d3ca6035806f08f211fc7944f2b80d601bc241847d1e53221c784887c9e4f095417f4f2383b615ba789cf231e2618b2792c1db05593c8e035806f00d2120c23e887d110e219478486f70db20e041db88549e431b6437b4f1f84aa17aa789cf13115a15fc78c4f1b8312078a789c6191e263c6a78ec06f00d23c4278dc06f00da16042bc87cb1152157c2c1863f05720b4441e4f1380de01a438d86db1e253c663e587ff85761ffa78bc2d10c8218fc1568229075e16ea78ac73b0e2d3c4e4328f1187760e02787c6f51e1b1cec3134f0b85a218fa784c3dd08bd3c1e03880bf01591a2600981a482d705ac344807c9e0b055c0668e9e9e0713942b64f018cd63bfe35b82c49dfb120409f4e8984420bcc7444efb893a3be61f5846e9def026404b8e8f09ca16f277ac6190c7d3bce06380649de305640834eef87d611e424a846e9d7715e475d4eed84be02ac1e94eeb898a18b2756c4ed1d5914ae293852b0c0d17762ee82609dd301c409e4ee7890618b218cc28705160c5e18c83170c0d19fe03682150cfd3b963a68330873f0e7c19f4ee387c6103a770c5a90c793b7e1ee84589dbb1a4c0d741fd818207f2744c0cf1d113b6e1c686629db3186424c864083fb07f402180889daf05840834ed589be13f2769c5771da316742b84ecf81560f42766c2e91d97) (ReplayFast.packedGroup 6 0x16402a853b0976338c43a884b1129218e431889a90eb227c28985110c46400439b889711491fae36580f9113e0294049805900aa21d42218ce318fe34741a083451a6e35043f583d698ff007c00783308fd71a942a88fdf11291b2e07c889f00b6015436588750886114c69446cb84fa1b2c07c805b00aa029404987eb07ae226c69388638772218a3f5c4091d251e862a18549112a400c44d46cb80b6015469484bb81f212ea13ec27d00b601546474609814a024c75983d284fb015464a80f900aa09f41a18c8d061612ee3bd844f113d0c2e00f800f06133e5c198427d80aa324c20c841f04fa12ec25f860884fb015402c8c8500ae31fc644804d0eb2227c7d08c911fb63fc41c5834906120c2c3d08c9904fa141c28c8c8700aa0164642879f038213e464145198bb6154a13ec75904fa2252185c0a10126015405c80bb19023a5c643430980ae015463f80a10126052c0a18c8b1fc2320213ec055191209f402c8c8500ae31fc02687a100163264132851884fb015402c8c850146024c10c8217041a32646458e83190d002e33386c10676002c18583091cca09f436547a18a22086433386c10676002c18583091cca09f413c86cb8c4617e62fc87368c1332447ed90051fe114de328862281f3015425583bf01f23e8464840f989560efc02d805501f23e8469340f98fd603e41df86790d96182428885368d97160c02d80590a76142429988af0a9e1e8233cc0a50126015400d867907ae334c69b8f571d16102468d83451d6234ea33cc0550cf21b2c7458fa11a7632c61a28d1a8d970294049805507a234da33cc0550cf234dc3528d428cf3015422984091d66389c69e4609814a024c02c805519c63384672845308121b4229bc3bf01f218242c183bf00b6016429985368c13015400d8fa119a634dc7ab84091d6112de3c186271c8218a4304877f0a763e0207cc3bf01f21fac25b87070e7619e4088875f1bc61e0a350c4dd09fd1a5602c805519c63a2c66e46918c0217ec21a464b9fa6339207ccfa101f1143e314835904771b2c3a040f9877e0294051805b00b2015467080f90e3a34dc69d8449087a401c1a18881115e346c20690010a2234f471385be81f301541df8d3908763a2c68d8453060600dc1a284091a7603e40458cf7025704ac31641af8aa61374281412b8146024c2f0858104bd022e02b80551952050c02c8ce10302070405b808b01b503e602a806900d631e40958cb081b7083402686650cd61a84323864b0a26143c06d80dd035e17e407c87370c461e0a045c05900aa338410680571952050c05280a1009a022c1cc8337072234f40d88d310d221a5432386b501b232c4235823b0951404605280930da11cae035872aa01f0a7c806c2691f81401e224843d1102212e30e884a8a6f401c45745338a6e17ec299500b81424026049817ea00f386c31446d19d660f5a1dfc05b00aa1b441df8d02a00b13d431650038aa23fd630e8f8090d3182c31943bf877e1fae224844b0f050efe02d86d100aa016466f8057194e0ecc1df80a101261fac65e817f05ea34440a5827b042e1c7c6578127024a31dc647806901aa39923f5c05b0da201546948057194e0edc3f58d2d069e345c7458c8f02121dd23f5c0550da2016c02b8ca7028634a4229805919be0ecc1db83bf10d21fac64780d502123fd410c820d1a5e176c67947eb80b6015469484090fd618b42bf82bb0f7521a61db83bd10d11b461de86d1076e21a27f0c2f502fd1b461a4834700aa1b446a0845300aa0d241a38d41068234842038e929fa3185c7e846d186820d1c1d983b7014a028402a8fe11a3a340468f90030da212a420f84831f4618b42e98f0b05391b4602a8d1f07ca11ec36884751fef18b47b7c0a5003e3fda368c45500aa016466e846b1a320c1c1b086d10d823dbc7138d22a00701541a0834708a634727ffc30706c13f8600f800f066213d41a38ffb1fc23ffc800c61910953ffe05280a109523ff623d862c9ff713d47fcc4070c593fde2bb836c9feb1d5c72d48258432083468685db19dd2076412881c9fe7016c02a8d030692342a7f8c05b00aa325c1a48c8e995b016c02b8055195a0d246534fef80b60154662834919793fb62be84fc9fd709541804fe98ef60edc3ba4fe780aa34027edc05b00aa323c1a08c8c9caf01547ed4825877a209207cc0fb01f2395a7f2c0ef07fd3f8e0778c929fc3015469f4fdf80b601546a185111a511e6e3cd884b80b6015c1f184348f371e6c3bd8777087a1dc23cdc79b088a1104428479b90ea112c425478d8f1a03bc3cd4fdb9fb6322402b80551fbb04246514fdb80aa32e27ecc01b001e03da7ebc57906d93f563098fd48c6f1d1c31b4fd58c661d1e3a387549fa7070467d4fd180b601642d185369f9f18b424183308bbb028c04985dc9f9b0b4417f4fcb88fa18b27d1c05900ae0b7c13482969f43029404983d09f03016c02c871989ba14d2352c0a501263e8a350c20d0d491a6613482ae8d1b0c0c1a183388d0700fc70743ad875a0cfa32fc0a9013205fa08ac30f06d5002630d863e800b06440db400383d2001408a80030012197a002c6830d021a7c32e81d3000a01f232fc20b0cbd165e1f6831d0c0d08ee317863b1a260bbc16341d580de15640c281d50d4a06c438c869904821aec2cb41d58476))) (q (q (ReplayFast.packedGroup 6 0x20942f28d0d19de0e6405b808e87f3075402a8d0106061a5468387eb00b2336c26586a51a1a0e647b640ff80aa075418486951a0e029404983f900aa007402b8ca301aa32e40a180fe86130c2400e471f84fa029404983d1006e18b238ec0a501260fe4336468b8286035407f467584fa3bac1e8466d9f42191e2618f5c8bc7007c0078df31e8a0cc2184c0ed014a024c00f800f06120f422b3c1ef00f90fe626583d0877f12ac1df42c9803e003c38e41d580b6015400e80571a06329c06a83f91a520b2465e8109028603fc338868b0ace178c69384c50c8e02c40ea46478956015402d8057194e050c084816c8bc712ac02a805b00ae329c0a180d5021203fc338868b017205b22b3c05500b6015c653801d1a060b2465e814301aa042407f86710d163e8469380b902da0efe25683be876b01b40c28646876702c403f42c980b6015402b8ca701aa0294049856705920f4469342c9a0160bac02a805b00ae329c17a8d110296016466f82f919e6083413d81010cea1adc164862f01760ecc732871f00d232bc0938c768767015402d80a501420e341d98389076a34ac692889b095211947fb456782f60a8a1fcc05500b6007c007856707ea0fe41988d168acf015402d8057194e042c21d80ed0eee120c79f4037803e003c23f8330803b00747d0887500b6015401b8d031a020d04682440380b6015465d8cbf068232f21a8c05b00aa0d4468b8d27069e34b21a8cc8b1a420d0469d4037806e121402b8875190e0d4400e805b08a6100c3d0413186823382088cc79068231d2045ccf1068233da00ec87506a200dc051805b00ae0154026801d0956320404585e30902044468b8cbd194e323c265862d029a349c098838d069e31dc6968069006602d41bd85e119e60834326872f0b8a07940f48d2f19d6159c0f141118902015c02a866d191a329465d814d099618b46458d1b0262348463a80b5022200c427b8cce8cdb015433684cb068a331424085de8cdb0d141818341072e120425580a5014601540268c87192232fc69d814d0c5a04c463c85e119ee182436286ff0676124c28385110c5e34f42e985be8bc317846ff460980d20834059866c8bc7022c43a835100b601546818d0119720d042658d0481b7015402d8d03072e029405186c50dfe0cec24985070a2218bc6418d0c8117320443a803700b6015424080db1a2e022c69681650bbf121430484d083ab177c63b408b80aa016c1a78d27028e18b4051805b00aa013400e808b0bc615dc2bf85d51ede33cc0f18d2f1a4a0834675839b0a16075206dc35108a2036a2efc0a50126177c1e940db806e12140b28875090218b402a8fd9191a0d1406d8c96992b016c02c861d0a69324602b8055194a0d046544c8b869232c2643c0551fb6324206dc62b01b61342642cf5f0b91320e2ec85be990321d41a8805b00b2015466f8cdd06820d146708ce5098a1822452c61d087102060f78080913f132c7d048978a76150c2a4877f0f0215f426e84fc912b03fc24786ff0ced21d61a8887500aa007c0078331081602940498ff119223a441e8487586a2218e007801f09ea3fe419847a18872188414f464d8c9a0f1a3acc66d0dfe123a109c5db0425102602d80570c0217ec21c4355898a102211dc23b06a91c7620383308da317fc21c46cb9a061a561a18d008ca319441fd4351806e12147ae434b86960d4468b469380b6015438e8693068e34ea349c05b00aa1c746a044098c5a09f605280930afa0f4a045c0a501260f4a01bc08b04fa016c02a80370e3a1a4c6948d271a5a0d342048d168d27016c02a871d0d2634dc6a0834108123472349c05b00aa1c741a383431a76102468d46798e9639d2204c40920090cd602d80551a06341c1a38d04806f00dc13e808b0cf20cd233dcd2d0686348233cc093014a0f4c25e8e928bbf003c70585198afe18b20d8c20d030207bc3978081066e196c34981b089771b241ac440d8b5a18fa19ac05b00aa34fc69583431a3e0cd4204c01f001e1034198433580aa016c6958d3f069635141a386091a71084e051809304c104461c58055009a0444674806d0426198c32b8579014a024c02a801f001e160427b808906da333c63a8d1903d60ddc0404111814600742c0857903c5043e30d8fa281f30b2c73840db814a024c2ef83d2811709f401b84511fb100de07c86cb0f42225444f8543097609f402a80371d1621d201bc0f9113e1e8444a8543097610ec30686230e8219ec365875904fa0294049805900aa3a2c229877b0812043c0888695068200dc3688ce0806f0d0419b833500aa144433c803701b61a940458d3881b706040a180a50126015469e83d70bca33f405b81c101b5022e02a86a50a32022c67b46958286227c44a85430c1a188c39b8de50e7e1b2419b875900aa013434a8d1f06b2144405c8d230a3233c4106808f0d6a218c31988a490c708340a1862f0c76343c13d82ef05911e8625d827d1d1603e413e86cb09761e8402a84530812225c8088d1b0aa2218a44bc4bb04fa016c30e80f90d961e8429d843b113e0294049805900aa0d042a883d711363384314873f0c9e13743cf85390b0619e40e085ce8f43227c02a8e8b0f4221d669083411f4234ea3f5cd0b068a340225dc7eb01f2227c02a8875109622542a184bb1a8121d63f586cb01f2) (ReplayFast.packedGroup 6 0x37142ac8da085f30bd45ed858517c10bd62c5858717a90b2630f84dd0a5d09f613e853d0a9626aa13ec9b10a822f6213cc2b303ea384a109c055017a381a0eac3e508e10606303874d026313a4016412b8c16392c3194111860a0dd41b041018a3e0eb207fc56b06d903ee0c78e2281b703140314093874e11ac254408b819605fc12d826109021462026c15f05d100de2db80ab0b7100d60ed8202803b17e4312400b806a002c0ea801d00ae01540768cab068e0d0c6548ca504fa03fc6fd8f5c806b015c02a800b03aa00d401b8c9b113e3244654830b195900de02a800b00ae00d40ea8fa1192232a41648cad077e04ac6508cad00aa015c02c8c9f09f232740e0879e806b0d54005805700aa32a465681d5192200d427c8c9c806b015c0058055195207546488037195a00740958ca100b2327c07681c10ebe3e5c3c6400b81f600d400e81d500aa0404084818100160ec426584bf098a084c661400b80aa075407d8035003a04040848181080613040058d1f068234e2005c01d01b600d407d81010212060420184c70c5a002c310817b0539002e0ea8397029a0074080810901f6100c098835101b600d40c084ab0146015402685e101160834049811100d202cc30486ff092618bc005857905e9002e0ea80fb0262053400e80d5072e00d408081090302399413c84030982102402a8c8b0876016c02c804d066a14e4288800b115d0bd605280a30ba616f2049c093001e1604044421399760d142ef82f8820303ec01a801d0202060622980ed07c6052e241841482031e0c07d8897006a10ec00e80d503aa03b47cb87770c521ce4374810106820e2c73e84ab00aa1de424a8d1f029a2252080c035087603ec44b86290e7e1b241ac801d01da3e5c109877681f700d421d801d064203ec080853b0296042417a414b806a03ec0c0814a85eb143c3c1421981da3e5a0c0c0db020200d427c889f030214ec07d83210876028c02d805900aa0d646708cd30d921cfc18584c10c3a102429c8e850c5233dc0e087a6830300d4080821903020bd4185cffb08a50bd600e80ed1f2e00d421d80fb0642040429d801d06b21b2439f8059113e015467081d5076a144c311888101de20320c0c035020214ec07d843b003a03b43c1877f0c1a188c3a087090616060210cc03501f6052a0c0c43b09721dea0a5c0a50126015433a8cbe820303ec01a80db03aa007407680a5012601541cc821905f20f5c080814b197e3e5c1e8414b880e016402a889f19c2143445785491d2622aa080c3d701aa03b402a850707f209f40c08cbf1a620e441838f9700b20154670900b05ea0cec68986c3029609ec291810087f33fe41ebcff500b2015417c83b50a1a338444f8cb4876b21ec07787fc85f3015469d889f198908661cc80fb006a10ec17c877b096e08643a04399873200740848035087612dc3a087090e7e1b243c180fb064212c42428409192a1dfc2a1835887330074084877b05f300d400f800f1d2106c632a863281f7007407d8109077e1dec01b877507723a4c3c040fb83aa0d2401a80fb0126015400f800f0662101c31684f50b02022463e40fb83aa00d400e80db01da00bc63f83991f2e101c0d8900b05f218b47f480b50692016402a804d09ea13ec6728d3519f633541bb80fa8363101c7f784f503610e660c080351ff231fa0d8c07900aa3fbc27c812b1966082465b81ef0f8a0edc3dd4181814a007c7eb40fb830208340e080810362196c07d8edc81fb050c07e4337834a140a0e9c1d30d3e3dd20b5c0b102d50cd669e83411a4504c602c805502623372184c06900de3532181c3dd0ca1086638484b881ff0294050805b00ae007c007843106623d1480084a8806b007401a810b01da08647cb8c7f01fd08663bd84490f0503fe07684130eee110c3c14035803a0754076805501fe00d41c58337072234dc3bf8d331096178c3bb8d1d04270c943ba403581fe015400e83090eae330402c8ce301b6075401a827b1a2a08641098d41068a1c7c68e421980aa33040ea8d3706820efc68e877b006e1352109c14300b2015467180d51d1233e410680fd816e396a01ac7570286015402c8ce301aa028c049804d01fa19bc1098e59017202c405b8d3718f633e438f8d1d060600d41a283b51a8233b42f281f704bd084e02c805519c6083410b821919f234546a182f30bba084c349430980aa07543368d37068234741848037003a03b479f8c7e8613028402a801d01b6035407f81d50cda34dc1c5900900b20154671804d05f20bd467c8d15041a02ec13d814b0eae396207fc05503aa007405080930212330407f8d1d068234dc184864702fd0c260bd8fa081ff015400e81091982016467180db01da0284049801f001e1c7469b80ff02fe0bd468a827b1f9e016402b862b18fe15f4208881d0bfa181414b40ff806e075402a801d0212330438e90050d25036e00e805501b603fc184810b1a0d0c2602b8055194503fe07f8055003a03b406d8e5703aa3f9c1a0889f1a0903fe02a80db003a03b472b889f01fe341206dc05501b60cd468281d50682340407fc8631fe5036e02a80571946016466d81d506121a543f58d011a0e0c0c07f86770a461b141fc8cb90eae050c1cc84ab097e036c684439980aa015c651814303aa1fac02c8cdb014a024c02683d70d4a)) (q (ReplayFast.packedGroup 6 0x3cf42b18d0f1736322a3bbc4e30eed322e1ad8d211a4a338c66e8c8b18b1337669a878d8c161e9c243843f0f1a1be4379853b0eaa1c143198cdd0961338e6718d249a6b0aec5344d2594c20aec56f4d2195fa346615d8a7a991726ac643c2bb14f12e6e687856306de0e741d48f1f06b62e6c68c8c7b19162e6c68c89ab190d346656f8ce395f626ac5744b9b97362bf22b1cf3d0ac531fe15b8d448ac7343c2b18cc106e1194669a8a9e8ac7343c692865118fe158c6918d0f1c1a0d6c1b78371073a0ea418782c919c61e9c24386f90eaa33d415b8b9299eb1644308863299c7310c5fe8bc70b220c941db8dd08ac7338c6878e0d06b60dbc1b880ab073a0ea418d831d05923cac29d8d2119ea10ec2218bcb0ac607440ac4cf59f6e0adc39c8cf51711338e6878e0d06b610fc4d5836f06e20e741d4831d05923cac29d8fb70e721c5415b860916fd31fe3288d0f1c1a0d6c1b78371073a0ea418e830f05923cac29d8c7f15c62bb45648ce31572121c1928dd498ff31fc5738ab10c12110c78a8e4098ff10fc3c68fb715ba33d439c46518ca231fc68c8d0f087e38341ad836f073a0ea41648dfb056e2e545b1860d064a0edc6ffcf0d0dae0df26fdc2b716d919466878e0d15ca2c0c57783dd087e0dbc565839d07520b2457b8abb064a19447204df7857629926e2c2670e623c4a6ddc2bb14bd368615d8a809a9b0aec5374d45857628ba69ec2b70576289269cc2b9140d34d615c89fe9a672a7415c89fc9a5f34ac696c2b7057628c2695ca0905722aa2692c2550f060dba691c2b71719348615b8b7c9a3f111c47c4d19856e2e3a689c0ab0056078a688c36f06e20e741d48f1f1981343e2be8fca9a030ae45534cfb85a2056a67cc1d1116933de15c8a988e031c0439b4cf58e2a1822679c61f052911b6236860699e329e415d8afa99db0ae45514ceb857227da674c0fb080d339611482ac99c72c0c2c88af499c316445734cdf8a7617a266ec3b10b06179a669c5830ab5331652b82bb15a5178623e85e08593154465e85330bda0b243944cc18056005c660460989b216442ad45f98bf218242ee8cc499a30adc667c2bb144533160908f9c99870aec51545f9804e00a42fc4cc1863a0c3c19b4cbf8662140a287c231040505667d98159085e0ba42874cbd89ba154427f4783873a1e0a65dc5ff1c2132de16f8cb58c361902659c3b706f932c61348f50915722ac57e4caf862a0e941b64cad8c0a0aba0adc50f0c8105660ac815b02be1b441594159855a0ac42ff815908710b7613482dd055921460058850995318643034ca780ee0f9c2078411061e3296079802c9943240c6f88a9490b3002c42c482f801620ba64fc1af0a093276054810699371bcc7964915856e245264cc2b71705325e21f844317a532461de854d0b91323e0778c8d84ce09d21b9c01f06e5322e15b8b8a97370adc5cd4c87856e2e62641c0ef1c89320615b8b7a98ff0adc5d04c7d856e2e1263dc2b71701225e57f889715d931e630982bf0c6931de014801701ed0dce052837298530b7c6144c7587621722629c61d085d007626c860d003930a630d8644984f185c26e853897b7185c29c4bd586e60c7418784fc903b2b3440e8ad29357182c21f8f0f0f4d209629e88250e5f1cbc3a8487b887e110c5e6475f8a7a3f0a385c43f08862f3a2b1c6110b22158c3858713057a1d7a385c3dd09b218442b187170e361c2c37c826510f63c22457c5490c4522ae15f8a8e913f17dc1fe46a585a21a9244dc1130d330b2c34c481d903a2b6244bcae30cee2c0a44ac73b0c51220615e887b82260aba43ac2b716e9218e08982bd0e160994157484b8e2a1c942e448258c22162c319481d95aa19dc56747eb8fd630aa3fec3bd15691fae2c58c248fcb161c2c88bd68fa3161c2c88c528f77161c2c88c268f67161c2c88af28f4f0f747d8478d87ba3ec4305878c8f4300b4138879f87de181a373c3dd1e121b9c1fd479b8b2204aa381c6f10e051e3671986248f070ea42f54781887e0ffa3bfc25304111dee25c83d90c511de62c28c288e971d2c313456389b216442b147778312140a17ac2f517b91dd62c38e4c8ebf1d4c31a47578346140a397c73b1ce91c862c58f6a8e3f002c3f2471d856e2d8237fc21d04c11b1678a855e8d8708a42f446a58c86190430b83508d3f0a7c17e4695887e11044804003841e000a33fc1490cfd03fe1d480fe8acf02dc2b3421380e2084a01ac57b00691a4e21d879a810300c404046778b0e3c6205ac0b51d6d19d605c87208cdf11f477c44b788f612da088c3890221024e0ae8092876700bc1d9466d8c3237da32dc47d1e5d039e0738ef08c8f15e479b45698ad238922eec5dd0112182600a80170bf3078c055836c8bc713642b045e18242177e23886050565177604b809903c600ac1b645d3875e08a405645b999a2070467a45b7857a39c22acc3bb0961148e15482fe8a270adc15d87b28a1f17fc15644cb84620bfa263c5810af21f32262c6290e761b5a260c2d11e6112fe0bd8fbc896f04840ea441385761f42203c2690521100e36d872c87f3185c78543d785aa00221dfc21f03790ed60c381ba87330dac75d439789be15e427f43618ba23d7c31443558c0a0a521a8c3a9045215ac2dd433b875e058c31d84a8866b127c42a430b9b76) (ReplayFast.packedGroup 6 0x1a7a3e4c48304d20b7c15687c903c6138c80647c985be09a41568d35045230a41f18421081d128e10e81e2863f0604241831f07ca3e2c25b8121094611d41b6802b044e17fc74887c585a238b415884db845218fa18fc48303020f8c30c840f082a289c07980f509b6129420e836f05761f143e48ca5063e00b226dc1810c32136a69ac26905be186c72b829699f70ebc31f48e9855a15a430344db9d220dce16886408303120c0c083e5096e04842428475074e1f3c2078415083e03d451382270c0609a419b83731a9a368415d8a7f14822874262c60f0d650dce0c083e50906048423a84b7074e1f3c20a80f5081e107c51382270c060cdc134843b090a0dcc2628c870576136c53e8a1b0776161c7ea44c5844e180c19b82690c16131415d8f1311d21d1e2c383bb0e8d23a650c87dd91d228f43eccdf10fa70edc70d44c58c4e1d0415d870914963cbc25843378afa0cda1b9c483030212dc1f2812108ea0e9c3e7837309891f3e187836c898b1214207843b0f86182c69a86270e6e0aec6f28a6b091b161c4344373830212dc1f28483024211d41d3856306d9060626287d9090a0dcc24687dd1a26060426d8df706be19dc15d8a7c89b70aec5274181865e0cb41f1860b1dd60aec789835f0cee136c3e787d309ba18740c04a2784de138c303437386e61f641f184850906103c20e841f144e12346898cfb1dd637da67dccfb0576293c53e8d1986be19da67dc483082a03d4079860b05763c4c1af867709b61f3c3e984dd063e3aca246ca27091a36ea513cd350fbb344c67d8c868fb3376c262ca271b4234643ec83210fba344c15d8a7f14ce294452083bb06be1524262837c9dc7152431447dd889a112449247d99a320dcc2418d1305761f6453f8a6714a21f741dd835f07c6105407a83cf194a403c6db4ddb944e0dcc6ed8f311a263b8c6fb4e7987760edc5e241819cf20602771c2bb1dc53cc66ed8c869e5f0eec1db8bdc9bb7289c1b98d13079e33ec6ed8eeb9dd60aec5318a370b0e0eec2248f2e9dd72fec7758ba50b0e0ef4797c5491e3f32147db4ddb8c16121c15d8f1306be19dc6ed8f19876e28f2789ca4d0d6628ca67dccfb1a713be626c85911e8e3daa778c44d0892247a771cee30cee0d7c5274ee3890e29341af8ee28e8f1d1c4344eeb889a249a771ca3d079e0edc6ed4edd82ee0bfa75bc2bb14c5289e6a68a271b753296241860109c6138465284149d6700b41378606944f34d4246c48d0f870aec536448d9a26123419082bb14d6291c51c858706be0ee42a4837d08061722246cd1309060adc15d8a6b144e291c1af85870f86182c759848d14293ace34c88b5022607446f787170e361cec37c86271bda10ec1ed840e9d633d8473a4e7984e2181a735c58b0a7a1722689c4831d250dce03b8373074e024c2548ca7814e058c71648a5834a1402368c3bd0a92321473a44db890e19dc6a28a7086e70aec25b83731c1a120c73c8e0706b6136c5408a7f1cd6344c50e860f06de0dc4054802b0052005c18d8ca70876189c08387390e2a3ebc4528a7489b70aec26d84b706e6120c73c8e070da22994531860b0b0e0dc4522802b002e0eec653843b0c4e1cfc3278a370a921722368c4b706e63834241835b0cee29f43058eb11a260dbc1b880a9005600a400b831b194e10ec31381070e761b444404eb18cee0adc51644db896e39e47038e911a260aec50a8a6b14de29b452f87c306b612362468549147112362c386131cea37a439c873f0e6e0b0416187150c9e37942af855b0b96172424684db0176074a74bc18d0349344e45a836f1a260dc2748c2bb056e289a745c1131d1309a416f82ae9d0b0744741c26905be0ab273cce071d0639e474285f988fa17e42f04e85990e39e469a835b0576295c53089ab14f539e625b8e78830300b4137818099d322d41658ce89cf339e46434e838d4a330a69cc2bb14c133ee15d8d388d4b1a9467d4b4f8c16183c5a74e799a6a38347038cc306de0dc405580a9005600a400b831b063a0c3c0f188b5066e18ac207843b0576292c5308a77142e0eec30781070c4e1d0438484b1090e10e430c8a7a9a7329dc53d8e791475330e15b8cc2843f087c2f44aa79a722a9a732c3db1f65396630f84e90c0d395e07d82ac9ca30ae4504422785660abc11381e29c0f381c1b882c9090614642b14e4b876e12c2719c2bb143d389e15d8a289c4b10ec7714e238c060ab2703c2c908f63a4a6fdc57d09ba154427e4dd58c3a181a6d5c26905b60ab2662c57f1ff9330623d83e50096011c20a4881890e1bd43a88f2910eb220471f45638afa3302164c56305923314687856305920dbc1d4839d15a615fc78f88749a2316443048e511ed50b266878d1105911dde3bb81e295a32b3456c8acf1b562b42688c57d1a21374615d8a5a99c70aec5294cdd8afe3c7a164cce30ac6343c6908cdd16de2dec5b884870afa38341ad836f073a0ea41648d4516e536ae2438d4499bb0adc66e42b584d20ad266ecd211a1e33742b18acf1a1e2b3456c848706b635145688d0f0ac62b3456c848706de0dc405580a9063632c456c8a9b15120ba415f829b1b5535163048e5119e933b66768a029a4315f479e45638ac6338e6878cdd86de186477045638afa158a645c2b71449280655082b914012e6e0db85388ac7)))) (q (q (ReplayFast.packedGroup 6 0x29bc51c8a5f0c16110c19284bb9c8639f2114ca2719c60aec52e8a4314b628d4305848708920edc0c0ce1b0c4d04960928d351f423a0a092c0a1024a1a541348181045212ec5648b0315722b8c57d87a786be0c941db87a71e420df225dc89b157e2abc5728325076e182c313897d0e7e153c25d489b95a21bd444d81130d3234ac67687d31b8f0d7c3d34ad18e761bac73e83210c52189c7a2860b0c1a37ec57b489b9ec63c24565835f15f908a65608ab115b62ba41af83250dce226c328418181422af456c8aad159a2b4c567835f090e0edc40e8ad11b8e0602092c229024a3f0c63f41258142374463f8699022632943e182bb1502299453c8a4f147e121c09240bf827204f405f80889b8f044c2a8857d1c2508a67c08fb301421a647e18113116a09a46e382bb045215f47ea8fd91eea29042a48a7e84530aec3bb80970156087411483d10bd63f5429d8f410d4e3f647ba8a410a8629d27bac43f1ee93f665318549146d3f5621f86290e721cfc379864f1faa29ec5288a671faf0f746f64fd59ec629845318a451fa70eec7e7c5870b911dde3bb81e31f53005401583309eeb182c7ba4dc78d32044c6e382bb148e28e452f8fa914d13ece7c08fb31f8722d47d08d349f6702847c086990226289c15d8a5714a629745218a35090e0d7c1db844903013e067c08e89022639dc15d82b71d22330c5108a1f144a10fc7d4c35f1f470c943734fa18c360b7c1348cb7001215a421386069f3b2d5c1928b669c271fdc70984fe8d4f13743534f819cee34b415d82b71d22330c5108a251eff0d7c4d54f759e1e3d8a7b7c48519e93d8e1ee8f7e938f271c2a1854513493ba6601832517a539de0508cd09bf3127c32d4ca5994a13c26e5c43f1b8f110c223891a99ef3d8c3124bb598fe2a9a4e3cbb50a9e271a3e7ccd10f9d329e15d8a3e994b11042228bd09943308c226893c969708f47584a2785762952417cb45087a2c8a406c2670c1e09fa34bc6971bf11fde30184e3044d1dc63b88b708fb3183457b47cf93f60ae454d47c98a8a2aca34ac69515722bb421e8ad68d2b1f2434a844915591f265588443159d1dc62248b548d272cbc2218b1a89e32534491843d12750a7604d8ca6814b029438f41f180161dc200cc07300323baa087cdf70559029615b882e8147182c307860d1695028605084f1065e0cb40528483053a3a4c1f18619144e028c6e5810f0d26371a051c6191d260b441b9862d0c7e129427a80a31b8e01cc775410f8f92372c6e3810f03e220323e4c7fb0fee371a278c48307ca12dc0908475066f0e9c3e7429d814a0284197832d1a260a741f187c9066e13c43ec844d190b112447944f184d21a6416588b50c4201cc07d8a27052e015c6e34337814a0284689829d0f92120c31684f1201a1f6422483368f931f2464249f387760ef4555489795fa121c56f47c991f20c5e2278ab0824b0d7c1db81808143028418b848301423a4c05287c907c6103c20a843b112e049455381f183e23db42a4833683e33db44f9860f03e234ca4f9ca83114b0ae44f941f18c461ce439f874119da1b3432787090fa60eec1af85d109720e0417881f113e9225e56d8ac115d227fc5768aeb151a2ac444b835f0c1e0ee47ba86228fa733dc4fc470388b213160898ee8883f13642c2855c866f27dc15c8a96830312c4381845c8143029424180a107ca12dc090840f082a121421d80f5083e289c113860304d20cdc64281810a7622920c0c7d3098a2ae455d8181156913161de8ca1098a2c0c54985870c263882262c181098a2a52650cafb169e1aca3e9cac715fe2c043e98ab6990b2bb444b8c848143029424183e3081e10ec689829d01421f666508f31112e1f642a48abb1556346455747d9958e2b8458088ff156e2a4424387d89943328464240a187c609a4310900d144e02840398226994339dc6528f6f15ca2b2c5048ca107760d7c7bac7390d9a0d840f883809edf161c7db812b0e7e121c3278abf1cf2172273bcac715c22c0455b84870fa71f4c7db4ca595f22d3c55a8afd1cee2b7a642cac115d22bbc5758ab10b0e3edc204c3b91909028624183e3082a03d407984e309c2329470480a1095210224aec975057225727b6ca0505722a927b5c227027204f400a817701113d7610e8f478182097a7a2cf450a92152c4bb4f45930a153c55b4f378a9615145794f3195f23cbe2a48ab4912f2ac42a48aea853b2bec5718ac906be225a0c0c5870255029615b829d065e0cb40c0848307c6186451380a51b8e01cc6e582d11dd5029630c8e93014a20bc1688ef50c5a13d40514eeb855e0ac403a8df69dd312146ed4eb380e601d415840a381463e042dd41978182065a6e5c091013605fc3a24dc79bee00b408e82269af335e46e384ad1b9537de137827100590c7e0398ee8853b060414e8317893e12da14ec31f0906060474987c9062e0f8c252841506de0f3c09282b70539049630c82d10d3e049415880750f890a7614e8df69c1b0ac415780750bfe1f1264ec0ab0132097a18bc48303023a4c1f1841501e61f2418f83171bb60a7430c83cf056e32746fbc2bb198628945108fa914593276706836f193a10e26edccbb06e50c5e24183e3082a03d407981810f9201cc08c81070c3210e4513805b005a0c5c15386409b430b4417e4d4d85a2) (q (ReplayFast.packedGroup 6 0x29fa695c3b71791347e2f9845a9a030adc7b64ce399c62a92676c7b319d7161457b4ce3857628b2669c4d90c2a1614668c1ad0a2d333e7848fc90ab5330e15d8a3685031ac41404aab955631fa64dc35f06f931fe7198a9695570adc6754aa799862a8a545cd3d1a652a266618cec94df333c54d4a6994420aec54c4a49886610d41d584a894530ee41be4041827204ec02080f6942b08b40024a0f89fa012c0d249fb877a0d824b2c44b17751c4e05483d08be31bd437b873b0e2618942f8855c92b3152c1218360916302a41ea489b847e08f44cb481d87da32a23fbc23f047a26623f8ca6305722e0a3eec3a706dd1f4e19081ae8f8b0fb430347c38a961e9e11e83608f37161c758477782263f5a2fccabd159a2b4c1af881c844f1a0c69d40fb824211f42fc80fb044e3dac00a802701ed03ee23e812101f51d561dd8f188ea30c941db843d0e5b38dc73e46ed8e121cb232ac3bb076e2ee22eec24312cd02fe05f835d808a04f20e4c23d03910cd61dd85cc853b391c19840fb8c0a09c423a83a706da005c07b80be8143161462b401d803a04841ae80fb140e02843cd8d008143007409080a11a1e0d7407d8aff15da2b241dd8afb140e2c0c2fc8587090a0a7434c8a930e8e1d4c32785cd047a261a14ec35d154e03ee00e812108fa0cd437680a1003a0484687835d08fa17e4242829d0d32177421f80fb0ea219545658a950776183c0c046558c16195424647518d322b145a787c481f704843fb847d1602182c32a8af91c7e33d443482bd01f62bca2eec485157a2b4c56c8ad50b0e182c1dd8e210a9625ea14ec4850c5a0a740b28d2b19da1f4c7b683bb1f12123214ec29d02763ed40388097013238b476685dd1d551bb6050835d159e347c00e81210eaa1e6c37687510e760d7434c83e915191d561ae86508ddb028400e8d0f06ba2bac57485f90eee2bba1aec0a1003a343c090847d0dda1a643cd85f9090a0d743e182bb14f2293c5408a7d14360eec3a3874f0eaa1b3438484b502ca04ec1f5807908ea0d6c1c047478b0e184c31940fb85620abc2c180fb0c0a17fc29c8caf08e90d76050801d02421bb43cd85f9090a1a64687835d05761e9c21f87f10fba1d1c30786270e6e1d046f28709091a12c41dd8a508e8f283c3a38a1c8fbb28643ee8a4c8fe32d3c53b8a4b0f8b0eec0c047a7890a295c52e8a4314b2182c2c383bb1c42152c4b2435d8142007409086ed0f3617e42428d0f057629bc5348a6b0c1612343a8873b06b91e6e1688e0c8ddb1bb463f478d874e0db2376c01d024211f419a80a1003a17e42428e771d221bb4696860b056e0aec50f86b3145917e6090847d0bf211ca376c1210fee11f42be86ed0a761544696843f056e3edc15d8cc30e6e28a46f28cf50f03121432d4777890a1232377c587047e3ac2376cf2b1e8211d236bc5830c79194e4ac85f781de3e322cac189094512ee26e850086bb3e544b441ed84ce0a020b5c57d197904962628ef50bea334a03dc57d0a0900760b580a10d2a049425d801d15922ae456b8ae315f60f74524401d82d6028409284bb0d2a1f1400e8abf155e2a2c4fe8adf076e0ae454e807b15ca1e9c1f4407b957e2abc1db83250fe63e141fd87810bea17dc1f086d706ba183c31387390e821b3438a8709070a12c425c807b03da122c2ae85950c62194c0848e5a8daf2abc192837d11621b5a00ec3dd003a1ddc37689f7156a2a141af860f05722a5c78784c48ddb0f7419286ed1cfa0d7c3778f83151d1dde3bb8abb156a0d7c33b8ab70afa1e323bbc3dd064a0edc3768e7d06be1ba444b8f2c803b0f745628aab150e183c3e9879b15960b44313873f0c9e007456389f30a921acc7cf85c8803b0b445558ac50afa3a4c70e8ac30a86007413282af055a04a43bb821d05fd131622c84c508bd1e6e30784870d662b1c7c28e7d064237ec56185430f351f160b580a1024a12ec34a8abd155a2b3456989fb076e0d7c3e285f5142a1ce43668715070207b42b047c595a60d7c4fd87f111362b6430c8a150e721bcc6f682b902261f1454d4a1587d22a2244dc48719363ec225dc69515822ac45468aed159e12ec56d416b824a05aa114c119025238aa0b5c2291136285415d816b14ca29e45278a3f144f0f741af843d0ddb0c941db86ec82d70adc15d843f144e29145098a370c1e0c941db86270e721d0436686e90e120e143c084b1097200bc077814702d5289e21f82b705760f745138cd10c1e3c3431386f50e721ba473e83251476287c381c35f0e0637b2668c3dd141a285c524c325076e0d7c376c3fb06fa1b643764a27941e288452582670c1e0b4431387390e62136452486171c3a0dcc2428f12942b0aec5368a471472285452f844309770c9430784ba913708a40508a2719a20aec5218a5b142228d43078449076e189c3d3c7410e1218642588557890a0dca114c0a10452226c15d855714ca29e45278a3f0f4e2a022abc2b7057610fc2ab8a13146e2914533860f064a0edc31387390e821b343748709070a1e0425884b9005e03bc568c48b02d5155e21f82bb0aae2b4450e8a4114f6183c19283b706be37fa568c43f0576182c4d584871e1a0d7c3838e4b1475155e1ee843f0576283c5288a4b04ce183c4d584871e1a189c3a887390c66155c398489b814208a415d8a6d148e) (ReplayFast.packedGroup 6 0x1a6414f47518d2a0aec7da4281949e299452d8fab0ea1028e54d80a31cea1a4c39b826705010c6e18d836a95bb344c56e4b17857229b2349c69308922c5a608cbe7186a30447d18c508ea31d4451f4add8afa3cf4618857d1e7a114c7f948979bd219e42428e070cde225c56e4ff380be25927f8c2b711e53f262be8f3d003a137c2818043034a3f2470a4fef845606e23dbc22f0b811c7e38f87b687570eac19f4e09887610c25b1c3690c8d0c0e5b1830296b31ce43748e090e821c243798b59096211641ee8bf3076e2ef2704cc3f18463ba473e4345868a34a2670c47d07e6047c70d847d153a11c41b6811f1c112b766708ae88237046c2384897912e121c2c88adc8f2b002c66687949f13166c3234b17962e2c6c21f8b229e9b26b47bf89a29b9f3d342f74d0388a63e2233fc61f04da181a06bc0d70cfd33366e78ccc86930d246814fe98c421e7a7f3c4df0ae639fc27f4fdb9cfa297a136c26b04d9382e0228e0a9fb3025c04c85c09f6b28d42784fab94da121c5324dcf9b9e33ba136c26d00593e861d083d09ea308b40dc49199ea224642268bb29ea3111c21f891a9e9b0f441d185e88363182c0d84f3382d232961db84b892cb0a8c68344f1994a13c44b28c20970f2a6c5c34e8f87a217aa6e7c1c119b534ae1db8358994318841f7826d0c0d104624183e7005a03cc20840e581ca2e3264bc54312ed318615b899e95372a6c64b8ca098631dc415b869496c72d8c5b6832516f52e566a88fab1b592e1e5c3862917ce314461a8c110ea231825c3c7390e821ba43848b591cfa2ef45f98e4b18452d6661f8bff1a5612c259ac6210c0a0a42417c82f16691dc63b88b6116f210f45c647718ee2110c21f8b5895372f9c61a843d18c103960728a9a86072e845ca8b6316f62e1c1818e40970b012407b40e5970a121c5c640e381c60394303412b825633ba5d2c2a305212a7623e846e95372dac5c28b790ea22d8254cc487182e2f1c5fe86eb876e1baa3ecca9f152e2a7454c8a9b090e1d42329c9dd035a315231cc0850275177e1f984708b43189473a87d888bb088c13042db856e2672095c1c519b5013626f857b03b615bc7d0804d024211f42ef82b1045e18ec0b18ecc809b3e8426f857b03b615bc2b983a900ee10dc1b5801f061e0c6c27e82db025616742ed85a10c5a0814042812f05660ac42ff804c82573ecc26f857b03b615bc2b983a906d60c6c18784fd05b6140c014801f005604ac7d0807706b6160c31c85b10b5a3ed422e81b7010a08141188f71019618b4241865296af2b1c1db8ab6967b0ef473c8ba48e5f0adc5ab46eb864a10f46e746538a760a6c39786531eae04da329c2e90dea1bdc375864f0b963174618865315fd1cbe5fe89d3187a2cf46268c43077606b46c846399f66137c2bd81db0ade15cc1d4836b0636007c21b8fa100ee3d2424184530c7208141118261012a12a40ac4639810a04bc15982b10bfe3b0c217412b89be15ec0ed856f0ae60ea41b5830f063613f416d8f3d02550b76397886885b7007c0ed857b04d23a0c16e8f51055a0b6c7478f650bb60214102412b8af6137c0ed85730ade0ea41b5830f09fa0c6c00f843700ee04ac2ed85a10c5a0814042812f015a0acc158815f0bfe3b0c21c412b8af6137c0ed85730ade0ea41b5830f1f4213f418d801f086e0d6c7ec812b0b5a154a22ec2ad0c72181a174c113054e1174242815a825702141028231012a025c29d858305d212a431682b10906044c0ac843b1fb63d3409585cb1e662e7a7a6c7250e4e1bcc39d8f4d08bd04ae7db812b090e1ce439f86f30c9e3c242e58c1e9fc30afc7264fdb9fb63f7e5c382b715c93f6e7db8e4d0e7e193c2e58b3b057e2e0a7eccfa109be15ec0ed856f0ae60ea403b8fb50c5a3f5415985ff1fb13ed62d880ad05c63ed27ecc62d1faa0ac4117804d9d86013421c4915922a240a7eac119025e02b411182049f4315ec7e581db09be15ec2b9856f07523e8403b836b003e3b1c1588119015a09341028fc9825e18b2763c2cd1d8d3ed608c82b09f6715ec79e4fa1810a094c1024f9f8af63b9a556c8ad0cde0fc41b648f791ee113c5564a35946a110c22388e2946b28d422788e4926f24dc2218447123d24de5db844f126d1c7e15d871e9f1b18742984f89886a3b5c2174e33856e38ca7c2c60b0c1e2d4a3dbc00b0f6d3e0e090847485d3025c04a82e89f030aec4b54f75802a03dc77e4f6d856e2a3a7b5c2df1db134066808ce29e670adc5804f2d8b0e3d847db40418242010218fc01101ee0c7a78cc2d11db139ee24a865a878f39ec1e34f13857625b2787c2e302320aba786c2e10b5618fa748c4811e6618f26a6c17b1a99136e17084db055939de15d88e29cb71874303813189ce04c272bcb7116fa320c4874e4782420aba4b0c2b705762582721c3dd10eb1ce439b86f31bca21d422d474b8c161d2a706c20f0176091a63ece0d14c92b8e63e8ae298bf0b7c30d8c5e9c5b2624715c2bb12e1388652e82bb15b1386e24e836d08e9384e1f684e71ba936ee1ee8dba9c1b0aec5714dff8b463f1c2f48ec50bcd3746252863c83a7082c0e94dc585762b3a6ddc60f1b8934f615d8ad69a773b740564d3583a2158262fc2691cae101a3e8cdbb15b51946748865081431f440508c5e8273044c09c4d2d8576))) (q (q (ReplayFast.packedGroup 6 0x74a017c02f0acd1a2e084868a8dcf15dc373421388fa3e0a059c163042502060598080823f11f408f401f8b02007a336c47f0cd9259679e801c925f094c12680ac914b385c5c248978c2e16d431f48819eda2c3243dcfc70b4638742a88ec50bd120be02483308fb3033473741798b5205e23c1c2231ed11dfe16c82d701591dc643d8bb7089230723a8c8b5059607d417f4729810a1dfa349c045009204da344c097013216f232fc0a7015216f22e0c07300ee11d21a2cd1d068a3502219c103086a0eac21945a584da3fa200cc07300ea026c04e8ecd0031022605e80888a67138419684fc800702cc001419788fa065a164c50509fe138419842bf857e11242268772857f1df4227885284f311f43ec424982f63bf20cbca9d08ea3bec0ae80ac82b3187c29a40938d2620ba045c3b71a09007e27181a109fd005e68980170afa022c65e81a309ba15446fd80931e823cac7c4862d1c1e0a8c70b8331061a11f479e8453003e009465881591b9e025404c84a9020e22020acc25703ea1ca429a85330bfe16947ea82788117022c7494153827e04ec0708f568117005c04581a31c1e024c2408453054630c4683408b8116005c026848108a6024c15181970afa081c10485050a063de412b853b0bca180c03181530cbe056415e82bf055d056673a860b08fa0b242408679112e1e0c3b88e570ea2121c344408b802e013424084530126065c2be808b034613e41988f4104920c3412b824f03ea17040ac408b9c2e2e1424084530546081c10481d704ae018c0a9808b0cbf13c4683415388a62a6c4b2408b9ef2120422982bf026e022c32f815302ae37d4440ce091a0d0afe240845305560aa43998d0719fe0afc3b847d99d52338401645c19f42179c1d785c08fa30adc56b459989c61662164c7dd05911f16016811d1dd51d465ca875116ca0f745b342bf857e1a4a3cfc6210f891e565678e7d15b51e0e15b88968ea31ce437483fb16e22dbc24388748e2732e47ee8c888dcf166c2b746b98c3a1e7a2efc07300ea0aca2ccc57d0d7110c603b87948607058c157428184da05c208fc11f0bbd05c61f58fbe81cb3aac23940b1815605c200bce930906120400b80931861005e05880930902120c23e8017003a1b9c2cc80e5162e0ae414040b18902007405881290902120c23e80930afa3e8c0ef8e31086230d4323820d0b0614ec3738165060634bc7f08e4d057a0abc13486eb856e2292181c6290e821c2418187d90ca229a415d8ca5143d16662cc830284b7025438942499b9e3f642f44229857a37a2058c017090200742be847d086230d410686470bb202c2106c4df0ea102c6240801d08fa3e8c0ef80170862065c05882290dd6011c08c81368163024c23e84830902005c00e86e7086230d46188fa31ef2096c0cb85c308a636046ab8d751b7a364c6dc8da7006202c40e0820d04911d4627f8fe70e87012c27e46eb9f4601d4114800f007a034405646e78afa15447cd46bb938e10fc22186af979615144d446899f3a2dba12dc093054508a673f8fa2802f024c23e8481003a08a47d1821d04b6026400b8e7e8b330ae454043a59cfa2df200bc4df0afa005c025836b09fa176c323422989be15f428184ff0bb6191c2b7830f043a0dac0b8c09904b5024e2be8f3d0afa3b9c04940b5806602d2049c57d012618b2051c6030316283a049c599012638140948177033615f434c8a6502e2013412a8dcf05f614ec2a882bd074a2a6c34a84f11b9624dc6f482290146164408589348b3f248c513892e874b114c6834171812604a42cc8e1502e205dc23e801d034a3e8c008800f074a077c05684318afa167c3c18646874b1a6422982f7055e18142ff8271020e29221c3c09701563a3a163c0270d11024e049828b84aa3fac17f82cb053d08a6305869304ce09d435586af1bca1d0c31a8e750b06337a049c75108a6007426f855508fa166417581970afa170c3a28fa31cfe0624007804b008e00f427e81370a76044c15482ab05fa0bfc114829f04b217942ed83871ece0d6c1d28093051610c41638c108863308c61f8ee90dcd0b1e3148d7916b21ce40a786f3058e306456e8dd28517114c1458a53153234fa145ce3d0e721bcc14587d11cca117a145ce3d0e76220437584310516181c1ed8acd0d7530667848e2095bb2f2460c832517fd294e6108c3d15ba1b9a375ca53146e1bac5224acd85762b345578325157d16662be85990c591e56187802c8b33065c2be8c0108fa16640bb812914ca05c465e801d0d32137c7d1850309fe01d47bc81df1c2e041c3ca84530c8e10dc2b1836b074e10c23cac0630b3e176c3ca80ac970f0dc4270830f0a0516662be81971802166417e830104b211f42be801d09be3e8c28184ff03c20aa42ed8f67026e158c0248cbe8d7300540158cbe8b3311f42be819718020bac2e1801d0aaa137c28184ff064214ec14f86990596044c17f8ef30bca176c323835b0ac6024c1b583870ea2114c35c859908a635e45c3814f058e350a35dce750e721cec36686e911020fec5f48cb317611ae668a8d3f0c62350a2cccc230dce30fa163c21b058e166435d86b89f47137c2be856f0ae6167c61ac56306d5300612a820895bb3084600832517a1065e56e857d0c5a04cc61a8feb0602065c7e44c3595ba15f4316812f14cb) (ReplayFast.packedGroup 6 0x187401d8d570c0d002e31d800b0a760af42c1813080173b34068863b057a1214005805b00ae216442d874b08760d8a098c00b10b237a442d40d18c760ebc75c87cb0f6d00ee0988ef7007617542eb80d09aaf106426a83cd0af2355a0b6c14302d93b3623e848106753b0e31d8163045e0ebc7618f5500e63b3409d8f9308fa39b276dc77f1c1a05e2659c5211965126e30b849b1d9716cc31e4ec985fa0bec3c1863e9d83012c73f4ebf8b3a0f5a75ec6170c810e761ce836a87270e4c7ac4eb5808e010c09e4eab84d21a9a754c59d1de92cf659e8e7917f53a7e1dc83608a0322a42804e958af6076c1034e8f87761722739c59d0c7d39be2cd8adc99a315fc12a85ee89cf139c19e852e9947137480643fd8be60ff2644c2d51db124d666889348217341c651810b191137f67a8856e9b97095417d4d29914634a2348c0590d21339e2c0850299b3063c7c64ccb8af6076c2b94cc98c0617ec1484155845e0552333c0b70ccd331e05c8eda992b00dc2df83a90ae51a460c38918892712b424943638d22325210ec21d06c511762ed845c98e706440dc46678422199a638c4df0a050406186810098df0e9c235836a971f18f42fd856c9267051c4994a0f86823af21c4cdf70c0d0d8e0fa825e860b0e24182836292670e346fe4145828a083c33149198e9a3d4a462c0bb0b8e0f220d7c581035d22fe05681791dc20e842f548a39a3a0d0469b44f189e2223e48c886f9b96113c2248932908b2dec5c7843f1741046e23e811a8f2f0e2c257834707911326264873c825704ac685464b81863e82254c4a901ca02b20e1c64b03861e5c66581c38c96071c0e18cd88f2f0714663474587c63752291c09d012201c403a8261040905fe1dd84b880431d14010817f0a46215c2a787a48a4700842a585490f2d05fe04d80911a4205fc18fcf8700ea177c759801d05a2180c373852283d301c403a8ec8804300840f4888f1f1611f418f41e983d221144518c6f0e8a3e1c45f8eb305ee0b4450788c5117634644374c6f8fae0aec4084a0f80e201d475340e5813e026c03b807301c921167c981e883df17fc301852e83d73b042b841e990220adc42241e783de07a463781e718e507a60f481eb19950ad603a807305be0ad22bac07500e63b2a291c09f013a01dc03a857483df31c466481ef19cd0ace2c38a0e851b137414642718a460812091c4df0052076c13885671d760acc1d4812306d5399603a80771d751d5e2c0832f0ead395e24f8e609c9b048434c4e43888623ca69dc92f1a7538c60bd84ce9c43076c45a4e0f82f21d2260dc4a51dc124d660d844d1269334621f8447128d185630a8cd099ef32cc1df85e882af13642c2853d19ed05460ab81511bb5309e0e8850e927f0214104428d831e14e2083c28d020d24a60ec82b291cf1604724477d8b5a0f5a002c92910a21df443d894b12360ee400284dd11aa15344a685d106c2372c7108932800b21443be887b1296001446a854d12350016002891a844f1604104400589ba21443be887b1296001449483b9079e235411e88e70b02089c27e44638b0213fa002c8510efa21ec4a584dd0c2e14ec48d88d5129a383c71886290e721cfc379864f000a0f6c494862d077217242c1863d090a118c49f845906b60d7c781894886670ee42e840059252137430b894d11aa21443be887b129614ec71886290e7e193c364891b077225642e4890f0b060f5c31f82d7000a309c19983569c63246c6e5893312520ee471085c90ba2160c121890f05a23bd2710c7270e76373c80689069c1f246c29d862b0b0213d44738929047a0ee41b0843b1b96383c20789328b4b1694016487b8b4615442be887b0bcd1e0e1d787829c1f110c1f189329c1b186425386409c130ebc1d38f02860705741814cd58c2e16b4298464b8c963352434c4ad02dd02262438868807300e40444df59f2e11fc2288049081d374e2c3855c88db11b41594dcf8c1e3e526abc3af1aad1b9e27286e69af300dc2dd83af0c81347e2438de50de2347c3194d758efe1902532ca650ba1355e11785bc9a930e9c08a4d43812a02a41e94d3f9d2a22d414f4d1580da01ac6a44cff8b0213f2112c0b91d69063e0c78225036d337e01d80f6997f0d1c75f4b4b87360e3c25842838af22d2a028c04f00a20a0a65ec57f040516362c684890c6532ce11681bc88e311c423a83a7061e3b1c7754cad8462174261ac4e7067a14d218ec60108e211d418e878c9833186431e849f18230e9c1b548e59822239c21f88e4982311342238a548a2f37a428b8eb0976f1ffc28bc2bd0a2d2e560a7838d1e012e161c6814f1c1908ee11d86228a2b0da423741858b0e182c26c8e751bd20b7450787390e7e053c38a87110c9e14540298184909702ec1c682468453161c11482ff04623ac22adc84b0ab510c6025843096fb127c3374b6783be075c00e43c581760f12346c38b0d192d66064805502c63a7a19cc391060e0ce25a5c4df0add2c5e2ce85e8961b16742b741d588f6075256ec4e50acd2b360908cac953b0d6c2b640dd81ba03541fe4a99887e39ca534c4871c8529967af862494a709a47924a498b3a191a50fc57f04aa17a228bc23105f5074e2b381db1c4506162c5860d1f5e13642ae8e6b1d620e4c28b818503a5283e2a58b4a8acf15ec79141d38176)) (q (ReplayFast.packedGroup 6 0x1042136c00f04d934560078df69a13003c7b2475b801e1d6a670c00f1e0d33560078f04997b003c7624cb9801e3a8a656c00f1c5102b600780ac805b003c01643e7801e0f9a07bc59d03b603dc31e4aad892e2ab25cdc1211d112e3e15b8ab096c33a644d64b1796c20ae451f42e7801e186c32082e71d21225600780a91a8605ca37ac8950de903de76980f710012b362bb84e51f12382421b836b00562e6a50ac00f0aee16742f380cb1da22e3c2b68ec50bf639ca457c655176521561dd8db690a3003c30b8fc5093619042c1822f18ea05ca206c61708191c7e0ed8e2319951bfe56682128a2b003c1f98515005913ae3038409801e3ab20f8c5ad15b9042e24b863c81ef13ac60840cb8aee2c5a052c61910aa039c7dc4059801e178445681d907e5015e2d68fc480ab032c37f401b915e1524204400f80aa214438f8059014a006c007829f01ee05ec50a405583e21c7c02c805700aa006c00784ab08a60a7c07b810a8e3f18dc38f40598c42016264bc48519a51b5e2ac8e8f090a1b5a02cc0a500b2015c13482cb052d31b665c8d09095a34123e5c7cb003930d616a829697b714f45ed4c1b88aa0daa5edc60d0b0a0f3250ac05700aa1c4c0f846398b0a172229ac5ad17b505de0bb863886bb01241ae436385a23acc1b141ef8c0617fc3028535142a07ba600cf79080d2df6271818709fd2c361738e0c95fb18647868ef50bce17a431e82e31d411dfe76d877f1de92bee16f8e7295f32d7c233c2b7156d0c6e23383a706352bc653f8239173d16963cf85a495d3181c1f9c3f307e200b2267c43f1395133632084cf02aa13321fec6e907f9055e306815695bf332c1d4856695a7076c75345d380ea174a458c09511612b1616882ac8f070fa46f38c788d7f1d7c78a841e881f18fc3c18640872310d4207433987221afc19c4ab583b60a0a559c61b092e1902551c553072d216630c830d10b20cfa547c3bb0ba1283e2d68f0291bf237c559854f1301280e30685450c49260e26e8ce691fb0ea41b548df8a8a325a455c3e310c9228e1308200842f2dcc2c88b74842b085c10a8d8485270a8c14948878b3a395a42cc4a51eb520f615b807c8477152411d4155819a05523cbc0b90f2d0f161c783c48027009c009401980323872001c14900050e461c88ffe860b0dd4182464b8716283a0fbc1f71eb9139e30e84e6897b12f4325431f9f260c7a403c4e519a9201612a8cbc9007187461a48018aee2c32008c02500211ff62bf8c0088f711ec41e477b8af23b5239ec61918351c1e0348d148a5f0f8c6fa419787d6065a009c01319c100667e88dfe8023004400c448984d639621aac0471c750d0e2fe835485e30bc445183470686346a178cd291a2e0d34693422b845606f203ec07d09122be20cac2f10ef501f657d8f2f11fa2bec0ca8ae900fa2a8c0b4844d0c521d04384852e89132ad403e8aa3032a00746368ae90afe3f2c5628ee715be2b4c1928e7d0dd21c142448ca48c6f1604773448982d223f21bec57f1dcd0c9e30285fd06e611a4708407d98da2b1457d819515d20df457c83bb1002201431b87390e7e1d04366864f0e1212c425c8485028e1c1c57e801d090e12240f28f3115be3a3c2e8866f0b1e02dc1ad8ab50cca1c3c7888659064e01f2383c37d15f2065457486190c7a160c7988e8e8c6f0df479886288a5f1ff425c44cb8b460f5a1becab5032a2ba41be8ad3158a0edc00e8cc515be237c2658f270a5e287c66883a30e7914be55a88df032a2ba41be8ad3158a00746628adf076e132c7938165194a1c1c39d853b0c522bea265c19515d20af416582d1151e2bf430984870c6d0df657d88df1006201c1be87391c822bc443d8afd1306153c7db437d91be2b1437486cd032a2ba41db832506fa39f41ad8adf16fa005a116c4dd0e3214bc11684ca833306cc0cc441780c21a0c20b4195832a2bea34bc481110e1c320cac697032a21621e6cf610c4906561e68af91e5e06522dec4811c5d132e1d785bc832b1a5c2428679057a39d431784cb154622ac1348697090a200c4038481055e0ab4090811d15be21d41ee819489970f3457c8697090a39d439f864f0cf20af4240817b099617441d88a0288b70f7471a845b027303b409c4a0389aa2b1421d8af9156a3cc474f469798e20f3457c8afb0d2e32b421d8a030f86260a6abc6351c3e1732656ccad1546334e2408e30995b0bac5448c718b023cf242dccad06011cd622187348d2f0f3457c8ab507722b120aac3a302a914de34b8864879b0f3442d8f3c879b2bec1e68c7315f90f361e68c71158a2ad47e38af10a86183423f847915a62b7c22183250a6e39f21e6c8071006334c6388803100e13441e583cd0efe3b62669c17d02ea383a639c62f002d31c624c801698db2ad446fcafb089e23f20cac19515a5216e2bf8a8890b3126457e4435886a31942c88c68886b161c2c58c62881f319c636858518d50c4e30e84348237128408d41958c420f8c228900d1bea103c0ca83128d2f133434b84ce8f6f13746ea46d58a82334a31dc1e103310a562bc801c85270a4c14a822b18e5175e2be84fe832306447a845d5856e237a1b1c2d11d920dca098c57918e1034624f837280b71c9c36a861480770eec519400b80163b0c31d8ecd027604fc070807302420a9c19d80d10c5a) (ReplayFast.packedGroup 6 0x183c1318920882b153c2a489cb0a76118c0cd8049131e183c13188d888032ee42a589a486870b4c1a1840105763d12200ce1914790d0e169854f0a923c4c7a243139cfa2b82169c021052721ec00b418d82f60072082c19f12ed040e279840080f7010c023813e8093041430d82930626012416981050c360a4c1f180210a7615f4299807b031a040c19784f31bcd040e082829300f6186c189866d123a1abc16f834280f714ec2be861b06260f8c2eb85050c06138c081807a86270f8c01084dd091232841894355805a22a43cf42d39e6e133a149c10505be0414149861b1db2190435d82d3068613cc650841504d6061c0c68427052d0d0e082827d0c36190439e857d009214ec27e84e113ae0cfc7348421068a1f244bb42d3820a0a4c13e82e50e7a2c3429d85d70a620a8c082827d05ca00840568cad1db90a4e0248105004221ec7a2407b8c360a4c1a18f5107ad01261698105004214ec13e857d00920f8c299807b065e09b47e084e31152087c081834280f70b4c13e857d0a76012429983e3020a186c010807b1fda0634301821f0686040c1aa814a8687186c61a8292809304147b582d304fa0d0c4e3857d0a761aec7d48e17082a0b24024803f08a63f8c48e4415820a186c010870a868704147b582d304fa15f4082853b00f63fb42708601138e186c01086bb197a114c48e843301de0d5464942e585ca16ac004431386860cb4189434389ba14ec25d84fd11ce1052169c10509ba328430d80210a760b4c1a185490a960aec4b1801f08c61c2e134891886870084082887b056e0d0c1d782d51dea383444b85ad191234a400e43439bfa153c4ce42d389ba14ec27e858105a615242a5819e85a70084082887b0a76137427e877b0b020aec15b801d1e3228b213cc17109c609e2131c0ef088e08b2124c2691df105663858c1f089a24e20a9cac700fa0d7c5704105802e04140ac8152833f0aec4b1415980420f8c228852f04fa219426e832d0cfd054e00b827d02a6153c2a5801702b2160455b854f0a96005c5dc892117ca28f422380ef0c16067c1164159802e054c2a7854b156e14ec26e801702a6153c2a58bb912422f9422380ef0c1605620a9c01702a609f2116c6270e721ba4356889f04e9056631387390dd213f419083fe82a708b4082815905460924315817b02a63a0445a4249845a137429d84fd00963d04658833082b3005c7a2822d09ba041429d815909fa160415b82c713023d5c386817b05a609220acc22d09ba05640d9c31119610566010804b04da14ec33f8159036616920acc159068508b613182a30a7612ec30f8105002e229426e8463097609240bd8e0b0459098e29d84bb04c61a82116c6a10c560e5c26a822d09a1098e08280171e8a229415b89810492098c73149af85b626124c0cdfd0a922672267c9810a7a2612082c017020a09f2217c4cf13b50b4e1698f47060109f6217827d135e15145eb442f8a9e15242a189e2820b383c29d84dd08c6068c2c08021085e383c29d84dd08c6068c2c0810509f908b620e822c9c1f137430f80211c1e0b1c7248e1d07c61054025867e882b008429d84fd0c56105270ec4dd0a7600742bc8f2b0419383e29d8397003937f64c9854b16bd0c4e26e832f06251cce15187329993137c6504a759ef237f24cdc99b056e25fa2d3ca7505762bda10fc1b91ea2087a298c4e3037233220dac61f0b4e06d429844338c4210ca200c4010c0d1abe226844f0d5d1e363c68e069c130cbc6ffc26d1f81275e2be860313ad1416010853b0a0a13fc19788a89007180c4014cbd9cd21a0c282491d997a15142a7891c997b23342a188d693af138c14b8f511eee17a2401c0a309fd055650f8cd102aa372a273c54f0a86275a217c53307c619fa082c61f06623d04229880309ce0cf4082842e8a5b0adc50045298742179a08dc3eb02350c4e1f3867e851f32f42f341058a5a14a41898105051e05c47364df7888e390a6fac60b090e06020acc6010852056220ac35508290ebe7dd83af07ad133624c84cc8b6b0ebc69445b38b6a16cc0564de784da1692582cb05056e2a126eac3ed1a7d22be4578ba29b5f08c42db4b958b92083c05d8b949b5b0aec542453787c611fc29b4d7988a222aa29bcf9708a214da34bc17b1f261a5c6694c97992e19e23e5c37d09061f2a6bac619093e19026aac2bb1571354e6bc863e9aa3121475e44cd899a18f2131c04504c5003e007863e9a870464497440f894a02b217bc2f7081d1dfe3bf8895912a0ddc1ba8d50912b36b41bd8d528eff35546db83791b5d1a9630c84a51d9506560ca85d0814f24842268bce8137026c05388948ba70aec51e446f85a23acc76e873d0efd0c9e19386a508dd003e00785d295d3003c57443f3801e0fca57ec00f15f90d8e0078362899b003c26645a5801e16921c4c00f07110d560078354881f003c2074155801e055234bc00f0d2d1406007850082e7003c0b94d3f801e396a3bfc00f0efd34ee0078e5c9233003c48c4431801e10c245fc00f117d34a60078d3a8cff003c33f48a9801e22a2254c00f09511e8600787a09a4f003c69f4d1b801e35d243dc00f10f5043e007810e925f003c49747d9801e1f62238c00f08e105e6007817884f3003c13c47c5801e1f120cbc00f032d0a0600782809a2f003c7634411801e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8202dc05b1d1d0b9e24c82e68fc722a46ff47b585be2aca0e6c3e5039a0c3c23a43d9889232941ec8de28ccf125477783eb0ccd1e4e23e812106391db61dd8e8f02fe15642e88b4b0422051c729475f89b2164430a46a196ee2d7c5b487351705199e6578c5283d307a43ad893f0159166602f8ef304110ff62c38fa6846b003433341cd87ca386c0ea4005839a1664002844f039a01f415b875e839b08d40e683fc846b00140e6844f1609073635081cd000a08d415c8a34846b1db40e682348edb001422386a1039a1f3a350c6a1039a065411a46a1839a183c0028263089e11343b686250e6e37943c982b70cda005c3f48abb07121a823c9c2b914711db6002844f0ebf073463f45d5923a24820e6c005039a175463882b70e17321447c46eb856e2b3a2eac005039a160479e85d48d431ecc63c45d5889a113c5c741cd800a18dc4864005800a220400281cd0b3320f448841cd800a01f415b8005039a2a9a2c4c2bb00f90736002807d0b02183c31b8b7519063f2c5c04005800a07341fec905056e23ba0e6c1cd000a0a863758961150507361508581039a001479e82b712e62a345488959077a2a12150c005039a0a8415b8a868543098c0e68d210c521d043848005056e2a347998a84839b00145418263039a160431487390dd218dc58380ef07fa08b41ff819b06421d7c0d7c1af0d41073600282631a262a0c583862901de1ce41fe8e451a1e2c220e0c3bd0f8505a626e8744800b098c0b481c1039a00140cac2b90ba90016385860f0c461cfc3888581032a1b544ac8f3d05421624002894e8b130ef47f842a1928e0eec49541958b02183c311873f0c9e3cf446a8195077a23320e6c169039a08d647082bb11e107362c08f3d02d21dbc3b688cb0382098c30786230e821c2439f864f121e07342e885c9046a09142c484b90302051c72741cd877a242a0e0c1690b321f620b4c2630c1e188c39f864f02d2073415081c10f26090c2e58583056e1c2c3a48e508f27070445242a18b32070468041cd82d21ed42cc82630c1e188c39f864f0e22070467181cd05421b543f189f515420acc554849910a10a863da8169038225d40e6c60f0576288c6418e7b144907062c08f3d02d31ed43c9882f04c61664489860f0c461d04384873f0d360a840b4824308a607340e081ce82d305a44bf49138c1e188c3a0870915d62b1c7998ab6905f1e4c3da8599154a0a8454f8a9708a60ef46de8e671a0d1e4e15b89130f6a1664131801d0c1e188c39b86b104ce014439f87110e721ba40f287930daa1604150899509ba187422983cf1b7a20bc6b080ef16e219545b2482f98ee038c4178f5719cd26567e58b73171217dc5bf47938c461cdc6f2873f0c9e1e4c4cb8995133237e44d049138b321ed415b860f16ee007448989818b023f2a3dac59905421ed420089811376090c31b825d08a2369a4ddc5990c6e34024c0c401113f31c445247b58b320a8420082630f6a1f8c44f47b584c60a842008599057618dc3da889f88a20e242a98dc28083004c020416982d205fc4bc45999a42007415086371376260413182a10c6e183c31187410e1205ac2cc81bb08a636046c9889f038307046838e9b1b4d227e15b889f13362324799897693030a8431b89811377114c7348d06930305ac13182a10c6e183c31187390dd215f42cc81bb13763a4c23e8b87130226642298d811ac2364c13981ad154126664658975190626624c0c99716e626040d68d8e937718dc0768c770f1a3a4c229882f08fa36e46d889811c6a3e723afcb0b161e1d7c2c286bf0e7e07443278fad040526562c38f2d0eea12345c285c893032d941af8b6e8c730ef431c49139226320c5c144a79df22e42207c4a7081d133630c84cc80b33e9402c4493871a124a434c0b91301170605c886888e311f47a140138052004a174c5c108e10aae15582e8835f37ec0d74145816e05124c5c147198d124e0a3849293030e2c65f4869828e21a20c2c545030908362bc820c821f3acc08749618576282a4aeca350572243648684470886242a486c90d089e2d5249ec58300351016303874d080a20ba49cc443089e24f248ec443089e24e2473c449089e001246fc2e305c23422455c2e306063af2452c96112b9227e4bc82b7132921961688d528a5b14b47138a008fb3244c15b88fe8f93187416886a509b634a23c1ce3509663abc7b1470b8b0e1e0a35dc2d11d791abe1ad855e8a6f335417f415f95d610fc56a40eb8c02180c2fd80eb02c2057c3204533894e3982298c2e31c19139e1ee8f8e89132d1c21f8b3684fb096c3ec426384c6122413e44cf892a14da244cd1304c6122413e42c98b020b22244c4e7099e098c69088df138e098c00b8e9308fa14c435d854504c612244d689a709b236ea298c2b716b6141612a846e89cf098c13e8d2104c6139c4e342c98412021c16444e784c63a4c23e85430a9e139c4f089bb144e273a267c26304fa12ee690801c891301244c58545163910ce30b8415853e0d8a131c41504c600841c4c4dd0c3a0f8c228852f11560cb41c44421853e1c3220ac263080318dc00e4349889e11244a5434386923412169c29f08a21a5a131c4dd05a60d0c7a284150802137416983430a763d1420a846303360124210854b1316183c13188cc88431374231819b1642) (q (ReplayFast.packedGroup 6 0x23a430786230e721ba473e812501e212fc22d85811e7a1d04384873f0c9e1b341fa84e70c2e282c36b8bbe89cf010419088e9097e16e4002845b0b022e1c79e80f105d60fd42a9801f0376139a092c0f1097e16e422d85810c1e3cf41fa812489cf183c311873f0e221ce43748fe507fe39f42738bf70daa2fe2273c60f04ce188c39b86b100a21d04384873f0c9e09cc6c18d7d00de06b43b68c36824b23a431187390d9a1604092818f17462fcc5f583bd121d063e0c78a0b115d049619088e90c461ce438a86e90b020fec73e85f5024a2fe45ff8f2d184e374a092c32111d2188c39c86e91cfa1b342c0818f141639e45df40f18b72001422d8581008212fc79e83f511d2183c311873904ce03c41908ce709ae180c2fd84dd0e623c5c474860f0c461cfc388812507ba30cc32a8bf0824b313c623875f188103c6474860f0c461ce438a86f30dd20bac0f284e701e20b443d38c2b182a0d7c09247a79fca39f44a044e792262fea078c8e90c1e188c39c86e909ce1d0438486cd0caa3f941ff8e7d01e230ec5e28b3d1c960f6456883848cab307c60a86551be916e6026845a89cf313c73e8c32897f260422dc041057612fc00e800508b610ec2de83b101f6334c3ee848507ea35347c980410c1e23a431287390e6e1bcc35884e70f4e29941188e71057a0b344068c9716b216e4528835f14f5139e53b8a4d14b2139c531445b87ea12fc002801d1a9a03ec0bd84810082183c474862305761ce439f86e90de6193c48887a70fa600140bd848111d2116c2428fbd0762216a488ca77149a296409c8a628fa7297428b8a568f4f298428b8a66897f0fd425d8131064215e402088e90f4e3f2c25f47a78576239225fc60f0c460aec39c86e9097e1e9c4dc891114851e9e52c8e7d14c512fe7ed8a54897715e479e43f587ea0134002846f84aa11bc00b43f5897606be2be839702620d9c00b8fcb1375010602084831e9e0fd4500801d000a01f4474817b053e1c347318697057a220421d84bf090a19e46a68a8314122a5c3d38b0080830fd403e8a010c1e23a40208c7113021a5431187390dd21f4c2c08ac7157a2afc3808e7d15860c840d747d391d2188c39c86e90d9a160464f89d706421f4c189c31315a901061fa801d14020fd400288e91a9a00140bd807d154a01042218a968083001403e860f150605ec55286250e721bcc3748481027201045504aa595aa08a456c41399fae04e471a4aa195c208a4572404182f612040204a97956e2a1e1148aba950727e456382b3159528062be83f5000a28043fe895b802e256c5414a0187ea12ea4ebcacf15822ac4192879487eb275c1fa804d072e22a4098825d1401275e26f80170b3a04c42bc856d061e30621fac131064215e430788e91e7a0fd41b38ee715aa2af456789b91f290fd62bc8f3d07ea1a541fa83670af23cf409883210c1e23a431187390dd239f47e58ae1145a2b6c4dcc73f0c9e1ce436689d686cf137c09883970af2005c7e5859d137215b466e856306cd2a167af8fd295070b44793436785a20d9a28bc587053e145a085c49b0b5a185c507810b022928b655e8e7d157d282e1dc818e94030a7c3418ccc8fa70eec0c7ca6504620824101807900be063c1c287d3038527ae2ce828293c70b4475449e1877227cc558485b853e216a3d3c3b90f4d0d2655d83b91595029e1a480a681a3186406849dd89be399468a826f15d118ee30e87a084df09bc31d49bb8b3a26ea4dbc9b51cfa26da4ebc70f1d1e24761ad891c938f147c21b8646923b160c32346158ef215745988c250c2a27222eac5d5123a111c5dc463b872e22a431d427982e2138413c493992722ef422389249377191c2bc89b90bd602c408a49b98bb237cc32342f389460bcc15648e98a760e5c13143459d060b7c30d8949051223a214bc3450bb20bc2144c61b166a0a2414b48a380ea01c4048809d114526662d68282929739942d84949826e0aa431f43a187460e8432141f983f239c2483c949128e252c3808906884f08f40f940f783b6109c07b45b18b6216bc0564995881e346a0f4c57f03d1258660e83bb17dd25661ee8730912f15dc7bd42d785ae225a4a7c58506be0eec2ad47019b9e1c0436a48018af206ec4548b7c832706ec0c78193100124fe11e83cc925714ec3bd82628ddb0ef42e7c4b10dda173a490c3eb1951109e2fd880085130fbc21382890c81244e73e8bf086cf0dac6a48366922339f4522490f97d637d45f447eb97be2eb41af8bc68f77370c6bb810d1acd11d6090847d07e20da423a47798ef21eec3f545bf812e02642df43439cd20d0a3bccc330ef230ba050c0a118b521466f0890e86cf16bc32141978c3216bc6e8411b82360d9c0cb467b8afa140a0f7c33d03dd0f4e1d083d2869721444f54345868a0d2c33d46b98d723754016444b88960edc1de89be8897276c1dc89b882c7113c22589dc8137058c04d490f97c62eb41dd8bd0920b166c66c86e6919b15f427185029197161c4e1415582aa3faa454c18f19660a0a1b3c36701590be6110825e85eb0be417a46cb8d96341a3f2cdc11b660dec6ac4595992a15ba2b8c56f0ae201dc20441559f0e05520fac1f50b290be617c87e49103033c77643438686342a428c9c106be274a3f2c7e517c920be1db8c0c8fd3088c2dd42f585ea) (ReplayFast.packedGroup 6 0x3e42c0820919ce021c31b81b285a711fc164c45109a906ce0d9833084d7134420c84d4833309ac0cc426f8d7200b4302833d087107360e682358c6e03e20e6c0f90b020b24104858112b6154a07cc0f9035f024c00e4015802a009c7d4850082b3127c7dd40f981f2000a092c26902e1024e0018e650262137c049832d1c11029e7498552812712ec278804d0af218b40018093072e154409884bb064215e4474847d05961a6409482ff0462327408a8647141e160c314873f024a193c2e580a681270e5c0d78552801f36841b181291975000e0078637012600740498005001e344c00188e91a9a00140bd81588127003c03cc5791dcd003e007826f046a024c00285810c5a1ca416880791d6609340e6840f06e507362fd8617033b154c23140938006067404981cc84e707440ab41cd8006003c0ce826f000a08d40e682730b020bac47486290e721cfc39b87410dd21c543278de50e120b4c16b879b091a1dd42c38231041e053c6a785c904060b1405d838d03a21ad42af808f102e0d7c40c42d7968e2cdc54a8b2d105a20ac59f85f70ed90b4e03e88211662208c5938b4f16722d04641876c84e72ccc5a68b2916862d4c7bf8b3a84df003c002846f046b003c00e819d89023d3c00780051a9a003c690800502f6000c4748159833a03c415d807d04522a52078ca1704522872007c04d01e2003c0d783971152154c05fc4df138e14d2007c00302620c8425d81af033a23a400788e9000604c419084bb01e206bc1cb88a9033a182c73a80930aa602fc4e382bb02b10676548804185762862007c489168e2cb44dc8628800701042c08ee70082067400285810c1e23a413980030c5a0b4403c8231001d01e61378208801f0f342c18ef4800709cc001800f0082067411a85c30c1e160464f85c311d2189439f864f0e721b3419082d700f20b4c2e48385119626f216bc5c311d2189439f864f0b02082411885d105a7112c4d289b313523d344d3427391d2183c0018041033a001411a86250e721bcc1398505139627a44df89d107ba1c0a139c003001e067411a8017139627a44f889bf13a23dfc4ed426f82663f3211ac981008107362c0847d0e52048418e8ce706ba0734198831105d106760268041801e010400e40bf8d2a0492020c0bf0081029e15d80a6824b1ce43748795145a26e418940bf81e223a43078367001e1894098832109be3994001826f017e049447282bb130a25e44dc897e817f120c197832d082200b4205811d017d049639c86e9136e049478982bb137225a2092c7390dd21e544dc898481e315e47e5400f9a42003c21d80f10b0206740028729024906767d980f1897600146a684bb1a42000c474800501e23c4c7c085171c5503c603e89890a2e2612020c0031149003e2408f4f097600146a684bb000a05ec001800f008238ac00184bb000a05ec007804111d208a47c0400f81e2003c25d80051f2623a430786230e721c54690819d1a5a3484474860f0c461ce438a84bb000a3e4c00780f1033a0aec5268a6314ee0d7c304838914e106760a98b0100fa03ee304838915e503c6267800e808323a403e82291311003e25d800502f63484474860f0c461ce437986e90902000c007804101e20aec0bd848112d608a45338a5102722972078c07d154a2a8411481391595010648882bb15c22b1c56a813900f9003e25d80fb0009000e001800f0802003c00282d30005003e00183f50082183c47483971cca04c445484df06420cb419785530976003c7ca82bb01e2271c7cf8159087609bc208415989be14d40ac89b9148a2944519818f877a37d20acc61d1472291c49e853881e3000c1fa83970aa604c4197832d0c3a2772053ca6b149a298c3aa8df514fd003e1fa84bb014e0fd400184bb02620c84020860f11d2188c15d873f0d9218dc51e8a6b1a562932001c04104ce183c22d8581097e16e4002872901e205647ca87391e7a000c67384d70c0617ec26e818f033a2b141688f0f001e0dca0c7c60f087e25641ff400388b6160430781591f2a3cf439c86cd01e20fd44748003031e2fac2248ba2833b0fd42dc84bf08b6160430781591f2a3cf439c86cd01e223a43b88a9b031e161c16e8beb090e2fa2001c5b9000a116c2c087291e7a03c41fa8443087e111c001890705ae185c4298654800703c421f8443064212fc2dc845b0b02183c0ac8f951e7a1ce438a86f30d9a23a43b88a9b177e2e9c1af85871bd23ac41c18fd70006157a0acc5b907ea03c421d845b0b0200143948159024b334c1e985bc81e3116c2dc800507ea049467386030bf6137478b845b024a339c26e84d701e223a430786230e7e1c4439c87150b7216041fa819d0c2a1de40e8850f07990676474860f0c461ce4020826708b6049467384d70e6213742c084bf0b7203c479e83dd07fe06745fc870117ed06761f083df0c1e099c47486230e6e1ac402887410e121cfc32787390dd21b34356827306560fdc13a819d02fe2a3c74785591e3a051c5a5823487ff30e43808c3684e70ffc139829f1afd049607885b9000a116c2c088e90c1e188c79e87390d9a0fd409284e7031e2fbc5f58ba30e020b443598d5117d9139e2dc8005024a0c8407884bf08b6160439488e90c1e188c39c86e91cfa139c5fc88610c321c045fb82d70cab1a944ca44e78642))) (q (q (ReplayFast.packedGroup 6 0x3c9c09d436b98ca1a640948e9283ff04ec57a40b395ea02cc09dc2bb14e502ce738817b090204ec0ff862c801702cc0054345803a097e0ef8ebf002d077e79a8e4d05961a64710862b116a077c0f0812f1e7a3b9c096812905fe08c412f8c9d1ee2031c2748003009239240d2836b009608343238583068a16fc4e384f108a60bc43148f6102790d1645a81e11c4209a42d68445068913a61f282ab89e2114c69b41ef84c637a2012c02503de1ae209ec13d17c6098c2818ab6827b2be409e8be5156e2f8c5d5801509d22c8430782d10c4a1ce415d86f3147a01344c0804517ba07d45e28ac505620d7c15544e9827a2f945f1801510ae119e30d8e891d0609a426d811d031224641d08f1b0ef61df42a9413d956e04f42748f3c827b2adc2818bcf1756119c5af8be31cea1ce4356850117ba00740d081a30a1e2f1423e813c8a1f39d439c87150de6121c1af86791f623ca415e85f5022634d4158413d956e066c42b812107e63934456821302ee2c841d38c8d1a2e03b41588e810279140e02685d28a03000c5f144e98b02174a273c04d1aa5138e0cd800289af0014742815689a307442c9441584c61e6a11cca63047227421cec1a3034200b209fc8ab0cbd038609f813b01c2337a058c4d11a4200742bb8415002e13bc749859d05a215b423e8e49073a0dac0588896882b348400e84150b3a005a20acd0f1a42007400b8647082a190a26ac4250a35134669084d0873f0eb41cf85e689a3062400e87cb0ef6385c2188a15002d09ae168826a8667153419944bf897e113422389c4897f234421f88d4857f1ce439b86f31bca0afa253c0ab1d1912262bf805f00c6095c1044473812e3b3a22dc0491bd10c2e18588ba833307640cc44459ef23fbc15644438b02138c0d0850287cf18043ab83e68833121c71b8e34882b158c60842078a7e081a208c19b0261103626f8594830f061c53a440989fa13fc02585a4880f121c59e4405848608e450243718b2e0dc2200c4451fc90ffe6918aec87f72e4c15b8af487ef1f445bc43f5973a0adc57f43d38c360f4a1f2c85118ba20bc5f143e184d20b7c79243178e16113418b43cb819e02b41e5825e87bf1ecc03e407180ea01c410243d385be101a1d2c4e51209047e11680ef11c1002623e811f00110e861688f0f09b60dcc2da863e84d709ac56943858b62074a1c1c7410e121cfc32787390d9a3c743b643678f8a078408743618b062b72196c29f1b950afe04482bf1f610cae2ce8748863b0af40e943119bee23da17dc2d10819046e012811a833313a40cc42d98b362b3212cc0b912650026004851484a32854065859d0aee094412c85e71a760b6431f8ea50bfe32e470842898932015a0a8c8050ffa0b440eb8f2702a233842d483a119b909b630c8414806b15ec01a8e950e5201c4043826b1a2e2b7c3018409023a3ce20fccee7059607e445a426b83b61c7c15881d30752350a11ac57b10f9081e2c58fa680ab11247254045853e0bea004c07300ee11ca001c003002a002408584dd19ce05ac45180450eae0cb413684dd1f81011600484dd0216339c2c084630006187c0b5801511d209a43538ee5080a011474a8207041208c402a823505be09a4353861f12921484144423587b6187c1348ee5046a011419084710d263bf4089826a821700240018ca302150b5e7c583e50cfd042e00482d7002a0a8c0858c5f0005042e2bc81310216114c27882a30d06341a16bc015001205ac4748311063a0b5c0014311802a257418842d785ae2a243e78d01155634bc4528f2d0eea0c9415982ed14410c460018009002a04c4474832105af18a439c86e906220f6c75541af972e129c5cf40098006002400a819d854606ba049c61b15f5002616b8009080200540048c310012005c16b801d0b02327c004801705ae007404985fb0339024e004801511d218a439f864f0e721ba40018269002e00744c0858106423b94043820904620cac04985cb06c20adc3bc82f5077a0e92195c313056e1a82004c32b000612ec69080088657000c19580151af23e5c297832d01e600443f1432b98e2005400182691a4212ec474831d1a5e18a439b8de50e721c545448ef90a590c7649b890d0baa24e43778a3486230fec3e742d7802e2a8a15fc5831539002630d826905be00246728d52839b39940988cc9036506be30d82df18023a0a07cc56d06361912049c07d17b61e6c57b40158006005421d809305aa06bc27882bf090603e20d7ce711a420732049c0150876024c00b81cd035e0b2631b84f0835f005421d8093002e06bc0e6c5bd039a334a11ac5d5126e1e6c49c41b3865e0cb43f14093846a024a07cce251e7e0cbc19680f30fc5024e00a88e909e210ec7388cd3057a121433c8938802b000c07c80150126094c1d7861b0d32046469383628127000c0498fc3002b005431b81af002a120c7a780f9002e220400a848302f60b2200ac0170006024c07c80150b02327c6388321046223a413486991c9a044c0d986a707b609ae31487390dd21bcc1fd826b06c2258445783b91e5a2fca135cc2b17e237b460a41b38b02327c12980650aa606ca00ac093003a03e400b88810006005430f84dd02f61204134826b0c0d005600b809301f2000c7be8553002a128c45a41cd819e0f4a0d9c4531a8103e600181cd09ba) (ReplayFast.packedGroup 6 0x36541c68007012a12b40a3803f1b1200cc6b1848f0dfa19c43458d5d00c2336a01fc00b1b2a09346c881431a9600fc2e082ef020100fe0058d95028e09346c884ad00d20e3401780af0d0e1a3c37d86e5092219d41e1862f0c62170c1bb8d990d12363c2b58215009e198c0298d8c806703a4083400b99b600cc07f8d8b049a364405780bd018a002c6a58d6f1b1a10742158d931ac612bc01f865d0c9205b201fc24d016a3642019ccdb018a35bc0058d8d083a10ac6c9810d1ac5002e07f8d8b017a002c6a5400799b602f46a5824d1b2200fc6c5837b000e36340198d93018a35bc2578081005e02bc05a865d0cc2192437283c3011a0894086842b1ac500fe0038d8d018e361c040802f049a364404c830d075613542128d970a56171c2f6813c800f02f46a58069018a35bc0638d870066364c040824d1b2202bc04880c11b1600fc00383771b1e0c3c18d83371a9231bc22a8d6b0282038c08b80d301b213ac2168d6281c70e2c02984af0d0a1a0433e86e5011e1a1c3cb823702dd001e1268d91071603146b780331b2600bc43486e10dbe1b0432c8007017a352c057807e818303146b780bd1a9609346c8837b10d21b84360868c806702040608d8d0286352c66d80ff1b16002e1268d9106f6031c6c3802f001636641e286df0cb209ea005c053049a36441c5837b0066362401780af00160cec25580e3078500ce0628d6f018e361c03481450cae09ea005c24d1b220dec1c58053005e11540058d6b08d60ce46c7400b806609346c8837b018a35bc0638d870e56083c0058d8881ff1a0c66d40e38dc21b0432540c1883a02061268d911b2a02042568308810336540608d8d0286352c184811100d2014c1268d91071a00bc0578099028e020412c898b0cca1b7434e83c319b60ddc1bd80c71b1e362c6c385c70306365a040c111049a36441c68cdb018e361c107820b1b12361407186df0d9e19640408d8f060e0ddc1c98200810309346c880af012e15ac07f80811af63c6c0f2808281ff0dec07f830f1b15038e017824d1b2202bc1e183c9118a0ddc2e18d9701c6363a088cd99020201a4029824d1b2200bc10885c504b20c22071c0ff06a214742cb40c19b2a0abc0608d8f062a336c0638d870422082c6cc80ff1b0903061268d91071a030436f86cf0cb2038c080cd87018e336a071c24d1b22083c108820b1b1236646c281431a960ddc0408d7b031204046c5804b19b6031407181611add040608884570401038e04c8091061a00b419f86730a4e038a060c02f049a364405783c306ee0dd46a58d8b0182361c1088100855f013c0a6cd4b028702f466d404f849a36446ca838d005e02bc03481431ac6013c0a682ae8287050c184cd6f060b031466d4101918a36640808d96828736540a38069049a36441c6802f015e050c157c6630eb21b7422a83c306ee0c120a1c165005e0934427842309a500be1268d91013200bc6c9834d068e0d4c66d8d8b1b1a365c06380bd018a0c340808d871a9635bc6cc85c5095e08440a18d95055e051c28d83090852013c6b14143849a36440178d9319b6031c6c383471b1a0d4c6cb834d1b1604046cc8211071e03146b784af017a352c03480af0856358c027810d02863952157c24d1b2200bc6c9834d1b16336c01f83471b1a0c341b6402f849a364404c82af005e365c1a78cdb1b16031c05e80c5061a10746c38d4b1ade0cfc211841b1b2a171c25681471ac6013c184820f0422082c6c48d991b0a0a942954309849a36441c68069015e19343ac837708aa0c1621b8d8e805f0abc1268d91013200bc080851f1b16108c20e8cdb0aca358c6ca80c7017a03146c788950612013c6c38d4b1ade09ec32b86bd0df6262c18284930416155431786691b0900be1578d99065a36541a08d8b0846358c027814d005e336a1b6c0911a2900be1268d91071e02bc06380bd018a361c6a58d6f042201a472f802e86830cb46ca824d1b220e3c0578cdb018e02f40628d871a9635bc2e2837b04f612b41e3432d883a0abe1268d9119b636341a086831b15060e18780ff06da36142aa84f9030635ea017c03f04f60ddc6c7830f005e0cc42058d5c84f702047348d7a805f00bc27c8d7a849b032466d4201855235aa0ffc4f9199905861d98d5c8277021c104412783a21aba059c3fb0166049c1688016824f07fc059813b065902ce21a8c6503fe02cc04b80ab03ae09341588e71024230141ea8c5518860eec0b081271d4e0804631836f06be38146984161886a07fc059824d05fd02ce21a8c6503fe2f641c280a902320abc05982b10bfe315445881db077a16ec31f81ff086a046415881db027606fc0598c55055e18145a48c670722367c6e4827b1ad205844568ddd090e310a1c2c43503fe0e142108c630af63c940ed86030b2910861c284450842319c21a8c6503fe22cc62a8677188611f472381210c0a05dc456849d0159108621a813b08410e1621a81ff116634a404c83850c32354a222c43503fe0d6c38f86ff18c6310c1af8c04886b31940ff813b16920af416682d118ce184c2228c63086a1ffc3a9864f03fe160479e8c5513ca32445ec44458b02076c206413b8c4204ea1b5c01d1e4e04a428c413b83fe160409d8c6504be318c13488b31c9a0e8479e8c4318ce315468c8c0482770b2c2e18af506d6)) (q (ReplayFast.packedGroup 6 0x388403e40b1857a011200ac015018201f200ac0b1012a22d400d81d904d2050457684dd0ff6044400a414195da2b9c058809519f2055a058c97f15822bb4546870115ce2ac46e7873f0c9e155413183fd028a2bba04ac0b115d6030403e8a9f12fe090c04a8aef082a2bb204ac09515ce03040588aeb15822a7c5768263000a05044bf873f0486193c4f085d08183013400d40b1812a2b9c3fd8292812b02544bf8547156102562838a9f01622bbc57685a10e6e379404a8a8d18f2160c00d8ab50009025628380b115da168439c871515de025403e80c108b6160c55a801a812b13642c8855d012a37a2060c01b057a294a058c14d15d62bb4306815300fe189439c80b11d2611f406083dd15b502c65768507000a064c05840c180363d3c23e8adb158203043798e8b1bd9054e0a68aeb06fa006a0a6c01b15822784026801b00fa13642c2855b06be260456d413f9cd233ba00dc01b15d902c6546897f053602d200dc01b15d6007409f89eb0162042a00dc01d0006066c00d8ae70c1a14f4312873f0d3627fc328825f151a07244bf413f80362b9c30689ff15de005c575858b0a7a04fa00dc153003624ac577860b13fe05345758ab112fe08f453283b91581054e00e82fb0ca105363fd887b1bf6006e00e8ac115de182c0a682830b062ac400b831700362baa0a6cec1000505163fd887b15d6185c4bf8fa70666160c1218f0b153d0506024862911ce2ac209fc93f12fd04e616886170c7e16b400e410d95e227c2069c23d047e2682052c2430665028e2c5853d1d61023667685ca80af023424d849700ae2ab2046c497196e125c23c80a481070aec475407b91ea04e447f807b1202000c69088f912021d9c041887b11f6183447983b70282060424288c907b20594086808313d6076c058407b827223fc3b3808310f623ec2be80a3011a0a8c00f821f07a601ea051c767010604e447f887b11f62404001857d04a2028c09f8cd104aa0b9416a85371f75028e04180a301a62b1209cc139120101ee464807b11dd050e1c18628810724044798017010623fa0a0c4491a4223e209fc8ef0a0e240400183b500f6232209cc8f3010723d42a481390e7e193c7d38583010504e62a48ee306220c5c3368e751205020e47a83b90a92174404188f1027201f42c283fd11f60fe448141398a921d9417584bb062e23e41c18ee2825712ec08bc17b045201f2088c1a30b49043665b80051f9a0b442ed8642814f12040534107850e0a7a080c74309fd00c60598031000103fe47582bb120103867248e7f0731036616782fe81a706240f184a30d85031e00e800f1e690306026807c807300e4070407b853e02d2004c0c700fa0134063807d0af2002456a807b15c20f7450280d31e7a057c06087390d461ba43798313064204c40cd8ac71a02097c16884c506b60de475d81d1008a08c40f940d3818e01f42bc8b011e7a137c2bc807b15c2002456a8aeb02be036471e40c78012031c0af855504c618a439c86f301a62bac56a807b15c20f7456381531efe131458040d38012031c0af855504c618a439c86f3000a09a4575807b15c22b545348b01158e1ddc74440c7818e31c468040c789021554131807b02a63c64580860b158e002456a8ae107ba05ec31287390dd21bcc22c8139090a10ec669407b80f639ec575407b8f02002456a843f00f6098c31487410e12034c563407b81fe2c04305857900122b54001880b018e3cec575865b090a1d2c54c82bd02ca11f423a807b06cd03fe001880b01fe3aec0c4810107e6084a080c101000503fe00180ff0203011c021847081ff0da4405800301f6345407f81e1158a340207fc80b0006069407dc4df199606840d1812306d200b2074c1d7059a0ac2071c3eb0d4d03661ee82be801301e424180091e9e0072069ce4b0279002600480c7956e113c47f40099016031c57080031982034c02480d91602038c00481d5090a0b742c183df16c60a0c0c4802d046a0b1a071ccc108fe137416b8f4f1c91002606c8b011c7a1cdc6f287390e2a000c0638ae115e600242c181b1090a12da004c0090c8e11ec7b7807c801333041ad846b0c1201f414181890011036606980c70f6a2b82069c0c7099e2b82063c66d160238f439c871508aa202c25d807d02a603ea060c62907d2012454840bd8b0e3c7a05ac1ad000102be67b812a812b0af4268408d832a23c2041c2431191002e02e800a80ff30844e2807f0a9e2eca03fcdc514aa30845f5807f165e020c611860f0c4a1cfc327804d183a005c60f85871f4e2eca041cdc514aa013403f8c21010309b4002407f80fe1bac5b8407f9842371452a8e2100fe0b2c1b5869880ff3074175804904ee21cc43b8c1f00fe308c73a84150b0e1cfc16e845b0c9e2e5203fcdc514aa21e41eb82d5075e186c13484db10ca04fc6944063847e08f44ba40618576261a029c1c3032233f46a381c719ad013e18082f905f900fe6ce8ddf0a22375a019cd9f0a1a3762018c77f138206b4595402f89863e82005cf4b1c06175a003c5530bca07fa000ccdb00c605340058d95060a35bc1268d91095a0e3401780af00d2001c1e186df0dba1b8c32c86490b8201fc0008031131635ec66d8e031b0e08cc0414007849a36441bd8d8b000e09346c8809906ee04546c7400788aa0c241268d910016) (ReplayFast.packedGroup 6 0x1c546f281e71092157c41f8a53057a116c39081c683cf078c39c86f303be0754420803500ce01ac037826907c23a0c5cd883f09ae076441c837f1e1220cc1f386a683c700d40ef804900ce18a4060843b1092060c31b883b087e20ca0efc7e10a2600d40eec04d0009075669081d483af000c01a41d59076075c0ea87390de600d4002806b00de00741348d131066000c78481a304f220e20eac1d50edd075e3f0804d0a25075601a844d1be218a4024881483933c2431b887e838f0d841bf4035901e00d415b884283871ec415d87de836336a46b882ef1b4906ae15c878a83530adc3f9409387e2024a063c2b71011010e15b8812806b203c01a84811e9e06a201ac785006a2284446880f018e010c44140c781de110471c4043901e18dc0d44035806a22e423e88a101a2007402185191179010e46180c710d900d6407806708ea048415d87d503b600d479c8707008634520d4c2bb0fa9031e037806900da1b4c7884077818e05ec6d0407580ea01dc04e809f03d5046e0bb80e9023505be2bf873d0eb60822010c07500420c2a064c7a9016a20a2018c29b0061024e0168d151251014e2b788fd0ae5012e30d81a90096176416f863e80970ad4049857d02de06a406780c30356012c00180c910f6186c2f485830bae18042b4805303ce25ba025c04b1c920b1c0d983308357089c0d084f909e609a420441a981260ad458682e50e7a06ac0f48093035200720d5cb0d0e7a012c27c84f31e9632843ad81b3053906a639e8887022a2922049c2b505ca21ec0d4861b012615f413482df12ca0e845d241a983723dcc466419f864a100209dc58107da0fbc1ce813b005906560bc80ad0c7e08842f5419391be0ab20c8c2bb0019060e24084cc82df1cf458682e5015905b60248624828731cc2aa82631cea1cfc39b864f1bca050c2c38fd3091a0224242816c82871f640a181830aaa098c73a87370c5e05bc13486991c9a044c4a08d1f090e21d44aa83db0f6d060e2aa82631cea1cdc6f2873f0c9e182c00287690ed62424175858702aa12342c686350b9202ec107848b1e01050e13b814302df161c368800e82db196c4934143828625043c0855504c639d439b8de50c1633d43198e3f12a2160c15e8e470dfe04842ff8caf051a0ac20a1c55504c6121c73a87371bca1234287892c801f01ec73b800f009a247a007c07b12460aec47182b71216155413187730b023cf400189171236003c49280171cea2a1409e400f8a0a3d3c233829f001d04b612181548207278c00e40ed80f6026c15d8c71118d026e04d807b057618dc463409b91b6235425f88cf0136015446d875d00f60adc15d88c7009a098c0a1409b91b6233c25f88d10ec215f463988dd10f6235c30686270e721ba47e588d31cfa0c940834055813626143d28055131e09a430d82bb056e25b41d0899c80ab27bc04d8055130a09dc15d82b712da267400182d1008a3d3c129821d025a0ac204dc9851e2627c402a80ed130a01344f482b7133a040c4c7816d0336323435586f1009a27a42c089bf0136276c4c08ee713a2371c4e5416d800627ba081c9bf0136276c72689d113de01242874055935e040c4c7816d09063cfc4f7843b00aa04f2081c26902da120c1f18f3f0c42052c4f78103000505b64c282db13de026c4e5842f02da263c02486290e721bcc726869903be274408989e91fae26fa0b6c105013627bc217805582da27c404d860f0c4e1d0438489db137e112c02a8df5090a196c4e8416d8136183c31387410e12276c30c89bf0aae01520b0cfcd1c1a24ba0afc60f03d905562aa841482a714fc31c40cd84be33a2017c0cd005d05160048afe8283177c3e440f98bfa03e202dc54100b502fe05f8806813726bc3d289850282272c04d829f021705ec16588b50d32097c0fc8e710946077408c83cb05a5026e24089ef0f4a398c38682211e7a026c25d8f4f021613dc27d8263079626fc0fe87e4828327bc78c8e7b13e227443058c8311b1009626e8581003e040431d86b904d20092091c2951dcd041e4bb8105020d04460f88e7f133104164d889a3022226cc0918263020a16047738f3d130226944d489a716c20f7421f86f5098904464d8811104c6048e4bb804d033d04464d8862f12ee268c73a873f0c9e0aec4b18581009a005c79e89ad027a3f4c4d44107856e264a06ec017027a2c545928dad141a01344c08c71163e2c6468c8b1a812b007c04a40c1809239d204ac4df1996048c21840158ca62d12006c01b012a0054575897f001a2a3414f81550aa22b9c0d68110801b2bb40838ae70c1a012447c897f002a2bac04a801b1562113c311873f0d361b24006858319ba0f5c1d88aef06b20d5c2c883210a2201f420881ca801b006c04a801515d6050400683d7002d003657680030036025400a8aeb11f225fc5768049020e2ac422781450bb22b9c30686230e7e1a6c39c87150dd20bac0f287f50ff2066c27c81cf039606ac0d480c100fe114c69b82971a0e347405d83ad06320ca4191824b19561aa406e800c8183041c573801b012a00545758cc515b62b04060814d89b23e420a2ccd107463d3c264828a820f2bb40248095002a2bac00d87fb0c3e132c577816b0aa213740d181a1143e05542c182dd090a32842d2810704dd050673484888223372c11580008183)))) (q (q (q (ReplayFast.packedGroup 6 0x3de00c884a81c7006407e408f8032023a069c0190cd5034600c8246819b1c4c02140c78006187c066825d04d20a4415e8cf30d4e13742148deb027e04340698a31048625c2060c0c70182034400180c681a314940d3861f019a09a429d819b058e008c73486910d9610ec314873f0d36072c45240c78c3e03345da40c18c3e033455540b193e62d5a025c239170500d6033803500962f1a04dcc7b00f901de2d5824f0bd1012e025813d109a2abc43d8bc10c1a01dc12a810714061cdc35881e31632099c0d680b104fd01de6618aae8097012c545406f99322b82025c13d1a4203dc0258004806b019c557806f178e00d4397404581de08b201acc710b860b44759803504c62f0c5df810701360dcc31f84850b0601dc31b8045167a2ec4118843f0b9d026e30d861716321c045e0409580ee0112041c7050e4a12d40b285cd04623f3203bc61b04d20e82037c06f05762aba037c06f19162aba037c06700db01ac14f807680d73dac1a240698fee1774512406797922754628806704ee183c0348ae50576299c2c080171e7a313c5ff8c3f079e1acc1ec848502ca39a414f8c6c80cf01ac6228b3f18a2019c7ef825f116a312c0e886bf00d901ae59f89d518a2153c03386290e7e1a6c034819b039e09a4353806b00db005c627406b8462224c11e8a67034204ea034c00318a1019e4a2844f18a1015e30e8718808701ec02182bb0c6e23aa021c0ff1276015c4a6804312ae26042cf894280af31c407f404380f60134041403585a209ac0ed815b03a60214158815d0b61006604d82b9006a01ac39c801902da18341bf80490c52030402b80430fb60a243e3844d0ec5010e00c805707c200d403587390136010c00cc06b0e72015c2aa80350032019c30786250a7614f41bf84e500d2131c4748101022201bc03687ac80df026c033806b00d201b43a7805718f2160c55a878a80cf01b43c8401980da1e44036806b0e9e015c04d801918f2160c55a81aa803300d403587390c1e189400c837f0a8600d403587390c1e189429d806d00ae23a449580950fce0aec3c5401980da015402b803500d61ce430786250a7601b4033857700321eb2036c06b0e7200d4036806f0c1e18942a7885d006a026c035873900de183c312854f00ae280c1bf84e50e9e31e415c85830ace1ee2037c06f00da01ac39c882d01c6209a037c06d006a01ac39c854b1b9e39d4416406d806a01ac39c8a0306fe015c0f8806d1b9e070a036c06d00ae00d4035873914060dfc0f88413001101b602b803500d61ce4501837f0b5a185c7e38f0d1cae0b62021c0c1008501ae0828637020a075c04d82b70de6015c03380fb03bd01a615c809a80af015c41e809a80af015c01a809b05d60014131806b00de01a406387170e361cec36d86f9018205b431485f30c1a10ec1bf887100da37b446088911e22199c45340c780ae00d404d82eb000a031c0ea8042818f03441bf80c700db00d404d82eb000a187c131806f00d201b426e816b0aa206d4134813906e2368c6ad81fb1e3504e62be84dd0aa204046fd816b006a026c17580050c3e098c033806f00da09a43a68ae90f1a06246d140c7818e026a068c06f00da178a02bc13906fe034439c8715006a026c03681630572055c02b87cc82c7058c037806d0bc622da0b1c03501360bac00281599a42012a09cc0d10e7200d404d82eb000a04e4744803501360bac00282690d4e0f6c379806b00de0564242846908c206a20acc03501360bac65a8004827300d404d82eb05be0012082c09b05720adc3d740d1806a026c175800504c605b4314860d06fe0344134803502d2223a068c03501360bac7b580048137034469081c9038e00d4033809b05260dfa071c0350c1603040f3409b8c1a280c313809b02c60412068c0d10392071c01a805501c6230409e8f191bc62272071c0d1039200d40ac8e7481a300d40e481ed006a18341bf860b0c1e17cc06881c700d601bc03680e3103620b435d82d1090a3bd423085830b5a098c2f8882281c700d4306837f0c1607240e380490c5209a40718787088e05a444240e399120b2409c40d1838e00d407181eb0c1e182c068882c83d700d40f581c903db3e543128549020d07ae07180351a1e072402a88270c1e189401a81598a9e04f2071c035039203040ac87ad140609a4071837e83cf00d43128a030a76098c1d2837e82b305640e341c9838e072439c86cd03ce11bc08141e988ca381a081cd210206005a0f3c8090826160403780691e7a21ac44e8381076e04f20f1cd210d32097c165836a83bf01ac03781e68393077c0e340578de61b3403780690392222c02b81e2839301ac03781c883bf077c0f2873903d2131c366806f00d23cf402681e383c622620f4c71500de01b42af8561083e353c2fa837f0b060fe42c086f300d601bc22f8fcb1121077e39c81df006a000c0cd87151a9e160c036841f06fe01bc2af81e907f21f6a0f4c7151a9e1b34351806f00d201b40f985c505760e043f641df83be131c0f487c10f7a01bc03587390de63c243df86cd1e3a21f43e341e98e721b343de8f1d1e761f1a0efc2bb0e721e3c351803509c6077a0f3c7ef1e121fca0f1cf1110cd077e034806d084d071e3f081c70a25075601a806f00da1b1406041c783be0754420803500de01b40f187390e6e) (ReplayFast.packedGroup 6 0x14035873f0c9e022c02c80288187020c05f801d004204f4083806d00b200a4393873b00d6373c06e4029810602fc00e8021027a2f4c5d783bb10be098c2e48a8f05ea08c426e80030346068431b813b0c7618740888029067a340a02cc083017e0074010813d0006068c0d0819b020e098c73a879b0b0e061439c873f046209140f782dd0d5a1bcc38a864f1f320af42428fcf0f8a01641c68637115e02c4203884f174e2f2c5df8e131bde3f5c13280d704e902c6058800c817f020c1318d21027a030c03e8c71155601b405f40c39a4204f415d80c318e20aec04182631c6601b40bd82291481030e6388a3a817f05ec543408395721c7455c808317be0134653408381922f44061813d0aaa00742c08bad07ca037c05f8bc70fd6033468c8faf0de62f9c05982d10c2e3af431f84850b06020a05fc0c90aaa0074061813d017e11f419385e10cde049c5f340df8192155400e871b0df2033405f865a819b03245e88bad0aaa030c09e8bc70fd634645f38ee7098a0f745dd40c99aaa31c451f40c38066040c0198b16817f125424e849f0942048423e80e902ee12a2057c021027d029e2bc84df1546154c0a0408b811602040538e650006392416380af08fa048470a8eb5005902be036808b014e0a6c0408619015e22a400080bf054214b40d688a4815f15e426f877b072e0404401820d058e39fc2b8846d0b5e0452053c04d01010256077801881170254741808b16ce09a416f806d000603e47b98732812b022c00e806d02220672045cf6b011612047a48080811701b404580950a922aaa04acf6b010239947b5808b012a020439f864f0e92160c76c822f032e126463a8172812b020414486290c4a10ec40f81828117022c0368d008117022c195808081170ad4173403f9f9a00be0bd802f05a23acc30c82f7012a0072017c2fb0116278c1e784df0af201b405983e50aa60e5c27e818710b200bc2d7804d09be15e4080839710062484070402f805e00fa045c17502fa252c32384df0af218b423f80a71e5501b6136806d08de186c16a826909b60444273405789ba015c74e84fc80a739fc029408799f6190203bc637068900ce1be800702720082017c0330a1614246cd40218016005a00fc06718b6315c0a68c028017001c690858100ee260400586010c0617ec27084dd0bbe0544043801f0c820b8c46f875b073e3d2c13e80c3041208141ce82a90872037c09b401f8bbe14642c08007003e3484181833b0eb63d2c25e820903461f12005c98108de05640028581000e348467f82990a621cf45ea808b0042168c19d8eb30eb6002c7a580af005e0592010c02115f9022e003815908de0a6439e86190a62160403b801f036e040467f86411f8e02cc064815b0eb61e847a5874d01860a9410240878bd218fc147863c800f001c277804d002e146404381e91aea24841538476810f013400b8159000e15441da846f0536001405980c909f213bc0d081a30b0214c430c873d0eb61e84786836f103a22fc042820502ae0a942ec863e806309a42d24007800e056400b400788de0a6c2c08d210aa2021c0188599000d021e65981bd077e0e1a003c031000615442378d210b02021c0008015000e1ea400b820904ae1174299816e800f000405981ad000e2c8c0458b2a810f00c400185511a42000400a8d13002e02147498e17026604d40668ed718da1cf41e840318062154400180b3088606ec237867b09c20a6c06485fb1a42160400b80851d26021c0978135005a03ac0bc863d1f4212940ca40318b02110c09882090bca19ec27085510376000c237878d006105964cf834b0361058e224843d182d04e62c084df03b63cac75d411182721374134857502221692051c83502ca028c5b98a6f16f213740018111034209a435c40a38f9e058c5bb80a30b0a0622051c0a316f1034e05d838d01a5028e0b48b7b02ca09dc0b18b77106201ac22d873f057a193c13480a314463c94156827316e9028e412814f014639ac1078241071a06620b4cb790c1a2de40b2816316ee01241e6816902ca058c5bb83e109ae2dd20ccceff01a506260268b7482d3226c511416596f20594002416382d22c1c4cb816316e62de414d8005100202d20b4c15914de34845bd807f02d212142438b6f0312068c02c418980062de20b6c7151bca09220b4cb7916f6058c5b989970a8a0b7433c8583063a085a0b2c04d0f9d058e3e788350aa200920adc151015a05e42f482210c7d055e002803082a316a42948ee0827f348409f801c8283040473f413f9492158c2ce8c18818f04e41f340c18182031a09cc1a1033104ae50489f907fa27da086c00d13e612c207cc5ad0af2137413482df01f21a9a082cd21001204ac69940ff84862aa2035c04902da183473a81050c6e01ac33680ff0b4d01ae03580ff99460412035c06b009218a40b6860d1cea03fa035c10d020a18dc035400f889a003a086c0490c52041431b816d0c1a2aac224844f11ce251a082c0490c5204146188f6b021904460d18002821b012473a81050c5204342238914821b012473a8ad9009239d46408105820a05b430680490c5239d454d893505aa1a5470682bb1f6a09a40a04105809239d464489390c5103fe62b844d12a503f6024844913f503ee07d860308c605442a940fb84d210ca00cc0190ed9)) (q (ReplayFast.packedGroup 6 0x116044804d0006066c024843f1c7a1d04384873f0c9e022430582630042015404787a300fa26f402282b70031023e3058049087e38f439b8de50112008402a858d04c61cfc32781e51fa612347e787ff02aa1e6424583c105da083c0684089809202dc21f8e3d0e721cdc3a086e90de6379438480c30036121c73e87831ec626ac6fa808909661d2c3408149072a0dd410d80b90f32023a061c0bf000502de00180bf003602dc00740bf88fa048405d40b78092112471e87410e12121c0c78e4b00aa344c4da4049809202dc69080bf1f2631c425d8068817f227c02440bb9d6a3a1a024c99b0f3a02dc03587371bca1cfc327804905d601b44ef860b0176276405f81e508de015424687ff02aa3f3c0a7820f01ed02fe1a280b68177097c05bc0b700da02fc00689891a4201540bd84bb017502fe15d80b700da0bac05f895f0f1225c44b481030976015413180c312d502fe05b806d05d611bc02a8c71009a1e744c689df04c6030c4ec40b783ba2292058cfcb0035028607a814a8137196c00d4095864a003a00fc0a1003d01ee2ba8269018e1a9a037c2f1001d015e2ac8e8f151e0e6c108805680c71104077841880a3000c0208051001e153c14f80631cd2342c68384f71e7a114a031c29f001e018c020843b0d2e21ba028c00f00a2113c0764051812a003c03d80630082000c04a800f00de0154045819b0c521ce435680510136182c07680451369026e5968bf3191e24c2028c19b0c521ce4356873f0c9e1ba4366808b00a203b404d8991191e273204dcfa70b06182c1fe820701622ad44e440518c521cdc358873f0c9e1ce437486cd0136182c1fe820701620aec52b8a110c160bac1338051016e12ec03f40b187720c9439a808106ca08ea04dc6290e721ba404582bb14ba067c476406f801e02540208063028a18a439b8de501160a7c4b9898912f6183c037807d176e1e6a037c6290e7e193c39c86cd00de160c323835b12f202061928a2880df3e9c4bc406383ba02540078d010a92010404580810c521cfc34d80030336026c051806f01620aec4528063039d02c608f89f48137025404086290e7e000c0cd869b056e229420281ce810301044ae4079804606942a9818b1a7d010603c804080f7153c2a48054808318dc007826301020014020809b00fa01ec22786290e7e193c09580b106921f0c4c440b18c521cfc32780951e5a3f3c3ba82310b6e02c204dc00304c6066c05f860f013502fe020800504c6020415d818d01e1010604a8145008202540a280030336098c0408f850137189439c86ad191a086400e40958116005a041c033027e005a037c60b0c1e2c4a02bc55902fe015c0a380d080cf003c1e78e9d0685012e2c3807c806b14fc007401b8106012c31780170036025404d8067003600d403740678106012e0458066806b00d404180030346068400d85810a460254002806b0e6e379439f864f0e721c5413b82630c161e6c24687ff1f9e0af4025812d04d23be43e28e13139d012e107814f106e0b1435b80d2806b032405f80950036033403380350096020c00d800501fa0aec7b58a5e819b025405f80831a4a098c3cd801b0095032600d8d32817f006c3f84095809a2a2c00dc0bf09760254041806d00ce003c00b801b0192259c52f8a6304be284c271860b1f2a1cdc6f2858d0e821c24358873f0c9e1ce435683bd0892152c6468c9114ca1acc25c858f0c62057c06a810901c5032604a80bf0976020c03680170576006e0078083062e006c4be89fd03822b8205fc095017e032400e808300da019c1318116819302fc0648d2115c1032604a801c817f025405f801d1a423ada05fc0bf012b020c0368067009a098c73a873f0c9e03242c08f3d012a003403e8fd3157d0256041806d00ce01341318e750e7e193c064846f012a2fd45fc8b3d1f9d0256041806d00ce01341318e750e7e193c064809518720ff40074095809a0324041806d00ce098c73a873f0c9e3f4c44487410e12000c0cd860b05d618dc6098771012a08b2064c04d010611bc57080030336160403680670c16311c79e8c3b0c6e305421f822d01de050a061ce750e6e379439f864f0c161ffc0aa8fcf0e8e0b0c16080f6816f182c73a87371bca16343a0870908920ef436886b314ca12e42c7848b016e034205fc08304c601b4033801d031a04141148d38817701f41318228810731f40268021189a31240418bfd0b023cf461e83bb01763f3c39386c70c6e305c0078163064a0d6205dc9d318fa01340108c4d0a9a003a041cc7d0b022b8c79e8c3d009a00846268067006a3b9c168802f0c32058c17f863f06e608c42c1848513a615343764069859600743868e71031a09a445a869905e607dc08e810b1ee9012e034804a80b30ee400740578176059c25c403b868e003a014c28500ad003e0148579001e0134014400f8106016430580291556040c25d813d017e0aec51c8fcb146e121c007803b0301003e01480830976003c51c40bf9f96016455580290106040c25d83171c7a1d04384801b027a2abc243810c80b300a402c804d15550166014808300da2aec15d804d148100a60418263017e00740148bcd00fa0adc5ae806d08de2f8409e8ba91cea0eec39f87410c9e1c242e480590c623bc4258405984c619e424284870cb62f0a014c0830186) (ReplayFast.packedGroup 6 0x3cf404b8b6705c2080c0c982230bfe191200ac0a30b023cf4019804d0012004c00a80ab16ce36ac034803e802b068c0d080330146006401785811e7a004c0268009002a0264034802309ba00c401fc29b056e01fc049835f011e0eec1e78db6804706840518019002602cc0dc8cb70536030405a82b700d500560d080330146006401785811e7a01340048013002a02cc0dc8cb700030a6c0608001016a023200acf3d002a09a46148f0f0b65005614d83cf016e3804682400185360004059801509b2026c05a81c5129e008a017c58100e6024404e80711bb6098200cc0330b02015400c8321090a3cf4009804d001218dc062835f017a02ec76f86f701721b643874019809a0b4401f802f0c323acc043892f0032020407d40558066013402a82d1007e00bc30c8eb3010e3bd449787e90102260a02ac055013e02ac04c840e80ab013400480c706be01542c08f3d0066030c04283d5016e373404a86370175030e063804d00aa160479e80330546030a063c013018b0adc03f40c3879e1dfa051c01b1e9d026e04d814d0e2a1c9405e83350171026e2c280bc81030b3c0ae80d903ea0ac203dc2bb028901be64d84031f9d017602d829e80ab0e9c03440359b7e115c6b6400f806a003c02a403b80760174685403b9a1637040218065018a11446e184d30f7600ec2158db4801f151c007406988aa0dba00dc47d0035016e12f806880af3c6400e40198bbe0e82009c5810032022431b8013009a00240378df90036289c00740199e7a0032009c03d011200cc0a2801909ba0134004801700b601f4134807b00de015c00980a306be026c0078fa70806020202dc0a3004a184c0268009028a02242c0853b001e0ee47d387250e461b346f2805b0016003202dcf3b10fa006c03783251935006605980890b0200f42c5804d0012004c00c800d1e7621f400d80af00dd0066059854109b200f42c5805b003201f4392816d0e4502be26c8611029a0d7c1ee8717199e218c688409b8a76150401280b2801718cc24284870135001e0058007027d002e09f800b015e15fc2f385a90bde14c43ad40af815e348412d40af9a4211cc05780cb142a033c69d400b9da2002a05fc0bf00cd01b61db800e80c3018403f4041856e0102030c2b701110026004883d00d9000e00180608183000c63040bf800634f2021c0030085005600180148167000c05940bd80060fd205dc00307ed02e600183fe816f000c1f240a780060e42052c0031769028e00188108127000c5c6408f80062e72046c0031655022e0018a4e8113000c564407f80062daa03ec003152501be0018ad680db000c5cc406b80062c42033c00314b5018e0018a7c80a7000c5364051800628ba025c0031501012600187d6808b000c62e404180062e8201ec003160500a60018a1a8047000c5a840218006281a009c003130d00260018c090012006c0118c7118b20084635807d0086004c63483bb00c618dc61640138066008a004c0030046008445d85811e7611f40908793002600a4673811b001100a623e812102ee0d7404982e88047000c67840218006008403e8c71190d008600180230042026445d80ab081d008e001801d00fa22ec15b8b99005e0b440b04021800601f415b84c11731007e0018a7d14f2161c540401780062c0c02581448007022c0014005890e01fa001c003000a15e426f804d002e00840538553081a0a0c080822f021d000e00284e51cca15e400f80510c3e33240118289000600a43a2879f0c0e0e747a08041018100a61348050804700142bc8e6500a2332400f84e500460e5c3bd81010366187c03380291dc9008e002805109ca04940018023007a13e40028051003e13944e3900d079e114c0374023800600142bc805109ca0444010802300a5010612f82a280433924001401f800a15e4272816b0aa21b9c0808e6f1cfd002623e801301ca0e72002c0510082002400240199d1e3f4c6754009803a09a445a86990bbe076408e800303460d52002c0050082008400e400581160104022806d001218dc4c0801b000a01ac39f864f04c60064006807d0bf204441348a6901fe023200cc981000a01ac15b80a300360444134801914d202245c540198146006c002806b0e821c2439f864f0e721c543748263003e012442288470bee0062044c7371bca1ce438a8a691df22e22004c06d0116001403587371bca1ce438a8009056e044413481ae80db010400e404980d61ce438a8c0b181e301c5ed841f0486074445a8b6c808331c40288d21008201240458d2e804713bc0118e4905010106638806d1a42098c73a87371bca1cfc327860b008a003c0448041025a05543ff83fd1b5e2882020c0030046003c1318e750e7e193c39c86e9008a292c0528a2b017e01a400d80410e6a295a044c2b30b1101b669084810006008c061806d008201a4680406d8036002413180031cea1ce437982bb14b2293453b8fd7022602ea02bc171003501267c98068808b011402b80491c59015e024806d1149012602680450092022c4f6404980ae0104035873f0c9e01ec007802100aa011402481530116279a02bc02100aa098c0f280450092022c04489890f5610fc314873f0e82270c15b864f0e12015c1c14089808a022c4e6404580920224026802100aa098c022800f08920ef405e86371391))) (q (q (ReplayFast.packedGroup 4 0x5601681e10ae215cc1d48c1a80270004009801509760004024801900b600540bd869f002a000404580490032016c0148063057a0b44025801f0c26006c731823100b2355a00dc0010092017400ccd21002b0004029801500da022a00ac00101160004002804b0032005403380531f6a121c04a872c8033000400e85790161005600081228027014415b80208013000405f400780223cf418f80750039001600080a50c320d8c14f8001000e15d402d80a48003013401980130002005400880a318e218dc02080130012006405980a7000a031200cc013018a002405d835f004a02dc04a853b003201bc24380448033025476f8f211935005631b8f4f18e20004019804d002a141c0538037079e02dc2838553001e377a002c35f015e00146a24015816600546388033079e02dc14f84f108a636f200acc710066160434c812f025209c43a88253130601941e780b7055500062c080010c5a006c30c801906e500060518019196e0a6c00a80330146006401785811e7a004c02680090046026405484a7040600c405981bf000100c62d98fc4804700542c0802300620822011c5810146006400a8023009a01a4019802f1e7a02141ea80ad023202dc01a8db68063160401980a3009a01a479e801300123dc403082b706be023c42a80928047) (ReplayFast.packedGroup 3 0x20c0058131081612ec1e780b7082e0a7c682400b8c6e0074336800b1f260042005c0031af213d40418007071202cc14f800f0075002614f80078c6e0024006801d0016001c7cb80f31f2606ca006c6210c6e0f8c74b81cc8017001c6bc807680130f8c19780a0800f18dc05240058af2000e00980030106004c03d8013000a002415d8088800b006c26f8001000a001c058853b072e040400a81a48013007c00d80051e7a02c4773800907ba004c01087250e461bcc6f282bb007a01f40068fb10c2624740054021802608f479e8a8f0321007e000801b04be029200dc00112c90056013802b09da005200cc2bb0025)) (q (ReplayFast.packedGroup 2 0x63402b8f9300b6006400b8039053e013c3448d0c800f001c14f80091f2e020c05b83cf1a0a036c02f804300123e5c04180b7079e357c0038d730212359407381368013020c31b800d1af2002429d877b003900260068d79016e0f3c1f180f30c6e002c023800900f23702006c00b09f6000a005c483000e) (ReplayFast.packedGroup 0 0x4003800500060074315857d014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25866 : (runProg 6 (evenMask 217) (s25866,get4 s25866 0) p25866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h76 h78 h84 h90 h93 h100 h102 h107 h114 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4297 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1123 u94 94),(R Z5203 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,(R (R Z5736 u102 102) u124 124),Z2164,Z2164⟩,(R u121 Z2961 121)⟩,⟨⟨Z270,(R Z4582 u124 124),Z270,Z270⟩,⟨(R Z1364 u28 28),(R Z5312 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6733 u4 4),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3446⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4797 u76 76) u90 90) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5416 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6840 u4 4) u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3757⟩,⟨⟨(R u1 Z814 1),(R (R Z5083 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5628,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7527 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1163 71),(R Z5236 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2222 107),(R Z5772 u124 124),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z327 71),(R Z4667 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5347 u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u107 Z2440 107),(R Z6753 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3525⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z4846 u76 76) u100 100),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1712,(R Z5451 u100 100),Z1712,Z1712⟩,⟨Z2646,(R Z6861 u4 4),Z2646,Z2646⟩,Z3825⟩,⟨⟨(R u114 Z897 114),(R Z5126 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2012 71),(R Z5652 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,(R Z7650 u28 28),Z2855,Z2855⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4459,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1198,(R Z5257 u100 100),Z1198,Z1198⟩,⟨Z2255,Z5829,Z2255,Z2255⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4727,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1571,(R (R Z5366 u90 90) u102 102),Z1571,Z1571⟩,⟨Z2487,(R Z6789 u4 4),Z2487,Z2487⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R Z4880 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1819,Z5490,Z1819,Z1819⟩,⟨Z2673,(R Z6879 u4 4),Z2673,Z2673⟩,Z3863⟩,⟨⟨Z971,(R (R (R Z5146 u84 84) u102 102) u124 124),Z971,Z971⟩,⟨Z2050,(R Z5682 u100 100),Z2050,Z2050⟩,⟨Z2877,(R Z7761 u28 28),Z2877,Z2877⟩,Z4223⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4524 u102 102),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1233 u84 84),Z5288,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2321 u61 61),(R Z5852 u124 124),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3380⟩,⟨⟨(R u65 Z418 65),(R Z4771 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1594 93),(R Z5394 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6813 u4 4),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z5060 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,(R (R Z5596 u100 100) u124 124),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7133 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u93 Z1067 93),(R Z5183 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2093 57),(R Z5704 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2917,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4303 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1128 u94 94),(R Z5207 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,(R (R Z5748 u102 102) u124 124),Z2175,Z2175⟩,Z3018⟩,⟨⟨(R Z296 u102 102),Z4633,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1373,(R Z5317 u90 90),Z1373,Z1373⟩,⟨Z2409,(R (R Z6738 u4 4) u28 28),Z2409,Z2409⟩,Z3470⟩,⟨⟨Z547,(R Z4810 u76 76),Z547,Z547⟩,⟨(R u1 Z1674 1),Z5435,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,(R (R Z6845 u4 4) u28 28),Z2619,Z2619⟩,Z3762⟩,⟨⟨(R u65 Z843 65),(R (R Z5087 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z5633,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2828,(R Z7588 u28 28),Z2828,Z2828⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1171 71),Z5242,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z5782,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4695,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1487 93),(R Z5351 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2451,(R Z6759 u4 4),Z2451,Z2451⟩,Z3547⟩,⟨⟨(R u78 Z682 78),(R (R Z4852 u76 76) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1727,(R Z5461 u102 102),Z1727,Z1727⟩,⟨Z2652,(R Z6865 u4 4),Z2652,Z2652⟩,Z3829⟩,⟨⟨Z921,(R (R Z5131 u84 84) u100 100),Z921,Z921⟩,⟨(R u71 Z2019 71),(R (R Z5659 u100 100) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,(R Z7735 u28 28),Z2859,Z2859⟩,(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,(R Z5263 u102 102),Z1205,Z1205⟩,⟨Z2259,(R Z5833 u124 124),Z2259,Z2259⟩,Z3321⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1578,(R (R (R Z5371 u90 90) u102 102) u124 124),Z1578,Z1578⟩,⟨Z2495,(R Z6794 u4 4),Z2495,Z2495⟩,Z3656⟩,⟨⟨(R u7 Z719 7),(R Z4885 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1824,(R Z5501 u124 124),Z1824,Z1824⟩,⟨Z2683,Z6920,Z2683,Z2683⟩,Z3875⟩,⟨⟨(R Z992 u28 28),(R Z5153 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2055,(R Z5686 u100 100),Z2055,Z2055⟩,⟨(R (R Z2899 u54 54) u64 64),Z7790,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4228⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4542 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5294,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2334,(R Z5869 u124 124),Z2334,Z2334⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z4781 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1604,(R Z5399 u90 90),Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R Z6821 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨Z777,(R Z5066 u84 84),Z777,Z777⟩,⟨Z1914,(R Z5605 u102 102),Z1914,Z1914⟩,⟨Z2758,Z7286,Z2758,Z2758⟩,(R Z3989 u76 76)⟩,⟨⟨Z1079,(R Z5187 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z5709 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2926 u128 128),(R (R Z4268 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4308 u90 90) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1139 7),Z5212,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u122 122),(R (R Z5752 u102 102) u124 124),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z318 71),Z4647,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R Z5324 u90 90),Z1389,Z1389⟩,⟨Z2425,(R Z6743 u4 4),Z2425,Z2425⟩,Z3500⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4834 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u65 Z1694 65),(R Z5441 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,(R Z6849 u4 4),Z2632,Z2632⟩,Z3789⟩,⟨⟨(R u65 Z851 65),(R Z5101 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z5644,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,(R Z7592 u28 28),Z2836,Z2836⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4429,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,Z5246,Z1182,Z1182⟩,⟨(R u107 Z2237 107),(R Z5786 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3231⟩,⟨⟨(R u7 Z336 7),(R Z4703 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5356 u90 90) u100 100),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6774 u4 4),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3572⟩,⟨⟨(R u78 Z689 78),(R (R Z4858 u76 76) u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5469,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2661,(R Z6869 u4 4),Z2661,Z2661⟩,Z3835⟩,⟨⟨Z940,(R (R (R Z5136 u84 84) u100 100) u124 124),Z940,Z940⟩,⟨Z2030,(R Z5664 u100 100),Z2030,Z2030⟩,⟨Z2866,(R Z7744 u28 28),Z2866,Z2866⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4486 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1217,(R Z5267 u102 102),Z1217,Z1217⟩,⟨(R u107 Z2269 107),(R Z5837 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3337⟩,⟨⟨Z386,(R (R Z4758 u76 76) u84 84),Z386,Z386⟩,⟨(R u93 Z1583 93),(R Z5377 u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2504 u128 128),(R Z6800 u4 4),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3665⟩,⟨⟨(R u71 Z733 71),(R Z4895 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1832,(R Z5506 u124 124),Z1832,Z1832⟩,⟨(R u114 Z2693 114),(R Z6993 u28 28),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3883⟩,⟨⟨Z1023,(R Z5169 u84 84),Z1023,Z1023⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5691 u100 100) u124 124),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7811,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4243⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4551 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5304,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2344 u125 125),(R Z6719 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3425⟩,⟨⟨Z460,(R (R Z4786 u76 76) u90 90),Z460,Z460⟩,⟨(R u30 Z1620 30),(R Z5408 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u114 Z2592 114),(R Z6831 u4 4),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3733⟩,⟨⟨(R u78 Z787 78),(R Z5072 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1922 u102 102),Z5610,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2769 u125 125),(R Z7447 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u30 Z1090 30),(R Z5191 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2126 121),(R Z5714 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2939 57),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),Z5219,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2216 107),Z5767,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z322 71),Z4659,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5341 u90 90) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2433 107),(R Z6747 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3506⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4839 u76 76) u100 100),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u65 Z1701 65),(R Z5446 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R Z6857 u4 4),Z2640,Z2640⟩,Z3806⟩,⟨⟨Z859,(R Z5119 u84 84),Z859,Z859⟩,⟨(R u7 Z1996 7),(R Z5648 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,(R Z7596 u28 28),Z2849,Z2849⟩,(R (R Z4145 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R Z5251 u100 100),Z1193,Z1193⟩,⟨(R u107 Z2241 107),Z5819,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3255⟩,⟨⟨(R u7 Z343 7),(R Z4715 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6783 u4 4) u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3612⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4865 u76 76),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1787 u43 43),Z5484,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2665,(R Z6875 u4 4),Z2665,Z2665⟩,Z3859⟩,⟨⟨(R Z966 u84 84),(R (R Z5141 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2042,(R Z5669 u100 100),Z2042,Z2042⟩,⟨Z2873,(R Z7755 u28 28),Z2873,Z2873⟩,(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4506 u100 100) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1228,Z5274,Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5848 u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u1 Z398 1),(R (R Z4765 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1589,(R Z5381 u90 90),Z1589,Z1589⟩,⟨(R u57 Z2518 57),(R Z6807 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u71 Z742 71),(R (R Z4901 u76 76) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1844 u4 4),(R Z5591 u100 100),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2735,(R Z6999 u28 28),Z2735,Z2735⟩,Z3947⟩,⟨⟨(R u93 Z1054 93),(R Z5174 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5700 u100 100) u124 124),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2910,Z7826,Z2910,Z2910⟩,Z4250⟩⟩,⟨⟨⟨Z247,Z4564,Z247,Z247⟩,⟨Z1355,(R Z5308 u124 124),Z1355,Z1355⟩,⟨(R u126 Z2377 126),(R Z6726 u4 4),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3434⟩,⟨⟨Z496,(R (R Z4792 u76 76) u90 90),Z496,Z496⟩,⟨Z1649,(R Z5412 u90 90),Z1649,Z1649⟩,⟨(R u114 Z2602 114),(R Z6835 u4 4),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3739⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1931,(R Z5615 u124 124),Z1931,Z1931⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7457,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,(R Z4018 u76 76)⟩,⟨⟨Z1106,(R (R Z5197 u90 90) u102 102),Z1106,Z1106⟩,⟨Z2151,(R Z5728 u102 102),Z2151,Z2151⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4287 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4298 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1124 u94 94),(R Z5204 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,(R Z5737 u102 102),Z2166,Z2166⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z271 u14 14),(R Z4583 u124 124),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1365 u28 28),(R Z5314 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6734 u4 4),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3447⟩,⟨⟨(R u107 Z535 107),(R (R Z4798 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u1 Z1663 1),(R (R Z5417 u90 90) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z6841 u4 4) u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3758⟩,⟨⟨(R u1 Z817 1),(R (R Z5084 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5629,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,Z7555,Z2825,Z2825⟩,(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4355,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1165 71),Z5237,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2224 107),Z5773,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z4668 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5348 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2441,(R (R Z6754 u4 4) u28 28),Z2441,Z2441⟩,Z3528⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1714,(R (R Z5452 u100 100) u124 124),Z1714,Z1714⟩,⟨Z2647,(R Z6862 u4 4),Z2647,Z2647⟩,Z3826⟩,⟨⟨(R u114 Z909 114),(R (R (R Z5127 u84 84) u100 100) u102 102),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2013 71),(R (R Z5653 u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,Z7676,Z2856,Z2856⟩,(R Z4173 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4463 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1200,(R Z5258 u102 102),Z1200,Z1200⟩,⟨Z2256,(R Z5830 u124 124),Z2256,Z2256⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z4731 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1572,(R (R Z5368 u90 90) u102 102),Z1572,Z1572⟩,⟨Z2489,(R Z6790 u4 4),Z2489,Z2489⟩,Z3647⟩,⟨⟨(R u7 Z710 7),(R (R Z4881 u76 76) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1820,Z5491,Z1820,Z1820⟩,⟨Z2674,(R Z6880 u4 4),Z2674,Z2674⟩,Z3864⟩,⟨⟨Z974,(R (R Z5147 u84 84) u102 102),Z974,Z974⟩,⟨Z2052,(R Z5683 u100 100),Z2052,Z2052⟩,⟨Z2878,(R Z7764 u28 28),Z2878,Z2878⟩,Z4225⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4526 u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1234 u84 84),Z5289,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2322,(R Z5864 u124 124),Z2322,Z2322⟩,Z3382⟩,⟨⟨(R u65 Z421 65),(R (R Z4772 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1595 93),(R (R Z5395 u90 90) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6814 u4 4),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3692⟩,⟨⟨(R u71 Z751 71),(R (R Z5061 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z5597 u100 100),Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z7217 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3983 u76 76)⟩,⟨⟨Z1072,(R Z5184 u84 84),Z1072,Z1072⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5705 u100 100) u124 124),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z2920,(R Z4264 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4304 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1132 7),Z5209,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,(R Z5749 u102 102),Z2177,Z2177⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z310 7),Z4635,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1377,(R Z5319 u90 90),Z1377,Z1377⟩,⟨Z2411,(R Z6739 u4 4),Z2411,Z2411⟩,Z3471⟩,⟨⟨Z550,(R (R Z4826 u76 76) u100 100),Z550,Z550⟩,⟨(R u1 Z1675 1),Z5438,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2620,(R (R Z6846 u4 4) u28 28),Z2620,Z2620⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R (R Z5090 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),Z5634,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,(R Z7589 u28 28),Z2830,Z2830⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4365,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1172 71),Z5243,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z5783,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z332 71),Z4698,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1490 93),(R (R (R Z5352 u90 90) u100 100) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2454,(R Z6760 u4 4),Z2454,Z2454⟩,Z3563⟩,⟨⟨(R u78 Z683 78),(R (R Z4854 u76 76) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1730,(R (R Z5462 u102 102) u124 124),Z1730,Z1730⟩,⟨Z2656,(R Z6866 u4 4),Z2656,Z2656⟩,Z3830⟩,⟨⟨Z924,(R (R Z5133 u84 84) u100 100),Z924,Z924⟩,⟨(R u71 Z2021 71),(R (R Z5660 u100 100) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,(R Z7738 u28 28),Z2860,Z2860⟩,(R Z4185 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4474 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,(R Z5264 u102 102),Z1206,Z1206⟩,⟨Z2260,Z5834,Z2260,Z2260⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R (R Z4755 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1580 93),(R (R Z5372 u90 90) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2498,(R Z6795 u4 4),Z2498,Z2498⟩,Z3658⟩,⟨⟨(R u7 Z722 7),(R Z4886 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,Z5502,Z1826,Z1826⟩,⟨Z2684,(R Z6961 u28 28),Z2684,Z2684⟩,Z3880⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z5154 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2064,(R Z5688 u100 100),Z2064,Z2064⟩,⟨(R (R Z2900 u54 54) u64 64),Z7791,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4543 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5295,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z5871 u124 124),Z2336,Z2336⟩,Z3388⟩,⟨⟨Z436,(R (R Z4782 u76 76) u124 124),Z436,Z436⟩,⟨Z1606,(R Z5400 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z6822 u4 4),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩,⟨⟨(R Z779 u14 14),(R Z5069 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1919 u102 102),(R (R Z5606 u102 102) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,(R Z7322 u28 28),Z2761,Z2761⟩,(R Z3991 u76 76)⟩,⟨⟨Z1082,(R (R Z5188 u84 84) u124 124),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5710 u102 102),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z2928 u128 128),(R (R Z4270 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4311 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z5764,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z319 71),Z4648,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,(R (R Z5325 u90 90) u124 124),Z1390,Z1390⟩,⟨(R Z2426 u43 43),(R Z6744 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3501⟩,⟨⟨Z599,(R Z4835 u76 76),Z599,Z599⟩,⟨(R u65 Z1695 65),Z5442,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,(R Z6851 u4 4),Z2633,Z2633⟩,Z3801⟩,⟨⟨(R u65 Z853 65),(R (R Z5115 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),(R Z5645 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2839,(R Z7593 u28 28),Z2839,Z2839⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4431,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,(R (R Z5247 u100 100) u102 102),Z1184,Z1184⟩,⟨(R u107 Z2238 107),Z5787,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4704 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5358 u90 90) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6779 u4 4),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R u78 Z693 78),(R Z4861 u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1765,Z5470,Z1765,Z1765⟩,⟨Z2662,(R Z6870 u4 4),Z2662,Z2662⟩,Z3837⟩,⟨⟨Z958,(R (R Z5137 u84 84) u100 100),Z958,Z958⟩,⟨Z2035,(R Z5665 u100 100),Z2035,Z2035⟩,⟨Z2868,(R Z7746 u28 28),Z2868,Z2868⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4488 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1222,Z5269,Z1222,Z1222⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z5844,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3339⟩,⟨⟨Z387,(R (R Z4760 u76 76) u84 84),Z387,Z387⟩,⟨Z1584,(R Z5378 u90 90),Z1584,Z1584⟩,⟨(R Z2505 u128 128),(R Z6801 u4 4),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3671⟩,⟨⟨(R u71 Z736 71),(R Z4897 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1835,Z5507,Z1835,Z1835⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z6995 u28 28),(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩,Z3884⟩,⟨⟨(R Z1044 u29 29),(R (R Z5170 u84 84) u124 124),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5692 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2905,Z7814,Z2905,Z2905⟩,Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4561,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1305 30),(R Z5305 u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2345 u125 125),(R Z6720 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3427⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1637,(R Z5409 u90 90),Z1637,Z1637⟩,⟨(R u114 Z2596 114),(R Z6832 u4 4),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3735⟩,⟨⟨(R u78 Z788 78),(R (R Z5073 u84 84) u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1923,Z5612,Z1923,Z1923⟩,⟨(R Z2770 u125 125),(R Z7448 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R Z1099 u54 54),(R Z5193 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2128 121),(R Z5716 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2940 57),(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1149 7),(R Z5220 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2217 107),Z5769,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z324 71),Z4662,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5342 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2435,(R Z6749 u4 4),Z2435,Z2435⟩,Z3512⟩,⟨⟨(R u78 Z629 78),(R (R Z4842 u76 76) u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1703 65),(R Z5447 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z6858 u4 4),Z2642,Z2642⟩,Z3808⟩,⟨⟨Z864,(R Z5120 u84 84),Z864,Z864⟩,⟨(R u7 Z1997 7),Z5649,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z7613,Z2852,Z2852⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1194,(R Z5254 u100 100),Z1194,Z1194⟩,⟨Z2242,Z5820,Z2242,Z2242⟩,Z3257⟩,⟨⟨(R u7 Z344 7),(R Z4716 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5362 u90 90) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2481,(R Z6785 u4 4),Z2481,Z2481⟩,Z3613⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4866 u76 76) u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1791 u43 43),Z5485,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2666,(R Z6876 u4 4),Z2666,Z2666⟩,Z3860⟩,⟨⟨(R Z967 u84 84),(R (R Z5143 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2044,(R (R Z5670 u100 100) u124 124),Z2044,Z2044⟩,⟨Z2874,(R Z7757 u28 28),Z2874,Z2874⟩,(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4510 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5275 u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5849,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1590 93),(R Z5390 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2525 57),(R (R Z6808 u4 4) u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3677⟩,⟨⟨(R u71 Z745 71),(R Z4902 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z5593 u100 100),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z7025,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3955⟩,⟨⟨(R u93 Z1058 93),(R Z5175 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2083,(R Z5701 u100 100),Z2083,Z2083⟩,⟨Z2911,Z7834,Z2911,Z2911⟩,Z4251⟩⟩,⟨⟨⟨Z263,Z4570,Z263,Z263⟩,⟨Z1358,Z5309,Z1358,Z1358⟩,⟨(R u126 Z2380 126),(R Z6727 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3437⟩,⟨⟨Z499,(R (R Z4794 u76 76) u90 90),Z499,Z499⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5413 u90 90) u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u114 Z2605 114),(R Z6837 u4 4),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3750⟩,⟨⟨(R u78 Z800 78),(R (R Z5078 u84 84) u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1937,Z5616,Z1937,Z1937⟩,⟨(R u126 Z2807 126),(R Z7491 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4022 u76 76)⟩,⟨⟨Z1108,(R Z5198 u90 90),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5729 u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z2955 121),(R Z4288 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4299 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1126 u94 94),(R Z5205 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,(R (R Z5745 u102 102) u124 124),Z2171,Z2171⟩,(R u121 Z2963 121)⟩,⟨⟨(R u78 Z287 78),Z4587,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1369,(R (R Z5315 u90 90) u100 100),Z1369,Z1369⟩,⟨Z2401,(R Z6735 u4 4),Z2401,Z2401⟩,Z3449⟩,⟨⟨(R u107 Z538 107),(R Z4800 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u1 Z1666 1),(R Z5431 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z6843 u4 4) u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3759⟩,⟨⟨(R u1 Z823 1),(R (R Z5085 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5630 u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2826,(R Z7568 u28 28),Z2826,Z2826⟩,(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4358,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1167 71),Z5239,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),Z5779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4670,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1484 93),(R Z5349 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2444 107),(R Z6756 u4 4),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3545⟩,⟨⟨(R u78 Z679 78),(R (R Z4848 u76 76) u100 100),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1723,(R Z5453 u100 100),Z1723,Z1723⟩,⟨Z2649,(R Z6863 u4 4),Z2649,Z2649⟩,Z3827⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5128 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z5655 u100 100) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2857,(R Z7691 u28 28),Z2857,Z2857⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4464 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1201,(R Z5260 u102 102),Z1201,Z1201⟩,⟨Z2257,Z5831,Z2257,Z2257⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z365 71),(R Z4732 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1574 u29 29),(R (R Z5369 u90 90) u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2491,(R Z6791 u4 4),Z2491,Z2491⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R Z4882 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,(R Z5492 u124 124),Z1821,Z1821⟩,⟨Z2675,(R Z6881 u4 4),Z2675,Z2675⟩,Z3866⟩,⟨⟨Z977,(R Z5150 u84 84),Z977,Z977⟩,⟨Z2053,(R Z5684 u100 100),Z2053,Z2053⟩,⟨Z2888,(R Z7768 u28 28),Z2888,Z2888⟩,Z4226⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4535 u102 102),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1235,(R Z5290 u124 124),Z1235,Z1235⟩,⟨Z2323,(R Z5866 u124 124),Z2323,Z2323⟩,Z3384⟩,⟨⟨(R u65 Z422 65),(R Z4774 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,(R Z5396 u90 90),Z1597,Z1597⟩,⟨(R u121 Z2544 121),(R Z6816 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨Z758,(R Z5063 u84 84),Z758,Z758⟩,⟨Z1897,(R Z5598 u102 102),Z1897,Z1897⟩,⟨Z2748,(R Z7252 u28 28),Z2748,Z2748⟩,(R (R Z3985 u76 76) u90 90)⟩,⟨⟨Z1076,(R (R Z5185 u84 84) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z5706 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2923,(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4306 u90 90) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),(R Z5210 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,(R (R Z5750 u102 102) u124 124),Z2180,Z2180⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z315 7),(R Z4643 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1379,(R Z5320 u90 90),Z1379,Z1379⟩,⟨Z2415,(R Z6740 u4 4),Z2415,Z2415⟩,Z3472⟩,⟨⟨Z553,(R Z4828 u76 76),Z553,Z553⟩,⟨(R u65 Z1689 65),Z5439,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6847 u4 4) u28 28),Z2623,Z2623⟩,Z3784⟩,⟨⟨(R u65 Z847 65),(R Z5095 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z5636 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2833,(R Z7590 u28 28),Z2833,Z2833⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4367,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1174 71),Z5244,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),(R Z5784 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z333 71),Z4699,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5353 u90 90) u100 100),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2463,(R Z6762 u4 4),Z2463,Z2463⟩,Z3564⟩,⟨⟨(R u78 Z685 78),(R (R Z4856 u76 76) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u114 Z1746 114),(R Z5463 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2658,(R Z6867 u4 4),Z2658,Z2658⟩,Z3831⟩,⟨⟨Z926,(R (R Z5134 u84 84) u100 100),Z926,Z926⟩,⟨(R u71 Z2022 71),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,(R Z7742 u28 28),Z2862,Z2862⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4484 u100 100),Z88,Z88⟩,⟨Z1210,(R Z5265 u102 102),Z1210,Z1210⟩,⟨Z2261,(R Z5835 u124 124),Z2261,Z2261⟩,Z3328⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1581 93),(R Z5374 u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2501 u128 128),(R (R Z6796 u4 4) u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3661⟩,⟨⟨(R u7 Z723 7),(R (R Z4887 u76 76) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z5503,Z1829,Z1829⟩,⟨Z2685,Z6965,Z2685,Z2685⟩,Z3881⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R Z5156 u84 84),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z2076,(R Z5689 u100 100),Z2076,Z2076⟩,⟨(R (R Z2902 u54 54) u64 64),Z7803,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4547 u102 102) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5296 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,(R Z5872 u124 124),Z2339,Z2339⟩,Z3390⟩,⟨⟨Z440,(R Z4783 u76 76),Z440,Z440⟩,⟨(R u30 Z1608 30),(R (R Z5401 u90 90) u124 124),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2551 121),(R Z6825 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩,⟨⟨(R Z780 u14 14),(R Z5070 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1920 u102 102),(R Z5607 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2766 u125 125),(R Z7357 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z3997 u76 76)⟩,⟨⟨(R u30 Z1084 30),(R Z5189 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5712 u102 102),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z2929 u128 128),(R (R Z4271 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z5215,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u122 122),Z5765,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),Z4654,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z5326 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2428 107),(R Z6745 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3503⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4837 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u65 Z1698 65),(R (R Z5443 u100 100) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z6852 u4 4),Z2634,Z2634⟩,Z3803⟩,⟨⟨(R u65 Z854 65),(R (R Z5116 u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z5646,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2840,(R Z7594 u28 28),Z2840,Z2840⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1189,(R Z5248 u100 100),Z1189,Z1189⟩,⟨(R u107 Z2239 107),(R Z5788 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4707,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5359 u90 90) u100 100),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6780 u4 4),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u78 Z696 78),(R Z4863 u76 76),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1768,(R Z5471 u124 124),Z1768,Z1768⟩,⟨Z2663,(R Z6872 u4 4),Z2663,Z2663⟩,Z3854⟩,⟨⟨Z961,(R (R Z5138 u84 84) u102 102),Z961,Z961⟩,⟨Z2036,(R Z5667 u100 100),Z2036,Z2036⟩,⟨Z2869,(R Z7752 u28 28),Z2869,Z2869⟩,Z4204⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4495 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1223,Z5270,Z1223,Z1223⟩,⟨Z2295,(R Z5845 u124 124),Z2295,Z2295⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R (R Z4761 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1586,(R Z5379 u90 90),Z1586,Z1586⟩,⟨(R Z2506 u128 128),(R Z6804 u4 4),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3672⟩,⟨⟨(R u71 Z739 71),(R Z4898 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1839,(R Z5588 u100 100),Z1839,Z1839⟩,⟨Z2719,(R Z6996 u28 28),Z2719,Z2719⟩,Z3885⟩,⟨⟨Z1046,(R Z5171 u84 84),Z1046,Z1046⟩,⟨(R Z2080 u102 102),(R Z5698 u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2907,Z7816,Z2907,Z2907⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4562,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5306,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u125 125),(R Z6723 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3428⟩,⟨⟨(R u78 Z484 78),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1638,(R (R Z5410 u90 90) u124 124),Z1638,Z1638⟩,⟨(R u114 Z2598 114),(R Z6833 u4 4),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3737⟩,⟨⟨Z794,(R (R Z5075 u84 84) u90 90),Z794,Z794⟩,⟨Z1925,Z5613,Z1925,Z1925⟩,⟨(R Z2771 u125 125),(R Z7449 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨Z1103,(R Z5195 u90 90),Z1103,Z1103⟩,⟨Z2136,(R Z5725 u102 102),Z2136,Z2136⟩,(R u57 Z2945 57),(R Z4285 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),Z5221,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2220 107),Z5770,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z325 71),Z4663,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5344 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2438 107),(R Z6750 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3519⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z4844 u76 76) u100 100),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u65 Z1704 65),(R Z5449 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,(R Z6859 u4 4),Z2644,Z2644⟩,Z3823⟩,⟨⟨Z866,(R Z5124 u84 84),Z866,Z866⟩,⟨(R u71 Z2007 71),(R Z5650 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,Z7625,Z2853,Z2853⟩,(R Z4161 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4451,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1195,(R Z5255 u100 100),Z1195,Z1195⟩,⟨Z2253,(R Z5821 u124 124),Z2253,Z2253⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z361 71),(R Z4723 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R (R Z5363 u90 90) u102 102),Z1553,Z1553⟩,⟨Z2482,(R Z6786 u4 4),Z2482,Z2482⟩,Z3620⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4867 u76 76),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u107 Z1805 107),(R Z5486 u124 124),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2671,(R Z6877 u4 4),Z2671,Z2671⟩,Z3861⟩,⟨⟨(R Z968 u84 84),(R (R Z5144 u84 84) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2047,(R Z5671 u100 100),Z2047,Z2047⟩,⟨Z2875,(R Z7759 u28 28),Z2875,Z2875⟩,(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4511 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1230 u84 84),Z5276,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5850 u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R u1 Z402 1),(R (R Z4767 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1591 93),(R Z5392 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6810 u4 4),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3689⟩,⟨⟨(R u71 Z746 71),(R (R Z5057 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,(R Z5594 u100 100),Z1874,Z1874⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨(R u93 Z1060 93),(R (R Z5176 u84 84) u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),(R Z5702 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,Z7847,Z2914,Z2914⟩,Z4252⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4571,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1361,(R Z5310 u124 124),Z1361,Z1361⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6729 u4 4),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3441⟩,⟨⟨Z514,(R (R Z4795 u76 76) u90 90),Z514,Z514⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5414 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6838 u4 4),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3753⟩,⟨⟨Z804,(R (R Z5080 u84 84) u90 90),Z804,Z804⟩,⟨(R (R Z1945 u46 46) u54 54),Z5625,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7499,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R Z4024 u76 76)⟩,⟨⟨Z1114,(R Z5200 u90 90),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5730 u102 102) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z2956 121),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4300 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1127 u94 94),(R (R Z5206 u90 90) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,(R Z5746 u102 102),Z2173,Z2173⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u78 Z290 78),Z4631,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1370,(R (R Z5316 u90 90) u102 102),Z1370,Z1370⟩,⟨Z2404,(R Z6737 u4 4),Z2404,Z2404⟩,Z3469⟩,⟨⟨(R Z540 u76 76),(R Z4806 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z6844 u4 4) u28 28),Z2613,Z2613⟩,Z3760⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z5631,Z1977,Z1977⟩,⟨Z2827,(R Z7578 u28 28),Z2827,Z2827⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1169 71),Z5240,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),Z5780,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4671,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1485 93),(R (R Z5350 u90 90) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2446 107),(R Z6757 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3546⟩,⟨⟨(R u78 Z680 78),(R (R Z4851 u76 76) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1725,(R Z5460 u102 102),Z1725,Z1725⟩,⟨Z2651,(R Z6864 u4 4),Z2651,Z2651⟩,Z3828⟩,⟨⟨Z917,(R (R Z5130 u84 84) u100 100),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z5656 u100 100) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2858,(R Z7693 u28 28),Z2858,Z2858⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R Z5261 u102 102),Z1203,Z1203⟩,⟨Z2258,Z5832,Z2258,Z2258⟩,Z3319⟩,⟨⟨(R u71 Z366 71),(R (R Z4751 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1577 u29 29),(R (R Z5370 u90 90) u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2493,(R Z6793 u4 4),Z2493,Z2493⟩,Z3654⟩,⟨⟨(R u7 Z714 7),(R Z4884 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1823,Z5493,Z1823,Z1823⟩,⟨Z2676,(R Z6883 u4 4),Z2676,Z2676⟩,Z3868⟩,⟨⟨Z983,(R Z5152 u84 84),Z983,Z983⟩,⟨Z2054,(R (R Z5685 u100 100) u124 124),Z2054,Z2054⟩,⟨Z2897,Z7787,Z2897,Z2897⟩,Z4227⟩⟩,⟨⟨⟨Z194,(R Z4539 u102 102),Z194,Z194⟩,⟨(R u57 Z1239 57),Z5291,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R Z5868 u124 124),Z2332,Z2332⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z4777 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R Z5398 u90 90),Z1598,Z1598⟩,⟨(R u121 Z2547 121),(R Z6818 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨Z776,(R Z5065 u84 84),Z776,Z776⟩,⟨Z1908,(R Z5600 u102 102),Z1908,Z1908⟩,⟨Z2749,(R Z7255 u28 28),Z2749,Z2749⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z1077,(R Z5186 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R (R Z5707 u100 100) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z2925 u128 128),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4307 u90 90) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1137 7),(R Z5211 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u122 122),(R Z5751 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z317 7),(R Z4644 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1381,(R Z5323 u90 90),Z1381,Z1381⟩,⟨(R Z2423 u43 43),(R Z6741 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3475⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4831 u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u65 Z1692 65),Z5440,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2629,(R Z6848 u4 4),Z2629,Z2629⟩,Z3787⟩,⟨⟨(R u65 Z849 65),(R Z5099 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z5637,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,(R Z7591 u28 28),Z2834,Z2834⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4422 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),(R Z5245 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2236 107),Z5785,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3211⟩,⟨⟨Z334,(R Z4702 u124 124),Z334,Z334⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5355 u90 90) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2472,(R Z6772 u4 4),Z2472,Z2472⟩,Z3570⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4857 u76 76) u102 102) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u114 Z1758 114),Z5466,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2660,(R Z6868 u4 4),Z2660,Z2660⟩,Z3833⟩,⟨⟨Z938,(R (R Z5135 u84 84) u100 100),Z938,Z938⟩,⟨(R u71 Z2023 71),(R (R Z5662 u100 100) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2865,(R Z7743 u28 28),Z2865,Z2865⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4485 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1212,(R (R Z5266 u102 102) u124 124),Z1212,Z1212⟩,⟨Z2262,Z5836,Z2262,Z2262⟩,Z3335⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1582 93),(R Z5375 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2503 u128 128),(R Z6798 u4 4),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3663⟩,⟨⟨(R u7 Z725 7),(R Z4888 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,Z5505,Z1830,Z1830⟩,⟨Z2686,Z6976,Z2686,Z2686⟩,Z3882⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z5167 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5690 u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2903 u64 64),Z7808,(R Z2903 u64 64),(R Z2903 u64 64)⟩,Z4242⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4548 u102 102) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5297,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2342 u125 125),(R Z6717 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3424⟩,⟨⟨Z456,(R (R Z4784 u76 76) u90 90),Z456,Z456⟩,⟨Z1614,(R Z5402 u90 90),Z1614,Z1614⟩,⟨(R u114 Z2590 114),(R (R Z6829 u4 4) u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3713⟩,⟨⟨(R Z782 u14 14),(R (R Z5071 u84 84) u124 124),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1921 u102 102),Z5609,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2767 u125 125),(R Z7413 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3999 u76 76)⟩,⟨⟨Z1088,(R (R Z5190 u84 84) u124 124),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5713 u102 102),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z2930 u128 128),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4325 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z5218,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u122 122),(R Z5766 u124 124),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z321 71),Z4655,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1393,(R (R Z5340 u90 90) u100 100),Z1393,Z1393⟩,⟨Z2430,(R Z6746 u4 4),Z2430,Z2430⟩,Z3505⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1700 65),(R Z5444 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z6856 u4 4),Z2635,Z2635⟩,Z3805⟩,⟨⟨(R u65 Z856 65),(R Z5117 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z5647,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,(R Z7595 u28 28),Z2848,Z2848⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4437,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,(R Z5250 u100 100),Z1191,Z1191⟩,⟨(R u107 Z2240 107),Z5818,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4711,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5360 u90 90) u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2479 u64 64),(R Z6782 u4 4),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3611⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4864 u76 76),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1771,Z5472,Z1771,Z1771⟩,⟨Z2664,(R Z6874 u4 4),Z2664,Z2664⟩,Z3858⟩,⟨⟨(R Z964 u84 84),(R (R Z5140 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2041,(R Z5668 u100 100),Z2041,Z2041⟩,⟨Z2872,(R Z7754 u28 28),Z2872,Z2872⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4504 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1224,Z5273,Z1224,Z1224⟩,⟨Z2310,Z5846,Z2310,Z2310⟩,Z3372⟩,⟨⟨(R u1 Z392 1),(R (R Z4763 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1588,(R (R Z5380 u90 90) u124 124),Z1588,Z1588⟩,⟨Z2507,(R Z6805 u4 4),Z2507,Z2507⟩,Z3674⟩,⟨⟨(R u71 Z740 71),(R (R Z4899 u76 76) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1843 u4 4),(R Z5590 u100 100),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2731,(R Z6997 u28 28),Z2731,Z2731⟩,(R Z3895 u76 76)⟩,⟨⟨(R u93 Z1051 93),(R Z5173 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2081 u100 100),(R Z5699 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2908,Z7825,Z2908,Z2908⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4563,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,Z5307,Z1341,Z1341⟩,⟨(R Z2347 u125 125),(R Z6724 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4789 u76 76) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1640,(R Z5411 u90 90),Z1640,Z1640⟩,⟨(R u114 Z2599 114),(R Z6834 u4 4),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3738⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1928,Z5614,Z1928,Z1928⟩,⟨(R u126 Z2800 126),(R Z7451 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4010 u76 76)⟩,⟨⟨Z1105,(R (R Z5196 u90 90) u100 100),Z1105,Z1105⟩,⟨Z2145,(R Z5727 u102 102),Z2145,Z2145⟩,(R u57 Z2947 57),(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z5235 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2221 107),Z5771,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z326 71),(R Z4666 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5345 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2439 107),(R Z6751 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3524⟩,⟨⟨(R u78 Z632 78),(R (R Z4845 u76 76) u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1706,(R Z5450 u100 100),Z1706,Z1706⟩,⟨Z2645,(R Z6860 u4 4),Z2645,Z2645⟩,Z3824⟩,⟨⟨Z875,(R (R Z5125 u84 84) u124 124),Z875,Z875⟩,⟨(R u71 Z2010 71),Z5651,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,Z7626,Z2854,Z2854⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1197,(R (R Z5256 u100 100) u124 124),Z1197,Z1197⟩,⟨Z2254,Z5822,Z2254,Z2254⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z362 71),(R Z4724 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1560,(R (R Z5365 u90 90) u102 102),Z1560,Z1560⟩,⟨Z2485,(R Z6788 u4 4),Z2485,Z2485⟩,Z3644⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4876 u76 76),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1814 u100 100),Z5487,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2672,(R Z6878 u4 4),Z2672,Z2672⟩,Z3862⟩,⟨⟨Z969,(R (R Z5145 u84 84) u102 102),Z969,Z969⟩,⟨Z2048,(R Z5680 u100 100),Z2048,Z2048⟩,⟨Z2876,(R Z7760 u28 28),Z2876,Z2876⟩,Z4215⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4512 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1231 u84 84),Z5285,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5851,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3378⟩,⟨⟨(R u65 Z415 65),(R (R Z4768 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1592 93),(R Z5393 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6811 u4 4),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3690⟩,⟨⟨(R u71 Z748 71),(R Z5058 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,(R Z5595 u100 100),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7132 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u93 Z1064 93),(R Z5177 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2091 57),(R (R Z5703 u100 100) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2916,Z7848,Z2916,Z2916⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4575,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1363 u28 28),Z5311,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2386 126),(R Z6731 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨(R Z515 u43 43),(R (R Z4796 u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5415 u90 90) u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z6839 u4 4) u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3756⟩,⟨⟨(R Z809 u76 76),(R (R Z5081 u84 84) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1946 u46 46),Z5627,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2813 126),(R Z7523 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1118,(R Z5201 u90 90),Z1118,Z1118⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5731 u102 102),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z2957 121),(R Z4295 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25866 ok25866)
