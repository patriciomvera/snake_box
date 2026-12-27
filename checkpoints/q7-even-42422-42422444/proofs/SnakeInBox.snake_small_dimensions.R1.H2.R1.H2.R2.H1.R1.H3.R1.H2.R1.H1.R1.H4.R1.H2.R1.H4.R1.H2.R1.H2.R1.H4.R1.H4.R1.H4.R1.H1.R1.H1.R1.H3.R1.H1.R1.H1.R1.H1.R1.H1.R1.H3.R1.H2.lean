import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s16096 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139654620758102) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 8191210142822503530532) (lf 26941055082509) (lf 26941055082509)) (lf 14698504347) (lf 1138774)) (node (node (lf 42334217805837) (lf 7453160220494521352200) (lf 42334217805837) (lf 42334217805837)) (node (lf 172627486793770) (lf 114361558171728) (lf 172627486793770) (lf 172627486793770)) (lf 1612349146718330918) (lf 1080990363735162982)) (node (node (lf 954862087519248530) (lf 909801898499457032) (lf 954862087519248530) (lf 954862087519248530)) (lf 8412670170696942895236) (lf 2023651) (lf 15033172054)) (node (node (lf 2886000675) (lf 972891878654083092) (lf 2886000675) (lf 2886000675)) (lf 14027432133) (lf 3195179) (lf 126459138850870))) (node (node (node (lf 1335435) (lf 136355549839472) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 7453376409769309945894) (lf 11879702695) (lf 11879702695)) (lf 52232909938767) (lf 136349911965724)) (node (node (lf 1302667) (lf 7305649318299359805448) (lf 1302667) (lf 1302667)) (node (lf 140200686117051) (lf 972891881472655422) (lf 140200686117051) (lf 140200686117051)) (lf 197919140266056) (lf 1736884)) (node (node (lf 6862900449933387776138) (lf 7010456379322219577356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1035937878814244998) (lf 16711876792) (lf 2031844)) (node (node (lf 125905692565637) (lf 7305793441184017317910) (lf 125905692565637) (lf 125905692565637)) (lf 14966972619) (lf 3342667) (lf 1144050657277231162))) (node (node (node (lf 10000375941) (lf 5460866824533992112136) (lf 10000375941) (lf 10000375941)) (node (lf 16174686383) (lf 8781505956480817807402) (lf 16174686383) (lf 16174686383)) (lf 15101321433) (lf 105562444922934)) (node (node (lf 5435957257) (lf 7231916385199915925512) (lf 5435957257) (lf 5435957257)) (node (lf 106115624272032) (lf 118760409989188) (lf 106115624272032) (lf 106115624272032)) (lf 62129856929895) (lf 131953878499386)) (node (node (lf 2214846487) (lf 118759604977676) (lf 2214846487) (lf 2214846487)) (lf 114912455614601) (lf 3211529) (lf 9371810766343270563868)) (node (node (lf 12416589989) (lf 7305631313796454940698) (lf 12416589989) (lf 12416589989)) (lf 8265082710607389065360) (lf 3457387) (lf 125358554284104))) (node (node (node (lf 1188959098322862084) (lf 7231790284410349322248) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550824083) (lf 104465953521726) (lf 12550824083) (lf 12550824083)) (lf 15504007363) (lf 136352327884864)) (node (node (lf 10403094675) (lf 855758702970912776) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 118761215295568) (lf 1613893) (lf 1613893)) (lf 9372026984762366017742) (lf 16644636744)) (node (node (lf 1318945) (lf 675621314945531924) (lf 1318945) (lf 1318945)) (lf 113813212455107) (lf 3227925) (lf 131956697628784)) (node (node (lf 90067113590792198824411146) (lf 101165808025632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232641372183) (lf 1105931) (lf 136355147055210)))) (node (node (node (node (lf 286739) (lf 1117015867520712794) (lf 286739) (lf 286739)) (node (lf 96768634470564) (lf 999917875538673700) (lf 96768634470564) (lf 96768634470564)) (lf 1794253) (lf 15033524320)) (node (node (lf 81000834017453136398098442) (lf 5903651732698609958920) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 104466155454634) (lf 122058139566174) (lf 104466155454634) (lf 104466155454634)) (lf 135805726941383) (lf 1144042957541720170)) (node (node (lf 10256777031044682629126) (lf 118756383457288) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 47833655337027) (lf 1859763) (lf 17046683734)) (node (node (lf 12013887651) (lf 828750302432985110) (lf 12013887651) (lf 12013887651)) (lf 1695823) (lf 3178801) (lf 136354877718582))) (node (node (node (lf 1597603) (lf 1144050660230021222) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 972888581327110182) (lf 12819226795) (lf 12819226795)) (lf 140202833862815) (lf 864785695783780396)) (node (node (lf 1433735) (lf 7010510420318724866056) (lf 1433735) (lf 1433735)) (node (lf 1144019871287689390) (lf 1071975471321563198) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 199018987479114) (lf 1867956)) (node (node (lf 1286173) (lf 7305631306099873546252) (lf 1286173) (lf 1286173)) (lf 44535120453701) (lf 1720444884026638398) (lf 139653412798566)) (node (node (lf 56628003266595) (lf 7674737329858134196246) (lf 56628003266595) (lf 56628003266595)) (lf 16040845519) (lf 3490139) (lf 1026940574693539904))) (node (node (node (lf 13221666949) (lf 6124949611188743929864) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 118759605272624) (lf 16174686381) (lf 16174686381)) (lf 123710025179297) (lf 119856096297014)) (node (node (lf 10805715085) (lf 855785093397463048) (lf 10805715085) (lf 10805715085)) (node (lf 1597507) (lf 8781560015069509140550) (lf 1597507) (lf 1597507)) (lf 69826438324327) (lf 15302393920)) (node (node (lf 6375596055) (lf 8191210129628363997196) (lf 6375596055) (lf 6375596055)) (lf 119310502109321) (lf 3326217) (lf 1117002670293975084)) (node (node (lf 828759099600830600) (lf 118759605092378) (lf 828759099600830600) (lf 828759099600830600)) (lf 8855446076609772716176) (lf 3482023) (lf 8634112164368642523208))) (node (node (node (lf 13490069641) (lf 972858892499451912) (lf 13490069641) (lf 13490069641)) (node (lf 101716973625493) (lf 118760410644548) (lf 101716973625493) (lf 101716973625493)) (lf 8634112179769926238370) (lf 136353133191244)) (node (node (lf 12013723795) (lf 972885280778911752) (lf 12013723795) (lf 12013723795)) (lf 117111747289283) (lf 9372026984762097385646) (lf 123158993305676)) (node (node (lf 10625756967207516225552) (lf 828750302298767380) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 129207314768067) (lf 3293463) (lf 125356808290358)) (node (node (lf 129205167038635) (lf 7453376406470775062560) (lf 129205167038635) (lf 129205167038635)) (lf 1117015867454554312) (lf 11543863340) (lf 1035947767908483158)))) (node (node (node (node (lf 1138821) (lf 1144050659424714842) (lf 1138821) (lf 1138821)) (node (lf 96768634421388) (lf 8781415882289246978086) (lf 96768634421388) (lf 96768634421388)) (lf 1843357) (lf 15704612970)) (node (node (lf 7527046286980976582794) (lf 7010456377123196321800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855786745484361882) (lf 8191237178713918963774) (lf 855786745484361882) (lf 855786745484361882)) (lf 1108016365720846534) (lf 109961632350236)) (node (node (lf 1269787) (lf 828743704692031500) (lf 1269787) (lf 1269787)) (lf 98531217785703672605851654) (lf 16712130791) (lf 131956025983066)) (node (node (lf 15369281699) (lf 7305658333195195957270) (lf 15369281699) (lf 15369281699)) (lf 7449731147) (lf 3375425) (lf 1026926280639512634))) (node (node (node (lf 1409359877) (lf 81373255860236) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 7010555475006696325162) (lf 16040583343) (lf 16040583343)) (lf 1144037465621479582) (lf 136350985707564)) (node (node (lf 1695919) (lf 972868788104249352) (lf 1695919) (lf 1695919)) (node (lf 1144019321196232862) (lf 7674737355146901635140) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 131407411765419) (lf 2031796)) (node (node (lf 18143888187405) (lf 7305649320498383061004) (lf 18143888187405) (lf 18143888187405)) (lf 44535120453641) (lf 140203706269886) (lf 16644964464)) (node (node (lf 11745419427) (lf 972888580253368342) (lf 11745419427) (lf 11745419427)) (lf 62128917192781) (lf 3490145) (lf 1144039662563606592))) (node (node (node (lf 188423) (lf 7305541231908302716936) (lf 188423) (lf 188423)) (node (lf 16174817457) (lf 7674737344151785357360) (lf 16174817457) (lf 16174817457)) (lf 15101206689) (lf 139647305891894)) (node (node (lf 11879456905) (lf 118759604944904) (lf 11879456905) (lf 11879456905)) (node (lf 14161584323) (lf 999917877820375110) (lf 14161584323) (lf 14161584323)) (lf 132507192090799) (lf 112163608428616)) (node (node (lf 14966595743) (lf 7453376395475658784780) (lf 14966595743) (lf 14966595743)) (lf 972888033719779464) (lf 3260685) (lf 1117012565898772524)) (node (node (lf 101166882275464) (lf 7674737332057157451802) (lf 101166882275464) (lf 101166882275464)) (lf 14698569923) (lf 3219847) (lf 1035940071327055948))) (node (node (node (lf 221195) (lf 5903633718300100444168) (lf 221195) (lf 221195)) (node (lf 101167217803412) (lf 936857586492899398) (lf 101167217803412) (lf 101167217803412)) (lf 125909249589412) (lf 1008926172627337306)) (node (node (lf 1243008891726479364) (lf 7453376393276635529224) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 125908377215173) (lf 1657386792662138960) (lf 16644669516)) (node (node (lf 123708011454609) (lf 972885281584218132) (lf 123708011454609) (lf 123708011454609)) (lf 8634058123378647646346) (lf 3178785) (lf 116561117970486)) (node (node (lf 8633859947400709554314) (lf 891800694129475616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 136354476007624) (lf 1138742) (lf 1035951066443415638)))) (node (node (node (node (lf 1204359) (lf 9372026976508780085344) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 999900283486847014) (lf 3154468903) (lf 3154468903)) (lf 1826911) (lf 17046790270)) (node (node (lf 1187975) (lf 7305631303900850290696) (lf 1187975) (lf 1187975)) (node (lf 35738356211759) (lf 972886383914434622) (lf 35738356211759) (lf 35738356211759)) (lf 1108016365720617126) (lf 139648446742556)) (node (node (lf 85232590957989897410068490) (lf 828744804203675660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 127007486189767) (lf 16712122584) (lf 131956428636256)) (node (node (lf 12148056197) (lf 936849887629803542) (lf 12148056197) (lf 12148056197)) (lf 14027448519) (lf 3162439) (lf 9371846811632964010042))) (node (node (node (lf 9463472261) (lf 104465013653546) (lf 9463472261) (lf 9463472261)) (node (lf 11216124826914795126800) (lf 101166479114282) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 53332689952801) (lf 128654941184106)) (node (node (lf 3288473613) (lf 7305676339897124077576) (lf 3288473613) (lf 3288473613)) (node (lf 175926223028256) (lf 972891881875308612) (lf 175926223028256) (lf 175926223028256)) (lf 130857655943338) (lf 13422362678)) (node (node (lf 88521223348365) (lf 7010528436916257636364) (lf 88521223348365) (lf 88521223348365)) (lf 57729259970569) (lf 3318163) (lf 864776894657511452)) (node (node (lf 12416508069) (lf 118757322981398) (lf 12416508069) (lf 12416508069)) (lf 132506252353737) (lf 3309929) (lf 918844280918343752))) (node (node (node (lf 1237127) (lf 5534689829625983565832) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 891817192172601406) (lf 12550840499) (lf 12550840499)) (lf 15772459235) (lf 136351925231674)) (node (node (lf 14027202705) (lf 7305766411889671651336) (lf 14027202705) (lf 14027202705)) (node (lf 15235342531) (lf 999917878088810570) (lf 15235342531) (lf 15235342531)) (lf 131407411994831) (lf 123158724870216)) (node (node (lf 12819095703) (lf 891789699013197836) (lf 12819095703) (lf 12819095703)) (lf 58829979623499) (lf 3260687) (lf 125358017249356)) (node (node (lf 32438613270563) (lf 7305658338692754096160) (lf 32438613270563) (lf 32438613270563)) (lf 14564368533) (lf 3408255) (lf 15302557782))) (node (node (node (lf 1269899) (lf 828744803935240200) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 1071965575314260038) (lf 16711622837) (lf 16711622837)) (lf 61029942616135) (lf 136354475335776)) (node (node (lf 117110136348821) (lf 891787499989942280) (lf 117110136348821) (lf 117110136348821)) (lf 125907840311429) (lf 16175186096) (lf 15705210986)) (node (node (lf 8265006124671624773776) (lf 972886381095862292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 44535388872717) (lf 3211559) (lf 136352864206902)) (node (node (lf 1417261) (lf 7010528450110397169700) (lf 1417261) (lf 1417261)) (lf 190221820584010) (lf 13422878792) (lf 16644866134))))) (node (node (node (node (node (lf 286725) (lf 1026943874973302874) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 7674737337554715590692) (lf 97318390292645) (lf 97318390292645)) (lf 999919527894007962) (lf 14630838362)) (node (node (lf 80999653353768227677749252) (lf 7674521149379438624776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 172627486793754) (lf 122060287705182) (lf 172627486793754) (lf 172627486793754)) (lf 131407143526599) (lf 136354878021734)) (node (node (lf 954862087049461892) (lf 972891877848776712) (lf 954862087049461892) (lf 954862087049461892)) (lf 8412670172895966150788) (lf 2023635) (lf 15435874390)) (node (node (lf 11208532131) (lf 936830093333495828) (lf 11208532131) (lf 11208532131)) (lf 114912724033677) (lf 3244331) (lf 16644866102))) (node (node (node (lf 1597579) (lf 139654621593726) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 7674737338654227218470) (lf 12819243183) (lf 12819243183)) (lf 69825364451415) (lf 1144000076588236828)) (node (node (lf 1433739) (lf 6272640657369000624136) (lf 1433739) (lf 1433739)) (node (lf 140200686117039) (lf 8191291221909447508030) (lf 140200686117039) (lf 140200686117039)) (lf 197919610052680) (lf 1474646)) (node (node (lf 8043492070650799079562) (lf 7305604284502109274124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1035941177416278150) (lf 210015244632158) (lf 17047519358)) (node (node (lf 125906229436549) (lf 7674728322658879438870) (lf 125906229436549) (lf 125906229436549)) (lf 16040714443) (lf 3457357) (lf 9371846814931498893376))) (node (node (node (lf 11074117765) (lf 5534653800828964536328) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607919) (lf 7674737340853250474026) (lf 132504104607919) (lf 132504104607919)) (lf 15101321425) (lf 109960223064118)) (node (node (lf 3288604689) (lf 7305703361494888349704) (lf 3288604689) (lf 3288604689)) (node (lf 106115624206496) (lf 999906876395864132) (lf 106115624206496) (lf 106115624206496)) (lf 69826572574827) (lf 16644522042)) (node (node (lf 6375612447) (lf 101164465848332) (lf 6375612447) (lf 6375612447)) (lf 119310502125705) (lf 3227913) (lf 1117002669220233244)) (node (node (lf 11879620745) (lf 7010510430214329516058) (lf 11879620745) (lf 11879620745)) (lf 8855378520966094717072) (lf 3285391) (lf 136353670561864))) (node (node (node (lf 9740205138888510980100) (lf 7305577260705321746440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740197) (lf 1071961177267748926) (lf 101716973740197) (lf 101716973740197)) (lf 15504007331) (lf 1144019867797536832)) (node (node (lf 12013707411) (lf 8781505937789120135176) (lf 12013707411) (lf 12013707411)) (node (lf 112713432342723) (lf 122060287049822) (lf 112713432342723) (lf 112713432342723)) (lf 9372026984762366017710) (lf 139651399532616)) (node (node (lf 53330676293661) (lf 828747003763834900) (lf 53330676293661) (lf 53330676293661)) (lf 129206375243971) (lf 3162391) (lf 139653279023230)) (node (node (lf 90068884478223274941366282) (lf 972881983854592032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 136904298930389) (lf 16644136967) (lf 136355549708400)))) (node (node (node (node (lf 548899) (lf 136354744451162) (lf 548899) (lf 548899)) (node (lf 792728653582860428) (lf 999889284209819684) (lf 792728653582860428) (lf 792728653582860428)) (lf 1794205) (lf 1867915)) (node (node (lf 6346382602072256233604) (lf 6125012661583527231496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104466155454618) (lf 7305793463174249873470) (lf 104466155454618) (lf 104466155454618)) (lf 135805726941351) (lf 136355549110384)) (node (node (lf 86871553228934) (lf 1071975467697684488) (lf 86871553228934) (lf 86871553228934)) (lf 47834058006599) (lf 1728691) (lf 123159932829786)) (node (node (lf 15235113123) (lf 7305631311597431685142) (lf 15235113123) (lf 15235113123)) (lf 6376005711) (lf 3359035) (lf 139654620758070))) (node (node (node (lf 7158066364012550996100) (lf 1117024664687607914) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 909818391173873702) (lf 16040452267) (lf 16040452267)) (lf 140202699612319) (lf 981879286095626284)) (node (node (lf 1695879) (lf 7231871349203642138632) (lf 1695879) (lf 1695879)) (node (lf 1144019871287689374) (lf 999903577860980798) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 199018987479082) (lf 15436513382)) (node (node (lf 18143888236565) (lf 7453205258689818394636) (lf 18143888236565) (lf 18143888236565)) (lf 57729259987013) (lf 140204243271902) (lf 131957099724906)) (node (node (lf 56628540203047) (lf 972886381230080022) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 3318163) (lf 1035953271506518080))) (node (node (node (lf 13221798021) (lf 6272523563778688778248) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 7305766433879904206896) (lf 132504104607917) (lf 132504104607917)) (lf 123710025113761) (lf 123154631229494)) (node (node (lf 11879456909) (lf 882806691161735176) (lf 11879456909) (lf 11879456909)) (node (lf 5033746499) (lf 972891882009526342) (lf 5033746499) (lf 5033746499)) (lf 132507192090855) (lf 128655746220096)) (node (node (lf 10805829787) (lf 855760901994168332) (lf 10805829787) (lf 10805829787)) (lf 119311039013001) (lf 3178765) (lf 1117004869317263404)) (node (node (lf 101166882275492) (lf 999900282681540634) (lf 101166882275492) (lf 101166882275492)) (lf 14698586323) (lf 3252619) (lf 9371981927318366765128))) (node (node (node (lf 900799099506311300) (lf 8191020976244990836744) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101167217918116) (lf 107764488405060) (lf 101167217918116) (lf 101167217918116)) (lf 125909316706469) (lf 16644735115)) (node (node (lf 12013756563) (lf 8191237149027105013768) (lf 12013756563) (lf 12013756563)) (lf 125907840311491) (lf 9372022478413690945710) (lf 15302492236)) (node (node (lf 106113677910173) (lf 7010483405318030360596) (lf 106113677910173) (lf 106113677910173)) (lf 8043708269824413548682) (lf 3326231) (lf 1080966172666970166)) (node (node (lf 102816082649251) (lf 7674737335355692335136) (lf 102816082649251) (lf 102816082649251)) (lf 123159866671304) (lf 1474695) (lf 1080983764853276758)))) (node (node (node (node (lf 1204357) (lf 136354744500320) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 855785095410728998) (lf 1433647) (lf 1433647)) (lf 1745101) (lf 2031751)) (node (node (lf 7527046286980775231620) (lf 7305604282303086018568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564735) (lf 882809987549134910) (lf 1564735) (lf 1564735)) (lf 1108016365720846502) (lf 15302098972)) (node (node (lf 50031738724379) (lf 7010429357724455305228) (lf 50031738724379) (lf 50031738724379)) (lf 98531217821735768159698950) (lf 17114783975) (lf 16644784218)) (node (node (lf 125905692565667) (lf 7010528442413815775254) (lf 125905692565667) (lf 125905692565667)) (lf 6375989319) (lf 3408193) (lf 1116998273186922554))) (node (node (node (lf 2483101701) (lf 87970325725196) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 7305703380186586021930) (lf 1450033) (lf 1450033)) (lf 1144037465621381278) (lf 1144008872681259052)) (node (node (lf 7600842271574581133446) (lf 8781397851398063046664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1581121) (lf 972886384317087812) (lf 1581121) (lf 1581121)) (lf 129207851638955) (lf 17047126142)) (node (node (lf 88521223397525) (lf 972867688861040652) (lf 88521223397525) (lf 88521223397525)) (lf 57729259986953) (lf 3195139) (lf 139654083887216)) (node (node (lf 15503581351) (lf 909809595080851478) (lf 15503581351) (lf 15503581351)) (lf 62128917192777) (lf 3514795) (lf 1117019164310814784))) (node (node (node (lf 319495) (lf 7453115184498247565320) (lf 319495) (lf 319495)) (node (lf 16174686353) (lf 972886382974910512) (lf 16174686353) (lf 16174686353)) (lf 123709622460577) (lf 864793392365174842)) (node (node (lf 14026940553) (lf 999900281473581064) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 118760544206918) (lf 15235326147) (lf 15235326147)) (lf 140203907735783) (lf 14228717640)) (node (node (lf 10671579287) (lf 7674737324360576057356) (lf 10671579287) (lf 10671579287)) (lf 972891882211819656) (lf 3162383) (lf 1117019162968637484)) (node (node (lf 101166882259080) (lf 891797395594592282) (lf 101166882259080) (lf 101166882259080)) (lf 14698569875) (lf 3416479) (lf 1117015866581188684))) (node (node (node (lf 352267) (lf 6124994647185017716744) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 118760544862278) (lf 34638307581975) (lf 34638307581975)) (lf 125909249589412) (lf 1053962168901124186)) (node (node (lf 99516339626131) (lf 7674737322161552801800) (lf 99516339626131) (lf 99516339626131)) (lf 117111478853765) (lf 1657386792662138928) (lf 14631469146)) (node (node (lf 864779649745649808) (lf 882786897804951572) (lf 864779649745649808) (lf 864779649745649808)) (lf 8634058124478159274122) (lf 3211553) (lf 125357210992694)) (node (node (lf 8633913991695816810634) (lf 909815092638990368) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1117015867454554312) (lf 12483354682) (lf 1080987063388209238)))) (node (node (node (node (lf 1335431) (lf 1144050659827368032) (lf 1335431) (lf 1335431)) (node (lf 4228243495) (lf 101166210678822) (lf 4228243495) (lf 4228243495)) (lf 53332690034775) (lf 774704907143184412)) (node (node (lf 1302673) (lf 7453205256490795139080) (lf 1302673) (lf 1302673)) (node (lf 69823350956087) (lf 8191246185913173721150) (lf 69823350956087) (lf 69823350956087)) (lf 62129454243913) (lf 16644407340)) (node (node (lf 120409073885339) (lf 7305586270103599759372) (lf 120409073885339) (lf 120409073885339)) (lf 127007486173379) (lf 16712122552) (lf 16644833376)) (node (node (lf 15369412773) (lf 118759605059606) (lf 15369412773) (lf 15369412773)) (lf 14966989007) (lf 3227975) (lf 125358554169402))) (node (node (node (lf 10000343173) (lf 12752191550) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 7305766430581369323562) (lf 11879702701) (lf 11879702701)) (lf 193520556818512) (lf 16644472971)) (node (node (lf 5435957261) (lf 7453250292487068925960) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389089) (lf 8191291225207982391364) (lf 106115691389089) (lf 106115691389089)) (lf 129207784521898) (lf 2031670)) (node (node (lf 10805813397) (lf 972870987395973132) (lf 10805813397) (lf 10805813397)) (lf 57729796874249) (lf 3482023) (lf 1144000075715231772)) (node (node (lf 11208532105) (lf 999881587628425238) (lf 11208532105) (lf 11208532105)) (lf 132505178546321) (lf 3342697) (lf 8043699260418551283784))) (node (node (node (lf 1368199) (lf 5682263782215928414216) (lf 1368199) (lf 1368199)) (node (lf 12148170915) (lf 936853188446388286) (lf 12148170915) (lf 12148170915)) (lf 15369789635) (lf 1144016569262653498)) (node (node (lf 1543675923) (lf 7453340364479616499720) (lf 1543675923) (lf 1543675923)) (node (lf 14161633475) (lf 999910174930747466) (lf 14161633475) (lf 14161633475)) (lf 131407411994799) (lf 15302459464)) (node (node (lf 14966579351) (lf 972888579582279692) (lf 14966579351) (lf 14966579351)) (lf 58829979639883) (lf 3293455) (lf 15302557876)) (node (node (lf 58827831877675) (lf 936849888300892192) (lf 58827831877675) (lf 58827831877675)) (lf 119311307415701) (lf 3473791) (lf 128658163007594))) (node (node (node (lf 1400971) (lf 7010438362724686807048) (lf 1400971) (lf 1400971)) (node (lf 16711688377) (lf 118760813297738) (lf 16711688377) (lf 16711688377)) (lf 61029942616103) (lf 1144037459983581280)) (node (node (lf 117110136283269) (lf 8781541966586139164680) (lf 117110136283269) (lf 117110136283269)) (lf 125908377182341) (lf 132507124760752) (lf 2031828)) (node (node (lf 1008911880453079184) (lf 8191246162823429537812) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1495239061920104516) (lf 3309863) (lf 1144024264971190326)) (node (node (lf 26941055131685) (lf 972870989006585892) (lf 26941055131685) (lf 26941055131685)) (lf 190221820583962) (lf 1736839) (lf 1053968763756265558))))) (node (node (node (node (node (lf 286731) (lf 8486511200076538052698) (lf 286731) (lf 286731)) (node (lf 97318390292621) (lf 8191246171619522560036) (lf 97318390292621) (lf 97318390292621)) (lf 1843419) (lf 14630871130)) (node (node (lf 81000833945388945089052676) (lf 972859992011096072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015911211163) (lf 14497022056) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526567) (lf 1144040758518464614)) (node (node (lf 954862087519248516) (lf 936823496263729160) (lf 954862087519248516) (lf 954862087519248516)) (lf 8412670172896167501956) (lf 2023603) (lf 15704342614)) (node (node (lf 11476967587) (lf 118757188763668) (lf 11476967587) (lf 11476967587)) (lf 14027432077) (lf 3260715) (lf 139653278580790))) (node (node (node (lf 1335443) (lf 1117021365884239974) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 972886382303821862) (lf 16040468655) (lf 16040468655)) (lf 105785658228184424395685918) (lf 94567328563244)) (node (node (lf 1695883) (lf 6494001586253917896712) (lf 1695883) (lf 1695883)) (node (lf 140200686117023) (lf 936853183077679166) (lf 140200686117023) (lf 140200686117023)) (lf 1925227) (lf 14631207002)) (node (node (lf 8043618171440365453450) (lf 828750301761896460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1035941177349128326) (lf 210015244632126) (lf 128658296356966)) (node (node (lf 8412526040113556504708) (lf 882787997316579350) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14966972615) (lf 3391835) (lf 1026932878112030784))) (node (node (node (lf 13221601413) (lf 5682227753418909384712) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 8781541985277836836906) (lf 12953460909) (lf 12953460909)) (lf 15101321377) (lf 14228217910)) (node (node (lf 5436219409) (lf 7453277314084833198088) (lf 5436219409) (lf 5436219409)) (node (lf 869299194036617376) (lf 972888583474593862) (lf 869299194036617376) (lf 869299194036617376)) (lf 69826572574823) (lf 139650460008506)) (node (node (lf 2080595991) (lf 7305766414088694906892) (lf 2080595991) (lf 2080595991)) (lf 119311039013061) (lf 3260681) (lf 1080958476085542956)) (node (node (lf 12416491657) (lf 828755800259641370) (lf 12416491657) (lf 12416491657)) (lf 8855446076609906966672) (lf 3375473) (lf 1117012567777820744))) (node (node (node (lf 9731907717) (lf 7453151213295266594824) (lf 9731907717) (lf 9731907717)) (node (lf 101716973740181) (lf 891820490707484740) (lf 101716973740181) (lf 101716973740181)) (lf 15772442819) (lf 1035937874518523976)) (node (node (lf 14161191059) (lf 7305793433487435923464) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853827) (lf 1071978771601277022) (lf 117111478853827) (lf 117111478853827)) (lf 8855513644349823500462) (lf 14228750412)) (node (node (lf 10625612834976808796176) (lf 7010456383720266088468) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 120410416439491) (lf 3227927) (lf 900822184887795766)) (node (node (lf 129204361732267) (lf 8191237162221244547104) (lf 129204361732267) (lf 129204361732267)) (lf 136903762026697) (lf 10470088732) (lf 139654621462654)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371981937213971415130) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470540) (lf 7305676356389798494246) (lf 96768634470540) (lf 96768634470540)) (lf 1843413) (lf 15436144742)) (node (node (lf 7526974222789667537028) (lf 6272586614173472079880) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104466155389082) (lf 7674728344649111994430) (lf 104466155389082) (lf 104466155389082)) (lf 131407143297191) (lf 139654620864638)) (node (node (lf 86871553228934) (lf 999873891047030792) (lf 86871553228934) (lf 86871553228934)) (lf 56630151028807) (lf 135255098540210) (lf 15302606938)) (node (node (lf 8338730055520019054755) (lf 720658410730946582) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 3391803) (lf 7379562422871689527354))) (node (node (node (lf 1089541) (lf 1144050660498456682) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 8781559997477323096102) (lf 12819226791) (lf 12819226791)) (lf 1144037465621479630) (lf 1035922481624170540)) (node (node (lf 1433759) (lf 7305658325498614562824) (lf 1433759) (lf 1433759)) (node (lf 9371810785588751483038) (lf 8781650082664010203198) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407411962059) (lf 15704948842)) (node (node (lf 18143888236557) (lf 8191075021639542636556) (lf 18143888236557) (lf 18143888236557)) (lf 40136939708425) (lf 140204243271870) (lf 16644915306)) (node (node (lf 10846928735012479320070) (lf 8191246163922941165590) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 53331750395977) (lf 3342687) (lf 1053967670016032832))) (node (node (node (lf 1105927) (lf 6493884492663606050824) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 7453340386469849055280) (lf 132503030833297) (lf 132503030833297)) (lf 15101272273) (lf 126453166161974)) (node (node (lf 14026940557) (lf 891813890416492552) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 8191291226307494019142) (lf 13356277955) (lf 13356277955)) (lf 140203907735787) (lf 16644571200)) (node (node (lf 10805829783) (lf 7305793435686459179020) (lf 10805829783) (lf 10805829783)) (lf 972891882211819716) (lf 3195149) (lf 125358554054700)) (node (node (lf 96768164659336) (lf 7305766421785276301338) (lf 96768164659336) (lf 96768164659336)) (lf 14295916739) (lf 3449251) (lf 1117021363870974024))) (node (node (node (lf 1138699) (lf 666607518621007880) (lf 1138699) (lf 1138699)) (node (lf 101167217918100) (lf 1071964475802632260) (lf 101167217918100) (lf 101167217918100)) (lf 15369781444) (lf 128652189450326)) (node (node (lf 7748434236364146507923) (lf 882780300735184904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377182403) (lf 1974385) (lf 126457528238156)) (node (node (lf 123705863954589) (lf 7305631310497920057364) (lf 123705863954589) (lf 123705863954589)) (lf 8634004080183119200394) (lf 3162395) (lf 136351924568118)) (node (node (lf 129205167022243) (lf 972886381901168672) (lf 129205167022243) (lf 129205167022243)) (lf 136354476007636) (lf 1474699) (lf 136354072313942)))) (node (node (node (node (lf 1335429) (lf 1144039664711090272) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 936849888703545382) (lf 3288719403) (lf 3288719403)) (lf 1745053) (lf 2031755)) (node (node (lf 81605370723245044590002182) (lf 6493974564656153624584) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356244535) (lf 8781532989073698357310) (lf 35738356244535) (lf 35738356244535)) (lf 1071983720075411622) (lf 131951865233436)) (node (node (lf 85231410240267290920763402) (lf 7305577262904345001996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 113812943986883) (lf 139654621749478) (lf 139652607492186)) (node (node (lf 12148121765) (lf 7453250300183650320406) (lf 12148121765) (lf 12148121765)) (lf 7449731143) (lf 3522881) (lf 7527172404258653405242))) (node (node (node (lf 1409392645) (lf 122056126218266) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622125) (lf 972874287944171562) (lf 35737416622125) (lf 35737416622125)) (lf 1144036915530023070) (lf 105565197000768)) (node (node (lf 1140957193) (lf 6494019600652427411464) (lf 1140957193) (lf 1140957193)) (node (lf 35738356162593) (lf 8191246189211708604484) (lf 35738356162593) (lf 35738356162593)) (lf 130857656139978) (lf 12482723894)) (node (node (lf 86322065875085) (lf 7010510422517748121612) (lf 86322065875085) (lf 86322065875085)) (lf 57729796874309) (lf 3227907) (lf 17047683198)) (node (node (lf 1035923583015338118) (lf 936831192845123606) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 132505178595529) (lf 3424615) (lf 1117021363334103104))) (node (node (node (lf 581639) (lf 7674476113383164837896) (lf 581639) (lf 581639)) (node (lf 132504104607889) (lf 891809490222497840) (lf 132504104607889) (lf 132504104607889)) (lf 1013431976446263456) (lf 981886982677020730)) (node (node (lf 11879587985) (lf 101164197412872) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 999907975907491910) (lf 13624729795) (lf 13624729795)) (lf 132507192058031) (lf 13422477384)) (node (node (lf 12819095707) (lf 972886380558991372) (lf 12819095707) (lf 12819095707)) (lf 972891882211803272) (lf 3211535) (lf 1117021361991925804)) (node (node (lf 1400875) (lf 972888580521803802) (lf 1400875) (lf 1400875)) (lf 119311307530437) (lf 3359103) (lf 136354744336460))) (node (node (node (lf 614411) (lf 6272568599774962565128) (lf 614411) (lf 614411)) (node (lf 12953526453) (lf 999907981276201030) (lf 12953526453) (lf 12953526453)) (lf 15369535652) (lf 136354072715354)) (node (node (lf 117110136283283) (lf 972886380290555912) (lf 117110136283283) (lf 117110136283283)) (lf 125907571875973) (lf 132507191877809) (lf 1867988)) (node (node (lf 1008894837821505680) (lf 7453376399873705295892) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1679437) (lf 3244321) (lf 136352327270454)) (node (node (lf 8633913990596238000266) (lf 999917875270238240) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1794139) (lf 12483387450) (lf 136354475016278)))) (node (node (node (node (lf 1597575) (lf 136354878750822) (lf 1597575) (lf 1597575)) (node (lf 7449468967) (lf 8191210143922015158310) (lf 7449468967) (lf 7449468967)) (lf 69825498701915) (lf 85771235541020)) (node (node (lf 1433745) (lf 972865489569316872) (lf 1433745) (lf 1433745)) (node (lf 69823216705591) (lf 891817186803892286) (lf 69823216705591) (lf 69823216705591)) (lf 197919610052710) (lf 13423247432)) (node (node (lf 120407194820755) (lf 675616916899020812) (lf 120407194820755) (lf 120407194820755)) (lf 927851487757353094) (lf 136905708208312) (lf 139653010145376)) (node (node (lf 15369281669) (lf 101165136936982) (lf 15369281669) (lf 15369281669)) (lf 16040730831) (lf 3293511) (lf 1144030866067931194))) (node (node (node (lf 11074084997) (lf 122058542137406) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 7453340383171314171946) (lf 132503030849709) (lf 132503030849709)) (lf 193520556818464) (lf 139650057461886)) (node (node (lf 2214731785) (lf 972870987127537672) (lf 2214731785) (lf 2214731785)) (node (lf 106115288670369) (lf 936856481612562500) (lf 106115288670369) (lf 106115288670369)) (lf 1071985919098699946) (lf 17046683702)) (node (node (lf 10537312397) (lf 7010555458514021908492) (lf 10537312397) (lf 10537312397)) (lf 114912455614661) (lf 3383707) (lf 7084387479601361141788)) (node (node (lf 12416589991) (lf 828750302701420570) (lf 12416589991) (lf 12416589991)) (lf 132506252353681) (lf 3391851) (lf 1117004871196311624))) (node (node (node (lf 1630343) (lf 5903624711100845686792) (lf 1630343) (lf 1630343)) (node (lf 12148170899) (lf 118760007991358) (lf 12148170899) (lf 12148170899)) (lf 15369789603) (lf 1035933476740448320)) (node (node (lf 1812127763) (lf 972881982243979272) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 1071967769371410506) (lf 15235375299) (lf 15235375299)) (lf 140203773485263) (lf 128656283091016)) (node (node (lf 14966841503) (lf 909804097522712588) (lf 14966841503) (lf 14966841503)) (lf 99739700883462732043010058) (lf 3326223) (lf 16644735156)) (node (node (lf 58827831894059) (lf 118759605141536) (lf 58827831894059) (lf 58827831894059)) (lf 14295802005) (lf 3506559) (lf 16644866260))) (node (node (node (lf 1663115) (lf 7231799291609604079624) (lf 1663115) (lf 1663115)) (node (lf 1531963) (lf 111063023288394) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 16644866183)) (node (node (lf 810733704834072708) (lf 972888579313844232) (lf 810733704834072708) (lf 810733704834072708)) (lf 8412670172896167502018) (lf 132507124760752) (lf 17047388286)) (node (node (lf 1008911880453062800) (lf 891794097059708948) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 114912724082885) (lf 3326247) (lf 16644735030)) (node (node (lf 26941055131661) (lf 7010555471708161441828) (lf 26941055131661) (lf 26941055131661)) (lf 190221619118106) (lf 1106006) (lf 1144040757645852758))))) (node (node (node (node (node (lf 548875) (lf 8855446081551400173658) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 891802893152731172) (lf 97318390243469) (lf 97318390243469)) (lf 1794261) (lf 15033491552)) (node (node (lf 81000834017446539126980612) (lf 675614717875765256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102816351084699) (lf 130856380727406) (lf 102816351084699) (lf 102816351084699)) (lf 127008828350631) (lf 136355146457194)) (node (node (lf 10256632915856606773254) (lf 999917873659625480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1630279) (lf 1859795) (lf 2031702)) (node (node (lf 11476983971) (lf 999880488116797460) (lf 11476983971) (lf 11476983971)) (lf 13758931085) (lf 3309867) (lf 1080990361923141686))) (node (node (node (lf 1597587) (lf 1117024664419172454) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 891803992664358950) (lf 11745452199) (lf 11745452199)) (lf 140202833862863) (lf 837764098019508268)) (node (node (lf 1302663) (lf 828753600028393480) (lf 1302663) (lf 1302663)) (node (lf 864796144299262110) (lf 999917877283504190) (lf 864796144299262110) (lf 864796144299262110)) (lf 61030076604459) (lf 15033860192)) (node (node (lf 8043618172539877081226) (lf 7010483400919983849484) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1646665) (lf 210015244501054) (lf 16644882534)) (node (node (lf 30239724199971) (lf 7453376400973216923670) (lf 30239724199971) (lf 30239724199971)) (lf 16040714439) (lf 3473755) (lf 1144030866470584384))) (node (node (node (lf 11074183301) (lf 5903588682303826657288) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 972888581595545642) (lf 11879686289) (lf 11879686289)) (lf 123710025179345) (lf 9328836662)) (node (node (lf 9731940489) (lf 7674638242969750470664) (lf 9731940489) (lf 9731940489)) (node (lf 106115221553312) (lf 909835983359918150) (lf 106115221553312) (lf 106115221553312)) (lf 62129856897071) (lf 109964048269376)) (node (node (lf 4228112407) (lf 7453340366678639755276) (lf 4228112407) (lf 4228112407)) (lf 114912455598217) (lf 3293449) (lf 1116998272247398444)) (node (node (lf 12416589961) (lf 7010555466210603302938) (lf 12416589961) (lf 12416589961)) (lf 8855446076609906933904) (lf 3457393) (lf 136354744303688))) (node (node (node (lf 13490004101) (lf 7674512142180183867400) (lf 13490004101) (lf 13490004101)) (node (lf 99517816152213) (lf 936856486981271620) (lf 99517816152213) (lf 99517816152213)) (lf 15772442787) (lf 1144024265575612488)) (node (node (lf 10403111059) (lf 7674728314962298044424) (lf 10403111059) (lf 10403111059)) (lf 125907571876035) (lf 9372026984762365821102) (lf 13690912844)) (node (node (lf 10625756950164884652048) (lf 7305604288900155785236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 129206509461699) (lf 3277079) (lf 116560715268150)) (node (node (lf 102815948431523) (lf 882793494874718240) (lf 102815948431523) (lf 102815948431523)) (lf 136904298930377) (lf 10470121500) (lf 125358956036182)))) (node (node (node (node (lf 1106053) (lf 9372026973210245202010) (lf 1106053) (lf 1106053)) (node (lf 95119165653132) (lf 7453250308979743342630) (lf 95119165653132) (lf 95119165653132)) (lf 1843405) (lf 15436177510)) (node (node (lf 7527046280383705464964) (lf 6493947543058389352456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816283967642) (lf 972885284402790462) (lf 102816283967642) (lf 102816283967642)) (lf 135805189808295) (lf 12080873500)) (node (node (lf 10134634630) (lf 1071931485487693832) (lf 10134634630) (lf 10134634630)) (lf 56630687899719) (lf 17114800375) (lf 126458467762266)) (node (node (lf 12148056227) (lf 738672809240461334) (lf 12148056227) (lf 12148056227)) (lf 6375989323) (lf 3350935) (lf 954868686601584698))) (node (node (node (lf 872488965) (lf 1144050660901109872) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 999917875672891430) (lf 16040452263) (lf 16040452263)) (lf 1008928926708908190) (lf 1053936880133685292)) (node (node (lf 1695903) (lf 7453232278088559411208) (lf 1695903) (lf 1695903)) (node (lf 1144019871287591070) (lf 1071961172301643838) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 131407411962027) (lf 16107602032)) (node (node (lf 15944730714125) (lf 7010501415318493364236) (lf 15944730714125) (lf 15944730714125)) (lf 57729796874311) (lf 140204243140798) (lf 139653681234026)) (node (node (lf 10847144907794593103878) (lf 891795196571336726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62127843418185) (lf 3408225) (lf 136354744238144))) (node (node (node (lf 73735) (lf 7010393326728413020168) (lf 73735) (lf 73735)) (node (lf 12953460881) (lf 855780693203468336) (lf 12953460881) (lf 12953460881)) (lf 15101272225) (lf 16644137014)) (node (node (lf 10805715081) (lf 936849886690279432) (lf 10805715081) (lf 10805715081)) (node (lf 13624713411) (lf 936857581124190278) (lf 13624713411) (lf 13624713411)) (lf 132507192090831) (lf 139650862661696)) (node (node (lf 12819112095) (lf 882782499758440460) (lf 12819112095) (lf 12819112095)) (lf 936859236700815496) (lf 3244301) (lf 136353670332460)) (node (node (lf 101166211170440) (lf 7305793443383040573466) (lf 101166211170440) (lf 101166211170440)) (lf 14295916691) (lf 3187075) (lf 9371999941716876279880))) (node (node (node (lf 106507) (lf 8781316786604770230280) (lf 106507) (lf 106507)) (node (lf 99517749035156) (lf 909835988728627270) (lf 99517749035156) (lf 99517749035156)) (lf 15369781412) (lf 16644137046)) (node (node (lf 1243008891726479364) (lf 8781532959386884407304) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 125907840344261) (lf 62129856913489) (lf 131955086458956)) (node (node (lf 106113677893777) (lf 7305793440084505690132) (lf 106113677893777) (lf 106113677893777)) (lf 8634058124478226456714) (lf 3277083) (lf 900825483422728246)) (node (node (lf 6862972516324592599178) (lf 8191246169420499304480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 136354006204616) (lf 1105974) (lf 125359358738518)))) (node (node (node (node (lf 1597573) (lf 9371981940512506298464) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 118759605190694) (lf 3288719399) (lf 3288719399)) (lf 1679517) (lf 17046757502)) (node (node (lf 1187979) (lf 7231844327605877866504) (lf 1187979) (lf 1187979)) (node (lf 69823350956091) (lf 7674737351848366751806) (lf 69823350956091) (lf 69823350956091)) (lf 1108012517094375590) (lf 16644276252)) (node (node (lf 85232590831888008332066826) (lf 5903633720499123699724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 127007083520195) (lf 136905775325369) (lf 15302656096)) (node (node (lf 15369347237) (lf 7010555464011580047382) (lf 15369347237) (lf 15369347237)) (lf 14027448523) (lf 3547567) (lf 1117002671233499194))) (node (node (node (lf 4630618117) (lf 108862389141536) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 891813892698193962) (lf 62126769446957) (lf 62126769446957)) (lf 1843297) (lf 14228553867)) (node (node (lf 2214731789) (lf 7010528434717234380808) (lf 2214731789) (lf 2214731789)) (node (lf 175926223028272) (lf 891820485338775620) (lf 175926223028272) (lf 175926223028272)) (lf 130857656139946) (lf 12885426230)) (node (node (lf 10537361557) (lf 7305658327697637818380) (lf 10537361557) (lf 10537361557)) (lf 44535120437257) (lf 3260675) (lf 837755296490635292)) (node (node (lf 11879637157) (lf 999917874599149590) (lf 11879637157) (lf 11879637157)) (lf 132506252353743) (lf 3228009) (lf 1144050657679884352))) (node (node (node (lf 1122439) (lf 972854494452875272) (lf 1122439) (lf 1122439)) (node (lf 8855301943827497320592) (lf 882809992917844030) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15504023779) (lf 1035930178205564986)) (node (node (lf 14027071633) (lf 1071957875511640072) (lf 14027071633) (lf 14027071633)) (node (lf 14161600707) (lf 972891882277961802) (lf 14161600707) (lf 14161600707)) (lf 140203907735727) (lf 119860189937736)) (node (node (lf 14966579355) (lf 8191246158425383026700) (lf 14966579355) (lf 14966579355)) (lf 1663051) (lf 3244303) (lf 1144050656337707052)) (node (node (lf 32438747504683) (lf 7305649331493499338784) (lf 32438747504683) (lf 32438747504683)) (lf 14564368581) (lf 3383707) (lf 8855473095452583051340))) (node (node (node (lf 1155211) (lf 6493929528659879837704) (lf 1155211) (lf 1155211)) (node (lf 136902151184565) (lf 108864000032838) (lf 136902151184565) (lf 136902151184565)) (lf 1892455) (lf 1144034161448697946)) (node (node (lf 99516339626117) (lf 8191246156226359771144) (lf 99516339626117) (lf 99516339626117)) (lf 125908377247941) (lf 16175186128) (lf 15436775526)) (node (node (lf 1008911880453079196) (lf 7674737328758622568468) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 44535388921925) (lf 3277089) (lf 918844280247222326)) (node (node (lf 8633913991695749628042) (lf 999887085186564128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 52232909840411) (lf 12886007872) (lf 131956697071702)))) (node (node (node (node (lf 1204363) (lf 136355147186282) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 7305793449980110340134) (lf 11879702699) (lf 11879702699)) (lf 69825498701911) (lf 1008892087498440732)) (node (node (lf 1695889) (lf 6125057697579801018376) (lf 1695889) (lf 1695889)) (node (lf 106115691405471) (lf 909831585313407038) (lf 106115691405471) (lf 106115691405471)) (lf 1621357445551800392) (lf 13691682892)) (node (node (lf 120409073901723) (lf 828747003226963980) (lf 120409073901723) (lf 120409073901723)) (lf 8486430125394151096454) (lf 136905708208312) (lf 15705342058)) (node (node (lf 125906229502117) (lf 855766399552307222) (lf 125906229502117) (lf 125906229502117)) (lf 13893198023) (lf 3162443) (lf 1144039662160953402))) (node (node (node (lf 13221568645) (lf 122059347443786) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 855777394668585002) (lf 12953460911) (lf 12953460911)) (lf 1585320401457250336) (lf 102263909990454)) (node (node (lf 3288473609) (lf 7010555456314998652936) (lf 3288473609) (lf 3288473609)) (node (lf 106115624272048) (lf 999917877686157380) (lf 106115624272048) (lf 106115624272048)) (lf 1957999) (lf 105565599039546)) (node (node (lf 2214846491) (lf 972874285930905612) (lf 2214846491) (lf 2214846491)) (lf 119310502125765) (lf 3178761) (lf 9371783744745506291740)) (node (node (lf 11879637129) (lf 7010483408616565243930) (lf 11879637129) (lf 11879637129)) (lf 8855446076609906966728) (lf 3441003) (lf 9371864833728054919240))) (node (node (node (lf 1122313) (lf 6124985639985762959368) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 999903583229689918) (lf 12550824099) (lf 12550824099)) (lf 15772475619) (lf 1053947875249963072)) (node (node (lf 10134659219) (lf 8191210127429340741640) (lf 10134659219) (lf 10134659219)) (node (lf 8338874188302428700867) (lf 999917878491463760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203773452495) (lf 131954818023496)) (node (node (lf 8191210140627843104918) (lf 999876090070286348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 99740291179273090748661770) (lf 3195157) (lf 128658162745450)) (node (node (lf 58827831861283) (lf 999900283084193824) (lf 58827831861283) (lf 58827831861283)) (lf 972894631594852500) (lf 3539327) (lf 136354878619750))) (node (node (node (lf 42333143932933) (lf 7305586267904576503816) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638576050203) (lf 118761215950928) (lf 34638576050203) (lf 34638576050203)) (lf 61029808136231) (lf 1053968765970890854)) (node (node (lf 954848892909928580) (lf 8191264170624869285896) (lf 954848892909928580) (lf 954848892909928580)) (lf 7822338331541218279556) (lf 16174940336) (lf 14630469718)) (node (node (lf 2617548835) (lf 909808495569223700) (lf 2617548835) (lf 2617548835)) (lf 14027432139) (lf 3162411) (lf 139652204838966)) (node (node (lf 24741897609229) (lf 972874287541518372) (lf 24741897609229) (lf 24741897609229)) (lf 14967070923) (lf 704523) (lf 1144046255204073558))))))
set_option maxRecDepth 524288 in
private def p16096 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ec11480b2963b014458e45838b0607825b9c18103c1054e025802a81cf054c073810c96e3169c2d684c309512dbe065808e96db126c1878ace8b6316c42ee4b6b84f61482082c19504d50406082801302010c1611482ae85fb0bf400b830496d30b3c17f4b678a3214042374b658a1211ca5b1c259051d2d860cf826e85a3141c237846d00960b4417f4b5f88b212d25aec2f108d92d6e22e802a96b30944163424d88ba116c015423d847a09325abc19b04d5168e22c846e8b3b168c2d3459b830a07c229cc245057d0e6e1cd83bd01650016029859d0b3614e42ab8005035d2d56022808c82f3035c0bc459985960ccc2cc4b5388be12d22ccc3110b32018a495cb53113602d44954b53817a02dc429457380720232041c0830ae6059a5a0c14704e6041a233c4671681120e24184890a19088e111825696a30b6416b850c969f172417f431f87320c7a5a6c40f01192d2e280851a96930d0c035438b8a7e0e2c2a945718ac615c25a3c45908d92d1626684b8964b01645924b3786ea02120bcc44b02f12cbe111815d0e792be60ae8af8965303fc08280e304d52c9e27484e708be12ea590c4cf016515ce2a6857295f308c457c43a5874a0c8a2e9c459097515862b0854e8b272cdc0b3456786f202122a8c593056d0036084856700190696166832482cb0e9c166831e827f0ee427f40e9804a03a413681a4822b037409f854b0aa215b429b811502ca09f415982a68ba3035c0ba45cf964201822e6c54300c10ae62ca82b88b97103c0bc45c985a60b4428640ef81de01822e1c5b10875170606b83c08b770c9c1f840c9808203222dccb2f062106b602981ac8b6f050459345b580de174a2b4c1411651078e0a0856882fb08640f14047808e05f2031c04f00c504560388114810f01bc043411780e2045a08cc07102310c4602a8310810701bc041435f80ea0d7a189c055062504260288108820f0144083435d80ea0d72042c06f0109022603780888b6717342da45358b9614d22cfc5cb0b6d15862e585608aa7173c2a945978b9e167a2cac5970b2916c62d985b08b5316cc2d445ad8b9217022d1c5c90b45163e2c785ba8b57163c2d645778b5616e229bc5c30aed14ce2e88532801b14dc00645358a6a0032299c53300192d0e2888590962701ec589436b80fa0daa049c0770125023e03b808e86db01f41b6437180fa0dc20dac05b036907de03d81f683df01ec0f741f180f607c20f9c07b03e5175e03d85d683eb01ec0fa431f80ba0c7a035c05700d5023603b808c811701dc045409180ee0242086c0590219048e03c8122824301e4090412580f20492190c05d06410c8e02e832295ff144428c4ae785aa2bfa09cc05b15cd032609c80c896831194015410f80b2043a2c4c0bf0b1103260648077011a103c0ba4061809e018259fc50109750c9602e8324967b2c1c2194b3b899a14c22d0c58f0b4115b62e7856c9653036c0834303804e0c0a592c14d0165156611584ea835f014c0d740958ab2025239ec0d9073602ca39bc73705361cf2591c241016516662cc853e86df01f41b7424d849a02ca58ec095165204221b9c07d06e5171e1cd8434800309cc000457b8af60dca2c1c5430b0515ee00e80b28abb157404a4569809e04222a9c553012906b658e81ae8013013c01980608007013c2e34001809e00042d5857b035a00240018b228003013c2a385690001161e0068095164a14ca2afc5ab0b0d042e06f810a8aab155404a40ef8abe03ba2e9c04f016a020c03185430a9d0fee20d83fa83c301cc0f045a58bb216362e9858c8af301dc06582070af1162e2e985a48ab7156c04a453d856e14f42c54b39883e149a2afc55f0ba21502598c0c71661042e02c8159021515fe2e7857e966f15d42a1c5cb0a8516260298588966b035c229817a966702bc1584b2d80762c122c4c03100c115362e8854c8473162411c45798086022a0f1c07300a6060459681e30af216062e88580966301dc01c808a8aaf155c04a459b8b96166a597c57b0b561672596c181035d00060308001020d2cae03e8397016515962e58564965315942e585568ac7173c2b14b2780a200cc05e85c780c202542e3853e8adf170c2b745998b9e1662592c5d10aa915c62b881669647041c0308b218ac6173c29f4b1b80f62c6a29cc5390af52c7e2ec85bd8ba616f258ec57b012a14e42ad4b1b845207ca2c4c0950b12171e2e785528a77027415842ab8a76171a093c079024d0aa615580ad05512c66269852c962f09ec28d459187ca146229ec53d0b210956287852c8487095412180b2962b009401384689627089c0f84b118a020f261f18518877f0efc04f83c8961f004c01382fe961b0a2c147807b030a08a40f84af185aa2bc2585c27504d52c26481832f11e92c1e04f80af02e90c7602e831c960b015c067806a8acf170c2b34b0384b209aa580c0a5015600aa57fc05d073e0c7257ec05d0a3214441924afb89ee13fc1128af9875202ca28fc5110a3d05f6134810482ef05f404d817695ef0f9c2904af58a1e1472579c22509d12bc603e839f06d52bbe0cd8474886301f41678aee885b10c4057842c95df0df41cb836a8baf061c0f743fd86b20ff22eac5d70ba92bb61e683cf00552bae14a828095d32ab454d847f14392b9e0c3822703691f4e1d783b30fa5) (q (ReplayFast.packedGroup 6 0x23d4474832b1211040e33c8847064e017402b801d001e040c24c844711ee24341958a7511d521761ed85f28933040c42380570932217448684410cf121761938057003a003c197832b14ea239a24cc103108e0c9c02e8057003a003c4798499066a29d447244998206015c02e88f8820719e4423849913ca040c1f1861282070cb419c833705c20174081844715a9040e02e80590032003c42e8acd1352112408180ff13d609a409480bd02822e7450149e5908e19e424c844113c9281619d8ab693cb0c9c00e800f140a2ad41988a751576114c4f24ab580ba00740078ab514eb0f6c5d24a0580ba016400c800f017a2ea455a8a75135a0f6c0a0810301fe09a40948b9d14092ea6193833317520f6c5614ba995862e9e00e800f174b17cc17f4b9d8b260022465c8d50656232a4c2cab306722b4a33cc4990cf125ce565833b15a5211e02e8057108e218c4b9897712f70cec4be4973908e126402e897b12f2111c33cc5af0cf1211e19380ab0132211c198832d066626144c18973130e111c33e484780ae21ac19388470b5e0fc4434484780ae21a42238b9d10cd126619380ab0132015c21b85bb093216bc423886710d20f0420983e8908f10dc2d78499064e017402b884707e223d2306c4bf00ba016c23c84950c19243e19588e691df243c19588ee908f12644234a6788ae11ba423c327108e270605580990782104c2f9c019001e17ca423c5bb00ae240c02b85bb064e16bc42388e70656241224cc4990b760c9c055809900ba27045d2833914ce2acc33e8aca94cf16bc5334ba5864e01742d78ad314cf0f641f949c1864e16bc196833313820fc456049c1866612642dd83270b5e02ac04c88470cfa2b8224cc5bb064e02ac04c8499065a0ccc4c189730cfb0e041e044998b760c9c2d780ab013201744bb897d07820ce44bc896f064e19f417b83f2892b1264280849482f7029c04c817a924729cc1998a849113222419c832d14ed2226532833314d52176538832d14cd03c609880f090b7216c4e0812f1251216e098812b124516ee42d833b0b760c9c2d7805d07e22b4a42dc05d0b76015c47a83270b5e0fc22ddc5af0b75211e1ed83f28b77015c19783310b762422420c56110ba2104096885a8ac31584423812f11111586098812b108903c6042856101e12e8e02e8057119a0cbc46a4b9d80ba015c436832f10c52a2602e805900ae221c197887e8b5f17ac28d8511173a18342d7805b151228625d0c05d17420cc419b896e9743017402b8863065221820d5c0090a7e06ac2a94b9d8156029c5ce4b9f80ae241a544c47d15112e762878432972f09ec0bd45f3882e03fa2f7c279020516be02e8a74887f2e5c05580a70c0e185c2f585ef173a146c28285fd086610fc1498b9a887f181c053809914be0a742f9828b058204440b08175087e046c2d786030b160fea5cec5ef0c0e2e5c30b85f705362e6e29385c38b8617725ccc2b70b2a177a5cbc6490bd709e42f54b9588260f025c6cb8d06012e4e30685f9061e17f25b2c19f16ca09aa5c6c05d00b62dd622b849696e3085c0d64b6982fe2cfe10e81ae963300e4063806a94f3117c25e4a6d859e0daa2d6c2dd0a1912b61d184ad05ba0db22d3c5ad0b4d272e2878518938b053c5ba496b96e219da46bc45708d920d6237846d00962da233dc25d01ea09ba33bc41d07f119c617382f500550c0e00983028cdb29b446b832d14f1192e32583f48cd701dc03d819f041d192e03b807b048a18760ca820a885f065413843f58bea10bc30e85e90822179c5a28411014a028403c864b07ea044c335851d0a1e188c21a89cb0ce2076c33684230d1119c603d8079138919ae00f801107c603fc2278b8c8c971014302462380fa01ec59f461d885e10445a286310c42103c03b80790cd2020420286230ce910be2178b450c3a104c20386750c62192c20a86208c9719a403b80790102188e089891e8c3b10bc33546018a262c62217c601168a10bc30e840b0c92192a30ecb450c3a188c324c50f0a35188e5a280a50146028415884330c45191e288851a8c47297c14e8618885f18745a280a50146028403c8647085e192428782b10c96272c52f829d12d6044c311464b8c9619c420f86768c97106c211867a8c932d1428d4647968a146c322c0a5014201f403c85030a1e10cc201461d9726187432484070c891876323861d082a1912323c1130c960fd405280a100f210bc323841b10692e4e20686448bab17542924b9184a213fa4b4c4cb09f1258e0cd846e922325a44b1812d12212e3e0cb820a849701dc03d824b04192d1613d861493fb07fc0fd893c925f24bc0fe89fc941f0d641fc499583b60d6451e899504e6283a4dfc29d0cc525ae33b829d0c9116661c68598924f01f403d8b449243065410749139242244c4b5812f124d248649089be971b01dc03c89bd123e04c44b14b8b83860b1a4b2c01f01420432490c96502622482489c12b025a244a5c4c045011d06260c4818b0a192e1e286818b051d156e03982150ab52e1606c83c4970701d41c78552928f02e4061884686ef0ddc1bc8946850b05541428120970303540a880b296ff29a419b8a7e96fb0e9c1914b7b843e080c5bcc18503dd00f601e806a96ef2dd40598079051d2cde24681b482f302d4017817908960f040948b3696eb) (ReplayFast.packedGroup 6 0xdd41be838314fa250c1c682cb06be021c03984a503f207c451c40098a7e158c2a080c300620004193805b00b201342f08103003227744cd8a17071615a40a080db14f60e3416580088207030c02c85e10a7e158c2a08001066200c402d804d13b6266450a85690282036c08483090616002600485328033030c02c83270a8215340008331006202ac04c844d07820dd41c181030032106421f86128207262404289188033030c2f0853f0ac6000406d801913be03be0a483e10211006606180db0a7e158c2a080310002016c02681e30ad2050418483e1061614cc50c8009834e154a000c05d020600244448019020601740048001064e02ac04c8a77067629c4229867c8033040c02e892300130004081805d003200245298009087200040618103028e017419380ab013203bc10d4147828e0c9c02e897312aa0e2c05f80ab014e026402e805b009a28941428ac5042e162415d853f0a8215340bc817b15a10e2e00e800f06fa10c420382fe82f705245c1414780ba01644d54009864e030c081800107260022060c149020d002600c80a9014e026402e805b009a002406d85e1028e0aec0bd8173089204a4060833b144629445668217017e16240a4853f0ac615b42a9810908420a9c08b860302362742060c05d00b601345138acf14aa2b5410b80c10b1205241c541478012017402d856b144e2b3c52a8a9d042e03040a3456b80ba016c19d8a2314a22a5c10b80bf028d002602e8059001110e6000810300ba0c9c4c280f1072702ac053809908a60af61c98174850b02fc02e805b00b226ac5128a99042e051a078c96f066e0ce4567401980ba0c9c055809901e2006410dc97308a20f02090c1c108dd006615e801881e30af40538099082e172a077c9730706261200cc44f02f50006000805d106d00264d4833b135d0006004808b02060cec00080c3017a00c42b58018811710dc21c401980ba01644d74009800203c408180c300b201744d480db017a00c4077400181e2040c06180bd014e026402e805b00b200640078129026204ac2c98a231352254c4e88141011604840fc827d000215e41028a03148600240bf82190b05000600c80a7024209f402c805d1352016c5118a5104361624000853f152e15fc1428b731485164e061812902060cec2c9813100ba256404c800f011a029c00c84090245086e02e8019042e086c10c8a4b050a28ca2c9c12b00ba274a2b5c1410b250e1621c861e822b050405e859281e303c40a0805900ba050c4d681030186110c02c805d017a00c419380ab01320f041ba89af0672268403083830a82246c2a6808481e3040c06180bd00620c9c05580a70132017400c856b07820dd40788385082e10241c0812310b6045419c85ab0a9e02144ac45ab817a00c42e641158152029c02e8059129a26844e7808501b604542a78a8b0aca2d021c2c0ab01320c9c1c283c081e302ac04c83270782040c02e80c300b603c449b8383143e0ce451340f180b2017402d899101b602ac04c83c106ea02f401880f08ad7040c06180bd006215ac2e685748ad710dc08180bd02ce029c094801900ba030c2b5885b080a048a2b5c1290132003c5a64439887216ea042c131010901ce03981810a65021605b80848727105c1e04313803a003c20688f68207040c20685fa8207015c02e88cd00ae017419380a7013223d41f885af020623cc53a8b971131040e02e805711ea0fac05580991729030e19380ab0132017402b810310d215ac2d5886713020f0406185f310c5030e19380ab01320f1c02d805900ae0e4c4368861115621f447689eb02920f8444b80c3118213d430688ee818711f410b80c3000a0c4c003800b16e121b619380ab01320f0402b832b0be621b24c0c56b0b56017402b8983130223924c1c90f11da0ca4482498191e60cd447c48678b5615ac4348019001e1134206841101fe219a4bdc05900ae21f41948882921f0cbc487486780ae2e8443345ef90fa0cac44345ab90d226042268981064e17bc19c85ab10d201744be80ab013225ea4c0c5ef06720cdc2d5805d159d164e2c980608bdf16ac2b5805d0bde25be5028ab08bdf01742b585ab10d225bc19380ab013217bc4bdc3c10be70f642f945ef80ba15ac2d58a6510d225bc00c800f0c260f8c2f745ab820615ac19683330b5621761f085fc8b5701644d2456b90d215ac193801d001e0f5e1eb82fe8ad721a442e85ab0ad625ec1998381130525ee02b838110cd16ae2b5805706620cbc436456b80ba015c2b585ab12ee25ec43145ab90d20c9c2d54979898a25c614d85248ad721a4226856a8b570f6c5d3456b864e02ac04c867c884b15ac2d5842490d30c9c00e8019001e25c42078411081a0bfc07f886892e3260419380ab01320f041c089c110d3017402b886912f20cb44b849c1864e27044c0c10300ba26044f289eb108e2b2c4f68a758872181a4f5c0a7013204ec0ba49e58032003c208840d01fd260602e89e512f20cc44c049e580ae21a2473c33114fd211e02e8057156a27aa33cc32d06662b02081c327108e19e408188e714ea0cc419689e5157e110c55c4ab586660cc45704a758206239c02e89730cf2040c221805d15a1051e0a3800091cf040c473805d00ae27ae584890893cb007400783dd11ef103c17f48e78cf2040c2218b9e8933))) (q (ReplayFast.packedGroup 6 0x1712184c23717310b6e03e857a822304dc35482db0eb604dc12c827710ce09b4088811b01f204cc16082930e1a1c8c2a785270bb2162c1fd87d885b7102c09b84170eb610b438682db0ec6153c3ac875f06b21f3c41f856d0ec10b6e09b875b0816105c21687a50e1a0964391854f0dd61c7c1ac85230cee20fc2d4837105b60b742ee850d061214443c047a58f5a1ec43d287a906b2153c41f852306de2bc41b883a305ba040c3d548ab81f209b244ec2790a391fae20e841f0fd5225e58c81cc9113107420f86fe910b2e1c2f948838b4e12a23adc87d026e10543ad487d84f2192243cc4ff03860d3a433c25904ee219a41bc5030a3504de09b84150d41061605783c0826f09640c28137106d21c613b864890db0e841b74471833611c2434c39706dd219e586826a834703dc0d1826e90c309dc270485d8a22235c533851b0096115c17f82cd0372125a42bc5050a350c161478305051513ce11b84f2908f087c14445f987420db20f5c01500520bfa0c6c0010bf1006e00d818d03d602ca0c2c5f3030a0a3a41bc19b04dd12ae26084aa8923125c24881b309cd1fd6145828d00f609823f8c07900f60a32130c25f04c200aa3f7c2a105811b9e38283590dcd0ade11b82b68fcf087c0f847cf86b225aa3e5c1b90a351f2624b84930cfb0e9c18e46798376125230fc45708e116fe16783708ae704cc091443d82c610f22b3c3970acd15b62b985bf082615b22a7c41d0a9d183614d8b388c07107c29145fb884610743fa45f3851e0a2c11481f08bdf141414545bf880e15ca2ddc45d032211ba0c9c45d032611ba2d9cae7092912062df85b3090115ce2b985bb0eb51796264857f163e14922f0c505092d175e15782888a4715fc58f84c90a45173e21187ee8b9b07c4144456d8ada0dba2e5c5050a1212422ddc5350ada0dca2dac41f0a4515ce204857285f311d423782f916b5167e12882be8aaf167c2ab45ad8242146a2d5c22b0511094e1298b228b2f143c29545738ae61d6a2c9c0430125162616d85ac8b0712540db84fc8ae714d42b9457f899212a22bcc3b909ed089e11381f08ae70db42b6c3970ad70e8c27b4569813208422b3c53506d911261cb84488acb0e5c1b642b98572177a2afc1630e2d156e05782ae8a9f107c3f34541804a049a29ac2dd0a69089e10f8226830b062c0c24535859e11b2299c3a309cd145e22b810289f709141eb44e3898a148a270c3eb0a41040e28884908187040c061445388461fc2225cb7f11a111261d184fa887f09141084185830a11ba21cc4c50a4910c60cb84748843065c23743d7832e0842113c22b09f1061e0c3822703ed0eae2d28524872708ac2734083816e020a074c0df01d10e2e4fe892e870b142414541478756051a1c0c333121d0df633c898486bf02ec2b34313805e16d205fc0bf128d0c2e1178b3686130a6c29342bd84b20a2215dc2270bad0a160e384fc8437144458b41e38a12125a0d3c259051505ee066809081ab036406a845482f3126c40e4147866203c2083c1070f9613043e74107898a130c3e4410381562c22061c90901572ad44b94099818e15ca045c463005501ce14782b080e3061c589404d88ca0d8c25a4035830606d200ec4e10162138a00cc1e90411003e03880dd028a161a004c47f167d000602c80010012003c00c83331371006602c80571109003e02c805700120004193800f003221c41c9808a80330c9c1998059009a0e4c4c6400f80e60024000800f065a0cc4199801900b200741c089a4803b01644da4019864e0ccc1988059015602641e089b4801f01cc0048001064e02ac04c801d001e00641e083d700690066061800900b2015c00c8843026201cc0008417070a220c1c085ee8033015c00480590002022c02b8059064e00642f74073889a016402b800900e6022e544888280e70004004804d80b20cc419989b4806b01644bd832d0662268a004c00102060cb4198833300122af401a83270726000401a83270116030c081800106660cb40188009006a036c1938437088e279c05e80730099040e01a8001064e040c045c08b07e1040e00480350002015c4c185fd088e0f84475832b1219002601a8327001210dc1f88009086e0004045c85d0b5d002601a800900020c9c00e800f0c0e184c28b83e3171a2e4a043c4cb092902160f0855f0ab501360a080db009a15942ba81670262253a039c0bd0032173c026c0ef158500d600088470002013401a885d088600041998ae2809b000442e85af0c2500d60008035061617f201ac057018601cc44e805b1162000419380ab013201340428909065623a41c5801911fa215c165803502620dd42f284110781021602b889d00020c9c4818329011623a4189860680e700044238001064e01cc02b844b10ba241a039c0ab014e026415e400980ae00240398ba3119d01ce02b80090002232c1c08072806b00d403780db0282021405b854f0a96159429a8553034e041a039c327015602641e0805700b2002443c80010bfa23441f0844711a50066055809907060c4c1e0400980020c9c055809900ba0cc41998009016a02f444489231502250c4f0838308a60f02004c0c30062018400083330662030c0188327015602a404c805d00b60164026801b0a7e15042cb854d1112248c50d899d1502002422980db0782) (q (ReplayFast.packedGroup 6 0x22fc43d81dd03b6077c05c838d0596051406e8089012a161c1ac856f00fe045a146c6610c9e028c03d802100f21a0c0da828d0c7314a414a847d1151092e051860b0ba602942758021036a092c47d45e98146029427586810d0a193433f84c30536238a1c2c3850c1509ce30585d304e6092c33f452980f601e445c89631125092e23e824a8717115c28884970f96299a1c2c55d0bd908061c2820104ff0e2c324420184fe14a42e9807b04020a5c2f4855d0c7218ce0ed88388bd3231c2f442018ca20804463863284030a542e9868900ee01ec0ed8939146208044fc819b0c7914a613f87f10c7e028c010838b0c92146c32d8511053606d44a686568717025c008838a84ff1fc41068653041a190446385d30cbe18a40ed8097002209fc1c5c1c500d62d9c1a4847484ff197c05280a300f6192428d86630a220a7413f865c841b01dc03d87f1041a0fd21c2c0a300420e140da81bb14cd0e164638631018a19842e986870c9e01ec1c5868308ae0e1424a849712ca196425f8513052a076c346866f1476264c1f08528851b0a3432c48c780ee01ec5c740c5968a03121c5c66107160a543f88658871701dc03d894d038a0e2a44ac2a1048a0fd22f0c0a301420fd4153438b84160e2c31841e38a0a078a1c2c07b00f20a441c285e08afb163c2be4645880a191213fc4eb09922902125c0a3004206d405280a100f601e4451888b118e13a427588950a1201cc454824b052209fc329863f0536196a463c0a3004206d403e88af00f6231c4598479097219fa44ac07d00f612ea139c965014600840da80a500f612942758273112a231c23e864d0d0a0a7432b48c79146129c4594895916e129c4714273814600840da807d11b62204457891f04e6193242ac3db0601092e3f8824a8a730a6c46440c58fe214e41fa40bf80f601e45b140b7814201dc05b884d017e031459a8854816f02e405d80b7118e2cd444a496384fe236247dc8fb08f622b228bc5d300f622e403e88f111f6129c34385170cfd174e03d807d0ba5258610780cb01191c760ca82088e13033c01e424b84960fd21c1c38316a9135e26b84f88e031c04384871c92ab1334047c4f7011e13e24a7ca1b133a09cc53048eb84ea167a433c0e30055095615082be82bb0ea4475415782ae0572028c04f00a2015443f408f8b2e2cbc12a40398072023a140c29d050104be22f88668257253c097812a92a7132c5a9494f826204aa4a6ca5908fa284a002c47d0009251e05a80629287007427283a90a5d24fe11581f6924b0e64191453d95d60a5429e447f923e28ac563847f15b9247e48f8a2108f228b248fc47d08f62b2248ac91512da04b44b3412b924a04ac48f412f825e26f249dc269058d1cf611884e68d33116410f873c8b4306240f7449f92c2261c1f0897c873f09dc2904311813602bc1e1400b873e0b54192400788f62da42be858f093d00160028311000e002c0d645818d9e1c740b186988abb09e40cd855590ae09aa2a6c49506820742224c449099e12d21aec04b0f9d0226165838d00aa01d40a2855d0aaa16842c0854d06ba07840898088872712c41c9493788b212da499c4cd09f117f650b827314b905fe2fe85ae80130e540bf8008925f12c41b64617865a2af22fec617083e17f20d5c2f111ad014e02981aa8b7302f45ce400988fe16e4004410982820422491c249032a074a48cc049161e03fa487c19714cd23de01d806a91df012417f48eb844a2e02151c2a5054602ca469c45712c5149e20e85269113027404f84e6907f02b405784e6893322240cd846f0a1209bc07c8417107d0df61be849891972b8c5688333120d03b612084d509f9031e281850501d9023e063808e9183116c176846c916311d4237845b05fd222620a875c8917122c28646b5852e1ad23adc75b0f6d221e22e846e90cf132c25b483f907e116c23745b3857616ca2a0c54103dd0e2e1c58a31127208044fc47cf80fa1f3a0aec15d051507ee0fd8a35127e07fc4ff41fb90ce07ec100893a90cf24cc0fe89fa907f11bc23a850903460bfa10fc21f044a12da404cb7b096d1fb610f81ee830b026c0c2435f809611b201bc03706bd1f6612c826c824f055409347cf859e00aa3d6c2cf08920daa084c0db021117ee2fd87ed083e20222b6c09b0ad91eae11884ea8f4b1e943ab475b8f420a543c5471789fe1d6c27c46778cee1c5a3b2c2970ec91ea616687608f4b20b40ed87a08f1f0cbc19d88cc8f0311bc284826a8ee312ec26881ee8edb11bc284845b08ba09bc3b1c0f300551d8612d825d00551d7e04e809f09d51d6e1ce83c08eb3221c1f088f88e3f08bc0da47178f260a743ba47158cf609bc12d802a8bbb25c42ee85248e171a9421186a2856b297452482b513b91b1614a86c48e03222438584230e011c2638a841b0e111c3628a850c8dd71e3c14e87708cef0a6c2eec2970ed914a614b82810b4a14a2071c0e301ca14322eac29d14bd05b62088110826705b409983048b8b027404d82ae8b530b3419042db87460b6a2d3c1d1007a072a2cec27516b1162e09b826a8af709dc16042b985360ae44b8456d813e10d21fec5a707f9090e12182c681171184045452382360a2a088c415022104de0c781990055044608881370fb9021610a808486f716741bd4111822204dc38b43fb8baa) (ReplayFast.packedGroup 6 0xa5414e87a28a7315643d582888a53067c38a451781c2048a27dc0410119135e5a8832084c7146c131850c892316040bb89dc891717ec40d41798f8e05e441044878b46012c5a3448581ee0b2a240c24109ad11fe2688b2088f7091c0e6447788361ffa223c7e9083e201220cc8070fd6203a1fcc4810afd0fde0ed830f146d0f5e10f833711e90dee1ac837b141d0e3612e80f316c10a060ed828083c307a425d414b829615043ec80e10ae5075e0eb81e105360a7435f438b80762d221c2c22509ea095a192c01d09d20e8c25d42cb84b209ba148c45908e50a36258893e844308840da427f86e610241b6427d890e123c2864273890a122a125c4f5078d08e60c481f6846b0e9c19241538b92054a0d7c47d035d087e10f88e906622ae210fc329065a240a10ac2490e3904ae0958910841b1e143d882950f3d08061008773053a1e42100c29b052e1da20f0c1d70d8a1b3a0efc03503a5075e0eb86bc83bb19dc3ad411f823e069a0ecc28f02aa0a220ebc6b50d6d06f619980c4835b034c47b416d85361d9208cc77f0f3a0a543d34117843e134427c410d86620ca447640fd866a2b2a078c83505f902de4e58927099a25542cb84f70832111c2d7409784a2074a04ac2370a7901ce03b807b1241017e203801f0022102c07f4051817e0fd2007c00f0c29013e1ac888307f1003e00780a500460c9400780a500460c7406e8b430c6d003e00785ed017e028c0508021036a01fc153804f0cb2194c32b82790c92196c05b894c809f17b403f800f00a2017c027866100e6197203fc0bf0c95013e00785ed00a2017c159804f0c2a01ce05180a1017e0a9c01081b5014a01f403d807904f219240e78097032a025428d86230c8a10d4275847f00e62ba41fb807f0c55013e05180a10bda02fc15982a7001e00840da805100be1a0c3268279052a073c02781950c5a076c33f86230a35003e2f6800f01bb09e43234097812e26fc3204097816e0a54328404f80ee01ec04b400f88ee17b405f805100ee01ec32c864f001e12542e5804f07ea18c42f08661052a037434381db012f025c49c40dd80fa01ec53c4097805e02d403e807b147a166451d404f80ee01ec0ca8105037a082a007c0510bda02fc03b807b124225943278659009e028c04b807d00ee01ec03c83f50c621784330829501ba1a2c12b8237138e28c4525893d149a265c0ec81d7071a0b2c05a802f001d037625f807b025e134c343868d03b60a042d28970818b00bc25189470173163c2a440b7852e0a6c31f4095939a11f44e14089866603c2042c44d09fd01fe32a81db0ce501ce039847b08f22832039ca4508fa2842028c60b00a201fc03981c314cd01ce22b8421011201cc0428a67036e02e2039c4570ba6029405180a100f601e43f882a100e6141412884908113115c044842107e9022622b80a301420a9c21080858146025c12b8a670c0207041c5864f0cc214e4346407f80a2182c2e980a300ee01ec01081b500fe021404480b70bc2031404a81c101ba078407e810d03fe189431386390c510436450847d113d03f645c847d114503762f0807b0cae193432e867f0c5a076c14a88b6818b021405b85e10c16014403f85d3014a028c275824b04e6145a05bc60b00a2022403f807b00f202dc14682910a0a14242d640b78c16025c051808500a202242e9816d017e01fc01081b50142007c00882af012a070407e81730c1e01dc03d807903c2031423e88b9114202dc43140c580ee01ec03c88a3113e217c05bc1ff0ac2186a04ac60b00a201fc0518021036a192434188a708fa2332044c60b00a2021403f807b00f203141fa8895022e0a3a042c60b00a201fc2e980a50146028403b807b00f213ec21082490a121404272828f054e14b412585e90cb901fe03b807b00f201fc27d8421038e1424280828f012901fe0518021036a070c0e3807f0aba02fc32786590d0617841fa80890cc101fe03f846f0a12140404280958a36028c05082a7004206d432786610cb21a0c044c2951299021605180a100f601e41488095055d01fe03d807907ea0a3c42b863a80a3182c05180a100f601e403f8201017e014404282a100e6141458b863a810b080405f80a301420abc13f863a80db216c48a40518c1601fc10080bf0c76182c463807f011208040ee82a103be09f40518021036a174c050807d00da007c03d80791396043405b80dd0c5a046402888c3118a22d444788a510ee0e3410c8181028a06b2028c0510c16174c03e806d00f601e411a81fd046e021444688bb10ea12740a2838d0aad046603e807700da01ec03c884b10a62144422884d1092210c0c0838d028a2dc206ec077023203740f0c85108fa212208cc8c308fa229206ec051014a028c03e806d00f601e4042847908fa228c457888b10e622cc0fe8215071a051427284ed04710216028807d00f601e447888b9112622b443f8219030207f40a280dd0c5e0784042858506b615bc08c420180ee0f5c2f041df80fe02fc0ee82a10c690776044807f0146028403d8079055e01cc08bc24b0a0a2c5c341408980fe182c46380890bc102e605180a100f601e45ba81e30a2601ca04ac6490c75022605f838b0c7501fe30585d300fa01dc036807b00f2083410083850bc6193c34386610fe2259432c8529052a224445b884f11b6)))) (q (q (ReplayFast.packedGroup 6 0x191c314872b15ea00745438725098a1cba314c3e50aba1f6a294c57f0a51189e468832d14e5157e365855f0e5918760248573004e03fa2afc2770a4209dc28d85050abe175e1ec826c89bf193426f455f8abe21820cfcb65033e0a0e14182708abf09dc29083e30df114b6117852c871b0e343284529803a2a1a0d1c1a30c4d0e360cb81a18cd60e340d042fb8cd623040c9847505f614a22abc6930abe1b2229dc0210a750fe626483f88037008400d453b802a155a289c5d30c51137e5358a7706522a02141c0491651072613a842f01f60a0c12281c9030e137a24bc2df0a06125a1ebc1d90bad07de108820f047607da0e4c105032a072458c806b0c3a02741eb44df832a192c30e427389be000206bc175019e035c13981d081db167c12880ed0c81028605180a089b306640248270826f136c09b8270879f136458143cd8a26063413a8b0b04da14340cc853a831b09d428583cf079a0632330c8690699197e12281d2840f081c5b7465d8696074232dc39d09cd195e17884748ad31454071415f82ee057a229c3410cf108f61248215027206542b44203847a080c0ec44478346066c313441d888e1074229454d8a12096c12e860708d91356128813e85e70bcc1728612856313540cc818f05611356135827101ee184a158c0590c2609b2076c2510b3e0b1c0a782b109aa06cc2a680ec8cab0964581859b0511194e05681f10579052e12d814a857b0a7c15e4651842a06541248139112e08421c0c2ed04b6136a044c0890702239419a88f28c9b1e3c467833314e1192e58c81d28c8b20fc1584643826e0b2a320c2b10b4f02740d985a68c7f027c12b45698ad2073231ec22503a118ee07180fe8c73115c5ba82cd0f9117062e084fe833b16ec0ce802a8c6f027405883c48a53136c2944635899e29b217cc70115050bae23a82eb05f118be12981cc8b9f173c40143cb879614321dac3b5077602ca139c27309f918b622184f689b703ec26d453d889a13da29dc0f50115035606a8527877a13fa26dc0f5005511ee034847a82e305c417744d983322c343ec829d81c203fa141c25904ea0412089c29d0a4e044c1414295829e14ec0ba420b89b2136c059416d82da082c3b7403380660452105c16d0a7a1e320b6c20b052a05b43bd416382c6020441942a3928614b208fc2a3023d163e13d84bc8a4703e43ec42a1839e072c068806a84ab08942c7414b8ab209ba08fc2a104ea052c12a87ef023e093c0ba42a3880a052e15081a70a46096413a82550fde041411f814a8197032c048400180020a8a1e8c00107a1068600081a082bb00040ae42538002094a294c0010a51155e00085568117000404545498002152223fc00108fd18ae0008b2a82a700040a9435d80020d72126c0010499023e000808e8c53000434c462780021db2312c0010f9d184e0008760848700041214137800204da130c00104c1182e00087f485f3000417c4607800219c22fec00116ed08f6000823c873700041cd45f780022be22f5c00115f502ce00080b280570004015458b80022bb2233c1f7127e08a4296427b8002119a0c6c0010b15016600080f70ec50006000861304f606342f586130c9201622f5c61307ce1484309452384b2182a157c4e50a5505fe20a83ec82cf066c2d140018c2617ac00086128153050c0b340a78bfa266a02ec2590a45016e285826c800319240008af700b305fc30340018152029c32482af0bee192402e805b0002190c333829b00b2146c288894d0cc9016602d8059129d185e1788aee850f143414385a085470a8c0ae410d821a241430b8ace828f12d425d822b0b4104360a3810d11f1186e2808b5c8c1f2abc54f84a7147d03f619580fc855b2b04569832915c1028605080bf05590f4e18b85ca87a314341e983d100551836260804e870f0e1c5aa40638eb22432017c063005e00c441845ad874624ba1e3c09b015e0f1a2a0c5ad0a821cfa2e7c5cf1029182e15082888c03050c0a4898c80af015c01d88668bd31f64154417d83fa05f22f1c031017a01822c0c0d9078d15fe2c0857e8bc302f405a8928834306840c9867089271414284849287fb044c1fe4173813e02bc0b945af874629b2105c16d0f31065e0cb824908ea13fc06682108133026410541a188da09340d084748b5b150439b45a582f22a122a0c5410e820a7439c4541852e0a5439d420d827206d411789368403080410643d78a0a142c11c40eb81d604921c9c5fb10210436197810c84970364125438580ae15021c1c0d9070900be017894684bf0e8c1c940e9869606b2066c0cd0705006e12f801a8027004c07441df83be074210bc341035906be10b81ae843f087c1eb8ab289af140428484d68b33107c5cd443d883e18342d8843c82a3054459e43a98752139a2c7c22f03a116360e084f887af0f5c5654587845a04e41444585881e0bf22c0c581104e1324415458189861314412457f905220bc260882c84970e7412544f1897612d411584e887f70fec2784573809221522b7c11b0be508b611681b48a5f09dc13585050a390ff61ac83fc895306dc27c43fd87fa12a20aec15d0a5d0bbe12782c685830bbc23a415d85820afc0ae852c850717642c682828ac301743d44559802a009407f4557804a00a40f582f90601152607b80f30115150606789c48a7b) (q (ReplayFast.packedGroup 6 0x8fc122824f83de1952005c00b059e0d9c1e2834c839309d4581826b04b608fc12281ef04e21414284807f012e015c02d806700d2142c59482f3049e05741528001062a078c20382df05b60722127c27500fe016c04b806704d609c459482450a0a142412d805702e22c0c11f81ef0a36153412784070caa0c94139427d80161982139c42d0afe208c2fd8ae4849f016c13a826b0a0a146c03f809700ce09c459482f3048a142412d805702e22c0c11f81ef00d21534285838b05be0d5c32a88230e5a1fe44098603103905c618b85d4812f09d404b827502e2074a115c42d05f105c613a826b0a0a146c127823f04ea09ac282807f00b605c4115800104e60c642e5422b84ea09ac02d807f0a9a1f7413a823f02e209ac12d825d0a12142c03f805b026e0bcc18b834f0b960b7c32d839d06c62e120f1c5090a0a137429583a1097907261d0852a831300f4035803b04e1047e08f816e82e309ac0e7825b0369047e2af830081ef2a8419b8a8e80b7016c13a811f045609c202dc275023e016c07b8b2d05de01aa08fc05b0822016c08f841507d5047e1cf805b082e05c402d8415023e09d420884d90af61b820b8c05b082e016c208805b082a047c1df87c302df19340b78335066e24220b7c90306722b820a9c415082e0bf208fc05b0822105c2ce825102de1c5a02dc27500b5033e0678189110a0af428b40cf84b217cc329851681571b7c36883b10db1016e320805b08ee093c06782c680b7190402d84130b3a094420680aa80b7016c3208243056605c426c811f0cf609ac58182710b46074c03f825b0ac2184c3e387ed07b608fc12782e903c6030a08fc07f0c8205c40c78153023e1364159805b0b2e11940b485a703920f743ec41c996f212ea0a9c4d900fa0b3c2cb411f836e063c0b884d90486190403f8597004e0b340e4827d04b2047c28a815284fb066c121864100b605c411f824f00fe063c26c8597059a0ba401387c716f610640f1c3110b1d07260f183dd04d905c6159824300b619045a3817104d609c40e981cf00fe142c12d87c701f608fc1278597036a09f4573836706c60f0c0444171831e07240b481c903a2063c0cc805b168e0acc12186410b4e01fc0c6859704fa2b9c1b3836302e20c6a13ec45f05be09f4247848d04b2168425e41c9831e066402d8b470486190412781c900fa2b9c2cb836706c60f0c18dc0890f8d07260c781990566090c02d864100fe06342cb846505be0c6c0e487ed04b2047c386431b88ca0b7c5a984bb091209643f642b3832a197a121c1790c81086e21681f30e022b7a0f9c3df0e320ebc37441c995ce199a0bcc51b0cd6148202dc641081a190402d827107ba016c135864102f2104c0e48b0307ea14240f9852f08e61f1c1be8b91030a0e642b2824283e719141f841798c82016c135825b04e203ec0e48b0307ea165c0bc83db059a0e04174852f098a1f1a0bcc05b056614bc320826b08260efc28484730895016e320805b0826167412880ab960e170202dc64100b60acc0f9819b043605e431489090db616a4055405b8c820acc0cd8199031e086c02d807f0b2e0b3406186da80b719040e482b304360c6c0c7819900b6099c0e8807f031a118c2cb836f04fa0b7a18dc18f0332066c28f824f047e06dc0f8807f031a165c542831b04da0f341ee881f08c22b9c24484a70f8e0ce432641c983921902262c3bf01850ace1f881f38c820acc0f984c48c5318a436d466b8a0a175a1b7c40708260dbc315cb07058d165e309859687bf0eb41d986ee80b7016c1ef45d5837e078a115c1c30e120b1a0b8c3bf02e20f0a026c2fd06020b3c026802708ca12ec11581ef01fe1f62125c3c7049618ac5a944238eee1efc3ca85d50f7e1eec21187b88167082c0d98b5306ce02ca2c7c3c3073a18ac052858e8ccf2df425e46658fa61f8a331ca7311ce2342244c48916f9195619284b6897312dc25c807d04f509de13b82c68c9b2b0455c833b11d1191613b85548897112c3e345d180920c02246c48d16f9159622885d0891319f42448b5086ff0dfc2b24629958224241be8337124a2b822bdc2ff077e157e16680c28a67009c00b80fe89cf2ca413844c184b20b2c2f980490539124e04e80ad02e90c6e282849303c609cc18d84e688c3118424a853305bd08e61cc8580843f0c7410f408d811a027411c423184621912253c8bd1216129c47e416983a208b415f410d817a05a2044c08902190a561638295057d11de01e806b01f609c220cc64d0831086e20983be83e7086c0f98628820f041c36f421b87c60e7a0f9c2770a4221c410d81f288332354540833114ed086e438821b003a11dc13b821b083215ec58383230a361414135826d0e120f6c260447784ee199220cc21b04ee157c191851b0a0a09ac136819907b613045828b8a87ef11dc20c41f38aba1fdc0e4821b04ee198c2bd82bf160e08fc191865503e6101c1fb46638392086c13b86630ccb0f643ec46639636157c203832307ef0fdc34a87330e321b0408987108c97142416f44638a121184231859789b609b21fbc76b0f0e0fdc3a243a5874a2df42cb46418c821bea313c62714d1130633684c109861ca2320c55d0de9076e3cd81db0e9918a62ae86da88331fcc40c8423083111de3f584770831157e0588b32898b1b2c2af872d04ee) (ReplayFast.packedGroup 6 0x12dc1b58423020e0ddc54a40a184b21f6414e830480ef296c530833514ad014602880770a41014605082590fb22c0c0cc819b0002014401d80ff0a6617440708305015e0c7431386da814301dc00082a903ae297203bc07704e209b428585050a12098c02840798b26244c34b4077807601442ae861d00a2004c06e803b0a361414135819901fe009c19086d3089a137a02fc57f14c501461f7803b881a004e0008177002602fc050803b00be17c430486190bea179c0898604807701dc03c81d71226179a009c0010026041428282590076147409d403b87d6004c08281950a0a0134491842f0076047c203851d08260efc0a8403b802610bc082825b09b6065412c804d00020aa41ed80510076101c216870103ae2a8c548833711bd00ee08281950a16013449185090076074a009c013019204bc12c83ce825f04bc000852102770aa452e8677092104be06483ea825b148439040c9825a1484064805704e10326096852100ae0322096c3d904da141428d83f081ef022c52f40c984d6141406480f7023f14241c0847281ef147439040c987b209c2028c6d50d8e1ae436c86e3087a1a4201dc3bf047203242c040138002004c0828195085e0964026892300762ca4141819f002e0104107821103ca091c1f587c103ae0aa4028832109be039420483be80a3092c07b88dc8077004c0828259080e1414000803b0a3a0512026c18916320344108403b80260f642174013828e0fac028814709c2004a015c16d14b9004e01d81990126066c0c78147009a00040bb83f3029e004c09d8613005609b4070811f128227744e4812d0d21047e1f98177023e0c1404d80af030a00f410f411f855204bc190811f035a189a097c12f12a6132c2d9413b804e119407f87d90bd205741b4813a823f047c0e181bb056a029c3b9414f828e1f0c00081770076066c0a38199077e004c1f9811f000206240e181bb0b8a053a071c7d90bd2075c07140138026043a0b5c20114c229641978a5a828f051c0bc803b0332063c2cb841308ca009c2c5800102d60964286851512a6132c20382d50b060614093416b82f20004203814482bb1dc425a41478076063c0cc859708ca009c2c5819b0002051c12c850d02ba062404d8169880e049a0aec407004e049c05683c7026e054428881de82a30fc436d84130435051e0008146829f0fc415a80a70ee9051e1548407085a075c380883c828b0aa41f8813b83ae039209bc0ad0136095a093c123060900ee000827104d62c0c28585050a120aa40028b29050600ec14881470a361f1c1f98ae703ae2a3c46e832d153103962168701154d038e1df87c707e607cc550400580022c0c20382a903ae10b43808a5e80030014000887d00fd0006002800110fa015a06bc40d0fb9016e57b86fa800b001402d8275019f2bdc03fc40d0df5001613a8005000209b4282851b00af066c3904051881208aa002c275000a2d6409d8275000a167c5ac814f04a200040ca805104ce06640c7805b00ae140c283858b0c75015e0ba849301ae01a40ef400584ea001402b813b058d001602b807f0002099c0c7819b033209d400280ff01ca038406780e30a2a049c1e88295162a0a3c259840302a224ea093c42d000a033c000826700ae066407f80e101c60fb413a813681c700040c7827504ee0afc14a8169160e0e1414740cf8002066400280ff01c2015c03f82670336065413a805b0c8e0fb40a28295034e049c58680e1051e08a422f840901c60c0c0674145800a09d432383ed085a04de0858a82819f04dc03480cf0bfa0c641a6413783a2123c1a840cf80d2082c229400580ae01fc0008267031e065413a818d01ea04dc00283d916d6101c28a82950a1a1194067400581ea01fc000818f04ea04dc1ec805b062e0b940c6819908260d441a68069037618dc002405780ae000420a80ec824f0a7c0d340578002063c13a819900fe015c2cb80ed83361bd2045c08b0b9d02ce20e880d08361ff204bc41d102d022e2a7872280af00040e1807f04ce066402d802701fe0634172808b16d6015c1a8408b8002066401383d901fd015e18b82d90e190016013808b092a118424b839d06c60f12000c27500b62c0c138826b00fe1414284825b012e015c000859d04a223ac0a781cb045a03b426983d2800309d4138826b0a0a01fc04b805b00d200140598001058e04ec31540c986c20b7a059c00504ea09c405980c9027a10fa085c5fb09160e4c20d8800819309d4085400995a228bc0048a088167049c2058275160600140e582bb00b6049c20a826b0a0a146c1f6809700ce01fc2a6825b04ba02cc0da8273045e12e2059c2751606072c15d827104d61414284825b00fe015c02d80690a360c5c2e580b3107e08c416280c903f61a6a059c0b302d60b1a093c275000a042e5818294800b09d4138826b0a0a142412d807f012e015c02d80690a36153412e850b160606fc11f824503de05c40e48415054a0574000810b03c60fb4542840b062a0e24193812705660b7c171834717121f5400287e106b2202a002ca29148e27544ad8ac513622b5c10c814501760012159c2cf06c209f2152c05b0392105413a826b012e09c4282850904b601fc02b81710a360a941f6852884e70fb400e8272854b016c13a826b012e09c4282850904b601fc02b81711606))) (q (q (ReplayFast.packedGroup 6 0x88a01bc5150b9100ae06c8223108e095a005c0b100161732013c0bf09b6190a011c00504f21c82010cb7d124a13da00fc03d0386149a003c5330ba100160028411000d005e058873d0b55004624a8889023d002e058855a800f00140038b030336148c37a4007800a00041548021000e0ac403d8011003e01f400784b903ae183c30840078042001c0058017004606541248215030e072a011c00b00460b9c5774023800a000415480210016001c00b802903ea008c20a80c880470014000841501a1005e00b8027005212e40118105032a09240f283d3036a072a011c7ed09f1002e00280230932054c00540238a36138428288aa8017105457784e10fb9001e0728029004200041548005000e03dc16c800b004612d40158039032a00dc02f40398052001c16682d908e20004002802101ee12d40158415007100de135850500ca0d0c44e402b8002075a011c00b000e0b641668471000a10540008029004600ac01c8195006d00e60fa8038805700041004023800e0b6400280f7004212d2005c00705b20b342388005082a00041548317077e008c3e383e90015008e18b80ea801707743328aa0800f00a4002802b001601340288007020a0654282806506922272003c027005200ac011800b0c0e001c0fa8005082a0004154811880a3009c01480230c0e10543ee404d804e00a401580230016181c1698005082a008408187dc80170014005804d04d600040828007082a066c06882a9005207d4064402b80020aa40028007004201440378073082a15740ee857f005501ce002815300a101be2e58b5702a501460058005082a0134135819b0fba0fac28e85030a020b7a026c50b0c9500e615480c880570fcc554400b800e008416e82cf0016040c015804d00d201bc028803880df0b3c13e834d06ca0f1201cc2cf00420b740058103005601342ae8027021e001420a834b081600e2026c34f072e2e1431b81de8057002c2ae8005059e1054000802a806f0134032402b877e028a005c005059e105416e813a800f008423284b508ca00840158103016601cc034800b000a0084232802b020602cc0398369085a0c9c1678113082a005c0138001055204a4087834b0072065425c8139039608140eb803701162a8c5568a01143a13bc0034039885a000415481290072034401b808b15362a8c5488aad129211e427783790fad00de2168aaf153a2a94549894b1556267c02a839500de02ec01b809707ee05242a584c70aa501ce1678029069e01940ca8072816700141678415077e044c00080a3855208043e080a301c22a2c19a8a9681472a740838aa480570b3c0898367000a00ac05980d3069901ce23280290c6e093a015c415077e1f1c1f480fc8043001420b8005005603dc00082a901c60ac4010807b0022007c4b2830b081601cc051812d01ba1a1c33a86690c6219644ca864e814701ec05183a7164e254c11a40e3800a00ac07b83a700520b64185841501c604bc09e85210a361414288826d0ebe13ac1c5863c827b0b64166813b88e21f72097c15d032a09240e540e3805600a4185800501c60e9c097831715e607441a18520825f0e9c19180eb882a0fac28f40e3800a00ac20a80010552038c00e81dd062e102c07540e380560b34071811383360a42071c02b05b2038c18b811281c70014015841500520c2c16b801700020fcc15085a501c6099c24140f780fa0b54158402b8056039620b8004805700041548005005603942ae80f70a361414280810504d609b40c780f902ba07d408c412d85622c0405184ea81ef0394000802b000a04b4097813b032a037407b83490a4104ee2aa80e4825f215c13680f3169620dc1358199031e0b7c28682b116021444051862309c904b60728005082a1382072c001000a02cc154840b03ba039208fc22504ad03de12a84e90c7e077a059c17f0009014642b8104805700ac002807d056200a41468215085e065412f813d041d00ae002807d05621054000802b04d6066c2c480510a421f72028c02901660b3c15483eb07da144402880f70233034406440f789a221e40da83830cb901461d182a909d2007405683690866075c07b402b80fa00041548051005615341008a5c81a70f1403483508057001403e82b100a20b3c1d18001005603f41e080d306f902ce25881f480570aa401540518a0a001420a8050812f02cc04b40fd855a03f455c832f1565044e16a831509e103b64b0820881d70fa4216810b154d034608c86eb052e0a6c3b340c99072076c3ed406583a608840e740138afe20a43d989710f110016009806515ee0014050c19b0f01001600287dc80bf007402f4065800a03b4032407988060dfc2b5827e80ef04ac2a04065800a09ac141850908e2000458182a902ee01940eb855713c5019628280518a360fb2002c40d000900ee51f8a4f03fa252a002c005033604b42eb8005032a000412c801304ce0f940bb8413080e03ac15481d700f1001620680048027000400980510312026c03285c501a6032401d84e70336161405085210f8e080403b40c980a20624032803b09ce0654028818901360004032803b0142139c0cd80d3013e171458c809d01a2004c5bc83ef01ba146c282850104da14cc2b980850191041e1948a9281c30cbc1958a8c81930c8c274816b081e05b452d8405086a) (ReplayFast.packedGroup 6 0x75c48980268077031c28a80470a4100e608e8117076900de0db818312d20832015c567168e0e5c5368459080e03c2013c02b109e251449a893d1272252c23e8027030215f40d7402b8056236445f88e1115222dc23e817c80570c4c062803a805300a459d84cd07422d1c27b84f914da10ac28940298a6a0db42fc83a30a61009e19984a08037006c09185f2804b1b8c35c82b90d8d008e20d804e803b107c21d85b109c5006623f84f6802f02b405784ea802b02041ac895c8027186c2c8400b88b212ec31a8936800f0f5438640058086081a000c00101ba015c3908a670003000413c82428003000420986fa8003000400280010c921c84050800184f2000400380f90fba09e40008615000e099413481a2800f001c13c8056800f09e4137850908de1c82000c2790df6101c005823d04f2006400087310de21c9c38387130e361cb420d860c800309e406b8007001608f413c8019002609940ca80010326108417d8aef0a0201245a78015002e0a74076847b0516075427d8293042208cc39886cd0aa216f403887de8033002c0ca82790b461c8200bc46700ba00540e6823b05460a9c0578429055d00560da822d0a59004e13c800b032a09bc28484210e41004603683331081002e13c86fb0016000413c840d02ee1b3434d86f10d2e058c38d400b8b26032c59880910126073404e8015036900260f980aa800f0024011819b0022168c4698007002e1942004c001000a09e400380230336168c0ee85bb055207d4361869b0c661cb2003c0110116001c1c68001000e00640458011042a04e40ca824904220b2c039800504b202fc13c800b0822102c02c813505920c1414580af02ae1eac0098327039a13f4074834102160024572400b800e0044045823d0826002a009c0070022022c328400b800e065416580110492084402080730032022c00282790a6603fc2348568800f096405f8007088e001c20a803c800f022c00080070016059c009400b84b214e405880af001600ac01281690295004e00382590022000426883d7095e00f4000825907ae07b404580bf000a09e400982cb03320192003c007003a066c23a85a30cae052c260401d8116001413c8001003a00f4206881f0aae20743c188230f5e132415c401d800a00442c682cb007a004e0458001000a09e42038068800f022c12c80bf00220014000801d000e066c2d185bb004d001e0028011003a001c009858d0022022c12c80bf0002009c206814a80270014008858d000a09e40008007002200740458259017e009c0a58037039a09041eb818b0052009400a80130a2a0f2a01bc13900dd009e2c3800b003618ba003c005002200740458279000e103c20684f909ee0bf429e81c1059614cc18f837d0f8500760e28285035a0b2a003c011000a163400282790116096405f82cb000e19ec07d84b904f607b425a84db0a2a1622003c2cb000a09e404580070a660fcc190837d0dc1004e09380af06e6004a00dc0ad03e20762009c3f102ee019c093842d0216026c5178ad915ca27d450489b700d6087403a83910b6e241a008c00504f21cc4000807b0046001413c8011003a009c30b80170026006a00bc19b05820684218842103260bd4283850103ee0234076401383ba005c3a78013046e2e6421c4027800201ec00282790046066c00e801103ba187c48782f10036005c013874f06121772013c4c30fc1007600080110552001413c807b03ba022c00e857f0e4e1b8424d8aae802f1ed401c84c30755004603d800504f2008c0cd8095004e105401b82c1034200442bf87e504b21f7c00b829b0ef9005e29285d90bbe16f42ca82b70eaa1d2c25585e503aa0d64147811b0ea10046011819b090a02fc16580f3049a11c40d0825900f6000400b8051002100de00282790e6a001413c80270116008c0cd80bf0596096423a805f00e600dc02c407189561f8202fc001000a09e4011819b00f60254013808b08ea15fc00e801300be0a6c35d405f8336121405f82cb01e6105412c827905d614ec47780990b0e15bc31282cd0936247c3e687bd06b21f12009c78900261d4c14d8308804f001413c87350046066c0138657004e017c011819b0596096403d800504f2028c17a809680bf008c0cd82cb04b201ec000890f0356014402f4027812a008c0cd82cb04b201ec0028279011615fc04b804901460bb417b867b004e01cc39380b305361de424d80708167026424d86e080e7079c03940a3853a0a2c147829303aa1f7c21c85d90b7a12ac396409988720fec2ed82ab09e61d241d7874a812f2bbc01140958002001413c86cc8117234c011401186920cfc00881cc80f7059c0114073832a096400083d704760822038c6bb12f2176c15584f30d35006612c8001032a07a400c823b07ad01be0d883d680d3096405f80f501f6049c13d81d903da0192033c0e7060a056414540658b161c3202ec1c7013100e63da87750e8e0a043c9402b8b360f5a00dc7570f4220bc3db878b0f4a025200bc00104b20b2c088813300a200ac034801b092a005c32d83a908a9006e05f82cb0a92096418b8319042e016422a8157003500ae0008259059604cc0e6802b007204dc1a9845500ba0c6421a405f8ab217cc14e8067039a1f9c01c828880a306cc03883d6809b04c408a403d800a09e43ee40398b8a)) (q (ReplayFast.packedGroup 6 0x2435183a516da1aaa005c0130015001600686b1000a1aac00586a8800b1acc006869d000a1abc00786a707660074351400f881a1a82006c6b1004e1a82002c6a108261a7c00280270d61001600286a700061aa2002c6b30d3a0dd435483ad0d621a8c005802b0b321aac25f82930992001400c400b88ae144423788d70c7206e43234007880e1a92001c405081a002c01c800308de004401a800b007200fc00b840f000e16fc00a8011001a003c36a8333007a1c0c23e88ae802b003c00a830f001600e400886f6802b002c369400d801e0c1c001801f081e001c01f85bf05c200e400b800b002a009421b80110052103417f82c9003600840068063005e011c0168ada805f0c3c19887250e1e1bb41bd8359005b0f844d9400d801a1b52010cb0f021d003602a803d0e061c142ff8adb13e624044d9830d028600c405e80db163a01041fc81a90019006e58785bf12fe043c24f803c801f103c003803f0b7e003c01c800b00220084563840d00021ab437283590de500462078010801f00e4207800b001e004657f83e310b9003e0078039000611bc01f8017001600542078025000e0084014840d161e07ac000802d08aa03544e58519076e10441c385050da61a3c0088125003614e410184f8805b002c010802d000611bc0e08084805b005c2078007007e16fc01c800b0a4229bc023844d083100a60008411006d000e207803f0072002c5888b0f021e00bc01f80391622103c284800b0a022d3c022851908b623bc22b84d708d6117400b8015004a001c21b803b000620c4014802d10d621641f0803308fa11e442f871f10dd00ce3fd87e906b21f42016c4ed037900a64318047067611344bb4003886e001c012840f002a005c01c845d08ae00fc235800b09ae140422d8b1111de14245a7802d008a00bc01d8001161e00f4023800300520c3c392870f06b21bb2014c851113221fc45081310282020c0fc81ff044e22e2001c07509da012400183330096013401981310de61ab44ab835b0051013602689308053050419985e3006616dc29f85450252004409885630a6e048c0aa894500520a64086404b923604c42f18543135a15d405440478dae1b741ac86d080070124023804b000606f44c5404b837a27ba001c075071e0f840a489d700060184109853f0a8e158c2bb8029093a014c0da89d8808f24b402389288093178405e80b5125a011e1f08916807700f4031849f007627dc4af89bb008e282a01dc60100760f844ac89f1140e011e0988032807724744c6898f026216e2017c0390016140401f8b11081e14245a78045005a2c3c22d88ef08ae135c00385bf002e005401284371256043c017897f15b627cc563895d1366180401d402f925613b4023802f0da60ccc4f4897502622542017c049066600bc05c84a2809327a408a89a6808f24ac44d88ff10ca23c44298881028600ee1f0803a807f00e423685010a32113401c800b08da2c4446b8021002e0224369403980021ac201bc40d0201007e1af846e802f002c207801f08de11d422d803f081a0bfa005c0150772002c1f3807e802b103c003886d0882005c2138429139610440cb803704a6032c00a4037881e001c4368441002e10440cb8481139610a427f839b02f6005200bc0370072005a01bc037014a10d200bc007002e18b201cc44115fe01fa01bc56d0b8e17aa012c44f088a11440054015801e18c431086870cd2005433a400b806e13da003c40f090e001c27f8459027e25a42248323080a103422684430016168c0e2893300021b4c37e870b1195002e003813f08b211b42068b0f05a2101400587ad09fe11342088933022e25a42908025024a078428a8286804b001c27f83bd089a1164224813f08da10441c38451081a25a4191806b123204ac4688a8514e60ccc348400788b2001c012857908da10142d74025800e1164236840d01e1001e2e98b5f099e094c4a98b5f08b2168c25d81c3036e2dec27a80010242033c267845908da069420c809b099e116423681a5099a174c0038521004a17dc0ad840d0071001e00383e30da5001e2d1845908da012c2e983ef11820984003404388261a8201ac035045e12a2020c0db07c21094077403d8dce1bfa01dc1310ae2042201cc3ef014e198c35c403780020096012803709fe07042904037881a1d72012c037080a1044206840f097e00945b385a308ea22c42378a67110e065c0b28b0f0071009601b840d081e11540b084bf05fa13fc128807f0a42272c0e3816f004900e601f85090186006c3de87430f8a1f341fe8796806f103401b813f00720d5201bc41108aa00dc26a8172806f103409f803706a600e60e3805a806f10341668afd0df500ae20f85c30b69009e00986a880332d7c356400580fa009c29a800506e20dac04f80af0031001601384ff08020012014c0db01810016014846f000a00a629a850708b217e403c4005804e2e4401b85350746102c01583ff08da012c3058005005201f40ce82530382057c0a680df00ee20ea01bc02709ed00ae01384f7074612b4236840514d9009e0158567168e0d14013851908b22d7437d40278056159c22c8b5d168e168c014803703220cf404383bb068a0d1c19382cf072e29b4252807d06ba102c06680390bde045c01d8b25004e13d4404402781be13b427c82c30b5a) (ReplayFast.packedGroup 1 0x100861aa435885ed000a002435780030d4e1a7c05b808f0d5a1a8425f86a30046001a004c00509da1ac428786a100260f24005869d077e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16096 : (runProg 6 (evenMask 217) (s16096,get4 s16096 0) p16096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s16096 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5816 u60 60) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z7536,Z1088,Z1088⟩,(R u110 Z2330 110),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z267,Z6758,Z267,Z267⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z7761 u28 28) u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R (R Z2635 u49 49) u59 59),Z4700⟩,⟨⟨(R Z489 u76 76),(R Z6872 u116 116),(R Z489 u76 76),(R Z489 u76 76)⟩,Z1762,(R u121 Z2955 121),(R (R (R Z4869 u12 12) u76 76) u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z7163 u44 44),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u110 Z1961 110),Z3519,(R (R Z5494 u50 50) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5860 u50 50) u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),Z7612,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2412,(R Z4116 u60 60)⟩,⟨⟨(R u71 Z324 71),Z6799,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1583,(R Z7787 u44 44),Z1583,Z1583⟩,(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R (R Z4789 u12 12) u26 26) u42 42) u76 76)⟩,⟨⟨Z646,Z6923,Z646,Z646⟩,(R Z1815 u107 107),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R (R Z4892 u12 12) u50 50) u60 60) u76 76)⟩,⟨⟨Z909,Z7265,Z909,Z909⟩,(R u71 Z2018 71),Z3670,(R Z5586 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1215 84),Z7659,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u110 Z2481 110),(R Z4320 u91 91)⟩,⟨⟨(R u7 Z341 7),Z6831,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z7813 u44 44) u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2826,(R (R Z4823 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z6997 u28 28) u44 44),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1851,Z3352,Z4990⟩,⟨⟨(R u84 Z1007 84),Z7300,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2078,Z3806,(R (R Z5666 u42 42) u50 50)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z6740,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u121 Z1280 121),(R (R Z7739 u28 28) u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2547 121),(R Z4464 u60 60)⟩,⟨⟨(R u65 Z418 65),(R Z6854 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1712,(R (R Z7844 u44 44) u116 116),Z1712,Z1712⟩,Z2872,(R (R (R Z4847 u12 12) u60 60) u76 76)⟩,⟨⟨Z758,(R Z7051 u116 116),Z758,Z758⟩,Z1898,Z3415,(R (R Z5405 u26 26) u50 50)⟩,⟨⟨Z1044,(R (R Z7451 u28 28) u116 116),Z1044,Z1044⟩,Z2207,(R (R Z3895 u12 12) u76 76),(R (R Z5784 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5821 u60 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7561 u44 44),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u126 (R u110 Z2382 110) 126),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z271,Z6764,Z271,Z271⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z7766 u28 28) u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2656,Z4720⟩,⟨⟨(R Z515 u12 12),(R (R Z6879 u44 44) u116 116),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1767,(R u121 Z2962 121),(R (R (R Z4875 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z7192 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1977,Z3545,(R (R Z5501 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5868 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),(R Z7619 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2437,Z4204⟩,⟨⟨(R u71 Z328 71),Z6809,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1601 u91 91),(R Z7793 u44 44),(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R (R Z4793 u12 12) u26 26) u50 50) u76 76)⟩,⟨⟨Z652,Z6939,Z652,Z652⟩,Z1819,(R (R Z3235 u61 61) u64 64),(R (R Z4897 u12 12) u76 76)⟩,⟨⟨Z930,Z7273,Z930,Z930⟩,(R u71 Z2023 71),Z3739,(R Z5626 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1221 84),(R (R Z7693 u28 28) u44 44),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2487,(R Z4340 u91 91)⟩,⟨⟨(R u71 Z362 71),(R Z6839 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1659,Z7822,Z1659,Z1659⟩,Z2836,(R (R (R Z4832 u12 12) u50 50) u76 76)⟩,⟨⟨(R u7 Z723 7),Z7006,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1859,Z3359,(R Z5256 u60 60)⟩,⟨⟨(R u84 Z1017 84),(R (R Z7358 u28 28) u44 44),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2082,Z3830,Z5698⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z6744 u44 44),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1328,(R (R Z7744 u28 28) u44 44),Z1328,Z1328⟩,Z2556,(R Z4548 u60 60)⟩,⟨⟨(R u65 Z427 65),(R Z6859 u44 44),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1743,Z2876,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z7072 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1914,Z3428,(R (R Z5425 u50 50) u91 91)⟩,⟨⟨Z1058,Z7468,Z1058,Z1058⟩,(R Z2289 u107 107),(R (R Z3984 u12 12) u76 76),(R Z5791 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5837 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7577,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u126 (R u110 Z2390 110) 126),(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z297,Z6770,Z297,Z297⟩,⟨(R Z1499 u125 125),Z7773,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2660 u116 116),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z599,(R Z6891 u28 28),Z599,Z599⟩,Z1788,(R u121 Z3046 121),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),Z7220,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1993 7),Z3614,(R Z5515 u50 50)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u58 Z6029 58),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),Z7634,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2450 u107 107),(R Z4248 u60 60)⟩,⟨⟨(R u71 Z332 71),(R Z6814 u44 44),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1605 u91 91),Z7798,(R Z1605 u91 91),(R Z1605 u91 91)⟩,Z2761,(R (R (R (R Z4797 u12 12) u26 26) u60 60) u76 76)⟩,⟨⟨Z663,Z6952,Z663,Z663⟩,Z1825,(R (R Z3261 u125 125) u128 128),(R (R (R Z4901 u12 12) u60 60) u76 76)⟩,⟨⟨(R u84 Z944 84),(R Z7279 u44 44),(R u84 Z944 84),(R u84 Z944 84)⟩,Z2044,Z3762,(R Z5642 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1226 84),Z7713,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u110 Z2495 110),(R Z4368 u91 91)⟩,⟨⟨(R u71 Z366 71),(R (R Z6844 u28 28) u44 44),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1694 65),(R Z7827 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2855,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z7016,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1868 u116 116),Z3376,(R Z5290 u60 60)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7378,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u121 Z2126 121),Z3868,(R Z5720 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6749,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7749 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R (R Z2610 u116 116) u122 122),Z4624⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6863,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1752,(R (R Z2899 u54 54) u64 64),(R (R (R Z4857 u12 12) u60 60) u76 76)⟩,⟨⟨Z804,(R Z7148 u44 44),Z804,Z804⟩,Z1922,Z3469,(R (R Z5433 u42 42) u91 91)⟩,⟨⟨Z1072,(R Z7472 u116 116),Z1072,Z1072⟩,(R (R Z2293 u76 76) u107 107),(R (R (R Z3992 u12 12) u76 76) u91 91),(R Z5797 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5851,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),(R Z7594 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2401,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R u71 Z319 71),Z6786,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1558,(R Z7778 u44 44),Z1558,Z1558⟩,(R Z2664 u116 116),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z625,(R Z6907 u28 28),Z625,Z625⟩,Z1797,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),(R Z7252 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2010 71),Z3642,Z5531⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u58 Z6457 58),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1205 u20 20),(R (R Z7650 u28 28) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2463,(R Z4300 u26 26)⟩,⟨⟨(R u7 Z337 7),Z6822,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7808 u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4801 u12 12) u76 76) u91 91)⟩,⟨⟨Z689,Z6973,Z689,Z689⟩,Z1834,Z3326,(R Z4953 u91 91)⟩,⟨⟨(R u84 Z998 84),(R (R Z7288 u44 44) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2073,Z3799,(R Z5654 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6731,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1268 121),(R Z7734 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2538 121),(R Z4416 u60 60)⟩,⟨⟨(R u71 Z370 71),Z6849,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1701 65),(R Z7837 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2863,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z7020 u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1879,Z3386,(R (R Z5367 u26 26) u50 50)⟩,⟨⟨Z1028,Z7416,Z1028,Z1028⟩,(R u110 Z2175 110),Z3882,(R (R (R Z5755 u42 42) u50 50) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6754 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1435 84),(R Z7753 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2619,(R Z4666 u60 60)⟩,⟨⟨Z485,(R Z6867 u116 116),Z485,Z485⟩,Z1757,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z4864 u12 12) u42 42) u76 76)⟩,⟨⟨Z808,(R Z7154 u44 44),Z808,Z808⟩,Z1937,Z3500,(R (R Z5452 u60 60) u91 91)⟩,⟨⟨Z1076,Z7503,Z1076,Z1076⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z4002 u12 12) u76 76),(R (R (R Z5805 u50 50) u60 60) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5817 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z7547,Z1103,Z1103⟩,(R Z2347 u125 125),(R (R Z4018 u12 12) u76 76)⟩,⟨⟨Z268,Z6759,Z268,Z268⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z7763 u28 28) u44 44),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,Z2651,(R Z4704 u60 60)⟩,⟨⟨(R Z490 u76 76),(R Z6874 u44 44),(R Z490 u76 76),(R Z490 u76 76)⟩,Z1763,(R u121 Z2956 121),(R (R (R Z4871 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z7165 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1963,Z3521,(R (R (R Z5497 u50 50) u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5862 u50 50) u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),Z7613,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2413,Z4120⟩,⟨⟨(R u71 Z325 71),Z6806,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1588,Z7788,Z1588,Z1588⟩,(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R (R Z4790 u12 12) u26 26) u76 76) u107 107)⟩,⟨⟨Z647,Z6925,Z647,Z647⟩,(R Z1816 u107 107),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z4893 u12 12) u50 50) u76 76)⟩,⟨⟨Z910,Z7267,Z910,Z910⟩,(R u71 Z2019 71),Z3675,Z5597⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6714,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1217,Z7668,Z1217,Z1217⟩,(R u110 Z2482 110),(R Z4322 u91 91)⟩,⟨⟨(R u7 Z342 7),Z6832,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7815 u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2827,(R (R (R Z4824 u12 12) u60 60) u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z6999 u28 28) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1853,Z3353,(R Z5000 u60 60)⟩,⟨⟨(R u84 Z1008 84),Z7323,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2079,Z3823,(R (R Z5670 u42 42) u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6741,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1316,(R Z7740 u28 28),Z1316,Z1316⟩,(R u121 Z2548 121),Z4468⟩,⟨⟨(R u65 Z421 65),Z6855,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1739,(R (R Z7849 u44 44) u116 116),Z1739,Z1739⟩,Z2873,(R (R Z4848 u12 12) u76 76)⟩,⟨⟨Z774,(R Z7058 u28 28),Z774,Z774⟩,Z1903,Z3422,(R (R Z5407 u26 26) u50 50)⟩,⟨⟨Z1046,(R Z7457 u44 44),Z1046,Z1046⟩,Z2280,(R Z3966 u60 60),(R (R Z5786 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5826 u50 50) u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1125 u118 118),(R Z7564 u116 116),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u126 (R u110 Z2384 110) 126),(R (R (R Z4028 u12 12) u50 50) u76 76)⟩,⟨⟨Z294,Z6766,Z294,Z294⟩,⟨(R (R Z1496 u94 94) u125 125),Z7769,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2657,(R Z4724 u60 60)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z6880 u44 44),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1770,(R u121 Z2963 121),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z7195,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1986 7),Z3589,(R (R Z5508 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5869 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1171 71),(R Z7621 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2443,Z4224⟩,⟨⟨(R u71 Z329 71),Z6810,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1602 u91 91),(R Z7794 u116 116),(R Z1602 u91 91),(R Z1602 u91 91)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z4794 u12 12) u26 26) u76 76)⟩,⟨⟨Z653,Z6940,Z653,Z653⟩,Z1821,(R (R Z3258 u125 125) u128 128),(R (R Z4898 u12 12) u76 76)⟩,⟨⟨Z935,(R Z7274 u44 44),Z935,Z935⟩,Z2030,Z3756,(R Z5638 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,Z7698,Z1223,Z1223⟩,Z2489,(R Z4344 u91 91)⟩,⟨⟨(R u71 Z363 71),(R Z6840 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1672 1),(R Z7823 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2852,(R (R Z4834 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z7007 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1862,Z3372,(R Z5266 u60 60)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7359 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u121 Z2115 121),Z3854,Z5701⟩⟩,⟨⟨⟨(R Z189 u76 76),Z6745,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z7746 u28 28) u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2596,(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R u65 Z430 65),Z6860,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1744,Z2877,(R (R (R Z4853 u12 12) u50 50) u76 76)⟩,⟨⟨Z787,Z7073,Z787,Z787⟩,Z1919,Z3430,(R Z5428 u91 91)⟩,⟨⟨Z1060,Z7469,Z1060,Z1060⟩,(R (R Z2290 u76 76) u107 107),(R (R (R Z3986 u12 12) u26 26) u76 76),(R Z5793 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5841 u50 50) u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z7588 u28 28),Z1129,Z1129⟩,(R u126 (R u110 Z2391 110) 126),(R (R (R Z4042 u12 12) u60 60) u76 76)⟩,⟨⟨Z298,Z6772,Z298,Z298⟩,⟨Z1553,(R Z7774 u116 116),Z1553,Z1553⟩,(R Z2661 u116 116),(R (R (R Z4745 u12 12) u50 50) u76 76)⟩,⟨⟨Z609,Z6892,Z609,Z609⟩,Z1791,(R u121 Z3055 121),(R (R (R Z4881 u12 12) u60 60) u76 76)⟩,⟨⟨Z897,Z7229,Z897,Z897⟩,(R u7 Z1995 7),Z3615,(R Z5519 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u58 Z6041 58),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,Z7636,Z1182,Z1182⟩,(R Z2452 u107 107),Z4252⟩,⟨⟨(R u71 Z333 71),Z6817,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1606,(R Z7799 u44 44),Z1606,Z1606⟩,Z2764,(R (R (R Z4798 u12 12) u26 26) u76 76)⟩,⟨⟨Z679,(R Z6955 u44 44),Z679,Z679⟩,Z1828,Z3319,(R (R Z4902 u12 12) u76 76)⟩,⟨⟨(R u84 Z950 84),(R Z7281 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2047,Z3763,(R Z5645 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6725,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1227 84),(R Z7714 u44 44),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2498,Z4372⟩,⟨⟨(R u71 Z367 71),(R Z6845 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),(R (R Z7828 u44 44) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2856,(R (R (R Z4839 u12 12) u42 42) u76 76)⟩,⟨⟨(R u71 Z742 71),Z7017,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1869 u116 116),Z3382,(R Z5305 u60 60)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z7381 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2128 121),Z3875,(R Z5736 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6751,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R (R Z7750 u28 28) u44 44),Z1358,Z1358⟩,(R (R Z2611 u118 118) u122 122),Z4636⟩,⟨⟨Z472,Z6864,Z472,Z472⟩,Z1753,(R (R Z2900 u54 54) u64 64),(R (R (R Z4860 u12 12) u42 42) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z7150 u116 116),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1923,Z3470,(R (R Z5437 u50 50) u91 91)⟩,⟨⟨Z1073,(R Z7477 u116 116),Z1073,Z1073⟩,(R Z2294 u76 76),(R (R Z3994 u12 12) u76 76),(R Z5799 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5852 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1146 7),(R (R Z7595 u28 28) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2402,Z4056⟩,⟨⟨(R u71 Z320 71),Z6787,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1560,Z7779,Z1560,Z1560⟩,Z2672,(R (R (R Z4782 u12 12) u60 60) u76 76)⟩,⟨⟨Z635,Z6910,Z635,Z635⟩,Z1803,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z4887 u12 12) u60 60) u76 76)⟩,⟨⟨(R u84 Z905 84),(R (R Z7253 u28 28) u44 44),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2012 71),Z3645,(R (R Z5545 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u58 (R Z6533 u28 28) 58),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1209 84),Z7653,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z4308 u26 26) u60 60)⟩,⟨⟨(R u7 Z338 7),Z6823,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1638,Z7809,Z1638,Z1638⟩,(R (R Z2770 u118 118) u125 125),(R (R (R (R Z4811 u12 12) u60 60) u76 76) u91 91)⟩,⟨⟨(R u110 Z691 110),(R Z6978 u44 44),(R u110 Z691 110),(R u110 Z691 110)⟩,Z1837,Z3335,(R Z4965 u91 91)⟩,⟨⟨(R u84 Z999 84),(R Z7290 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2075,Z3800,Z5655⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6732,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1270 121),(R Z7736 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2541 121),Z4420⟩,⟨⟨(R u1 Z389 1),Z6850,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1703 65),(R Z7840 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2864,(R (R (R Z4843 u12 12) u50 50) u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z7023 u44 44),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1885,Z3388,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨Z1032,(R Z7448 u28 28),Z1032,Z1032⟩,Z2177,Z3884,(R (R Z5775 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6755,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1438 84),(R (R Z7755 u28 28) u44 44),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2620,Z4672⟩,⟨⟨Z486,Z6868,Z486,Z486⟩,Z1758,(R (R Z2928 u118 118) u128 128),(R (R (R (R Z4866 u12 12) u42 42) u60 60) u76 76)⟩,⟨⟨(R Z809 u76 76),Z7155,(R Z809 u76 76),(R Z809 u76 76)⟩,(R (R Z1945 u46 46) u54 54),Z3505,(R Z5453 u91 91)⟩,⟨⟨Z1077,(R Z7508 u44 44),Z1077,Z1077⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z4010 u12 12) u42 42) u76 76),(R Z5807 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5818,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1105,Z7549,Z1105,Z1105⟩,(R u126 (R u110 Z2377 110) 126),(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z269,(R Z6760 u44 44),Z269,Z269⟩,⟨Z1487,(R (R (R Z7764 u28 28) u44 44) u116 116),Z1487,Z1487⟩,Z2652,Z4708⟩,⟨⟨(R Z492 u76 76),(R Z6876 u116 116),(R Z492 u76 76),(R Z492 u76 76)⟩,Z1764,(R u121 Z2957 121),(R (R (R Z4872 u12 12) u76 76) u107 107)⟩,⟨⟨(R u65 Z843 65),(R (R Z7168 u44 44) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u110 Z1965 110),Z3522,(R (R Z5498 u50 50) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5864 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),(R Z7614 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2426,(R Z4196 u91 91)⟩,⟨⟨(R u71 Z326 71),Z6807,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1589,(R Z7789 u116 116),Z1589,Z1589⟩,Z2719,(R (R (R Z4791 u12 12) u26 26) u76 76)⟩,⟨⟨Z650,(R Z6936 u28 28),Z650,Z650⟩,(R Z1817 u107 107),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨Z915,(R Z7270 u116 116),Z915,Z915⟩,(R u71 Z2021 71),Z3735,(R Z5602 u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1219 84),Z7672,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u110 Z2484 110),(R (R Z4332 u42 42) u91 91)⟩,⟨⟨(R u7 Z344 7),Z6833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1657 u128 128),(R Z7819 u44 44),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2830,(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z7002,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1855,Z3355,(R Z5219 u91 91)⟩,⟨⟨(R u84 Z1010 84),(R Z7333 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2080,Z3826,(R Z5685 u60 60)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6742,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1317,(R Z7741 u28 28),Z1317,Z1317⟩,(R u121 Z2550 121),Z4494⟩,⟨⟨(R u65 Z422 65),Z6856,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1740,(R Z7850 u44 44),Z1740,Z1740⟩,Z2874,(R (R (R Z4849 u12 12) u42 42) u76 76)⟩,⟨⟨(R Z779 u12 12),Z7059,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1908,Z3425,(R Z5419 u91 91)⟩,⟨⟨Z1053,Z7465,Z1053,Z1053⟩,Z2282,(R (R Z3974 u12 12) u76 76),(R (R Z5788 u42 42) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7571,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u126 (R u110 Z2386 110) 126),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z295,Z6767,Z295,Z295⟩,⟨(R (R Z1497 u94 94) u125 125),Z7771,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2658,(R Z4732 u60 60)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z6881 u116 116),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1771,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4877 u12 12) u50 50) u76 76)⟩,⟨⟨Z859,(R Z7200 u116 116),Z859,Z859⟩,(R u7 Z1990 7),Z3591,Z5509⟩⟩,⟨⟨⟨Z35,(R Z5871 u60 60),Z35,Z35⟩,⟨(R u71 Z1172 71),Z7622,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2448 u107 107),Z4236⟩,⟨⟨(R u71 Z330 71),Z6811,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1603,Z7795,Z1603,Z1603⟩,Z2757,(R (R (R Z4795 u12 12) u26 26) u76 76)⟩,⟨⟨Z654,Z6943,Z654,Z654⟩,Z1822,(R (R Z3259 u125 125) u128 128),(R (R (R Z4899 u12 12) u60 60) u76 76)⟩,⟨⟨(R Z938 u20 20),Z7275,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2041,Z3757,(R Z5639 u50 50)⟩⟩,⟨⟨⟨Z88,Z6720,Z88,Z88⟩,⟨Z1224,Z7699,Z1224,Z1224⟩,(R u110 Z2491 110),(R Z4352 u91 91)⟩,⟨⟨(R u71 Z364 71),(R Z6841 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1689 65),Z7824,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2853,(R (R (R Z4836 u12 12) u60 60) u76 76)⟩,⟨⟨(R u71 Z736 71),Z7009,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1865 u116 116),Z3373,(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z7363,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u121 Z2117 121),Z3861,(R Z5703 u60 60)⟩⟩,⟨⟨⟨Z194,(R Z6746 u116 116),Z194,Z194⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7747 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4608 u107 107)⟩,⟨⟨Z436,(R Z6861 u116 116),Z436,Z436⟩,Z1746,Z2878,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z788,Z7075,Z788,Z788⟩,Z1920,Z3441,(R (R Z5429 u60 60) u91 91)⟩,⟨⟨Z1067,(R Z7470 u44 44),Z1067,Z1067⟩,(R (R Z2291 u76 76) u107 107),(R (R (R Z3988 u12 12) u26 26) u76 76),(R (R Z5794 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5842 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R Z7592 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 (R u110 Z2393 110) 126),(R (R (R Z4044 u12 12) u60 60) u76 76)⟩,⟨⟨(R u7 Z317 7),Z6782,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1554,Z7775,Z1554,Z1554⟩,(R Z2662 u116 116),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z620,Z6894,Z620,Z620⟩,Z1792,(R (R Z3069 u91 91) u107 107),(R (R Z4882 u12 12) u76 76)⟩,⟨⟨(R u84 Z901 84),Z7232,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1996 7),Z3619,Z5521⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u58 Z6281 58),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1184,(R Z7639 u44 44),Z1184,Z1184⟩,(R Z2453 u107 107),(R Z4264 u26 26)⟩,⟨⟨(R u7 Z335 7),Z6818,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1614,Z7800,Z1614,Z1614⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4799 u12 12) u76 76) u91 91)⟩,⟨⟨Z683,Z6962,Z683,Z683⟩,Z1830,Z3321,(R (R (R Z4903 u12 12) u60 60) u76 76)⟩,⟨⟨(R Z969 u91 91),(R Z7285 u116 116),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2062,Z3787,(R Z5648 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1228,(R Z7716 u116 116),Z1228,Z1228⟩,(R Z2505 u128 128),Z4392⟩,⟨⟨(R u71 Z368 71),(R (R Z6846 u28 28) u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1698 65),(R Z7830 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2858,(R (R (R Z4840 u12 12) u76 76) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z7018 u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1870 u116 116),Z3384,(R Z5308 u60 60)⟩,⟨⟨Z1023,(R Z7384 u44 44),Z1023,Z1023⟩,Z2164,Z3880,(R (R Z5741 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6752,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1431 84),(R Z7751 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4644 u60 60)⟩,⟨⟨Z476,(R Z6865 u44 44),Z476,Z476⟩,Z1754,Z2914,(R (R (R (R Z4862 u12 12) u42 42) u50 50) u76 76)⟩,⟨⟨(R Z806 u76 76),Z7152,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1924,Z3471,(R (R Z5441 u60 60) u91 91)⟩,⟨⟨Z1074,(R Z7483 u44 44),Z1074,Z1074⟩,Z2295,(R (R Z3996 u12 12) u76 76),(R (R Z5800 u60 60) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5855 u50 50) u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1148 7),Z7602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2404,(R Z4064 u91 91)⟩,⟨⟨(R u71 Z321 71),(R Z6789 u44 44),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1566,(R Z7780 u116 116),Z1566,Z1566⟩,(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R (R Z4787 u12 12) u26 26) u76 76)⟩,⟨⟨Z638,(R Z6915 u116 116),Z638,Z638⟩,(R Z1813 u107 107),(R (R Z3120 u122 122) u128 128),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),(R (R Z7255 u28 28) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2013 71),Z3649,(R Z5550 u42 42)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u58 Z6589 58),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,Z7654,Z1212,Z1212⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4312 u26 26)⟩,⟨⟨(R u7 Z339 7),(R Z6825 u44 44),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1649,(R Z7810 u116 116),Z1649,Z1649⟩,(R Z2771 u125 125),(R (R (R Z4812 u12 12) u76 76) u91 91)⟩,⟨⟨(R u110 Z696 110),Z6983,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1845,Z3341,Z4966⟩,⟨⟨(R u84 Z1001 84),(R Z7297 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2076,Z3803,(R Z5661 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z7737 u28 28) u44 44),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2542 121),Z4452⟩,⟨⟨(R u1 Z398 1),(R Z6852 u44 44),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R Z7842 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2865,(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z7025 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1893,Z3390,(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨Z1038,(R (R Z7449 u28 28) u44 44),Z1038,Z1038⟩,(R u110 Z2180 110),Z3885,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6756,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1447,(R (R Z7757 u28 28) u116 116),Z1447,Z1447⟩,Z2623,(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R Z487 u76 76),(R Z6870 u44 44),(R Z487 u76 76),(R Z487 u76 76)⟩,Z1759,(R (R Z2929 u116 116) u128 128),(R (R (R Z4867 u12 12) u42 42) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z7156 u116 116),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1951,Z3506,(R (R (R Z5471 u42 42) u60 60) u91 91)⟩,⟨⟨Z1079,Z7513,Z1079,Z1079⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z5810 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5820,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z7550 u116 116),Z1114,Z1114⟩,(R u126 (R u110 Z2380 110) 126),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z270,(R Z6762 u116 116),Z270,Z270⟩,⟨Z1490,(R (R Z7765 u28 28) u44 44),Z1490,Z1490⟩,Z2655,(R Z4716 u60 60)⟩,⟨⟨(R Z514 u12 12),(R Z6878 u44 44),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1765,(R u121 Z2961 121),(R (R (R (R Z4874 u12 12) u60 60) u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z7170 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u110 Z1968 110),Z3524,(R Z5500 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5866 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R Z7616 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2435,Z4200⟩,⟨⟨(R u71 Z327 71),(R Z6808 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1600 u91 91),(R Z7791 u44 44),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2735,(R (R (R Z4792 u12 12) u26 26) u76 76)⟩,⟨⟨Z651,Z6937,Z651,Z651⟩,Z1818,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z4896 u12 12) u60 60) u76 76)⟩,⟨⟨Z928,Z7272,Z928,Z928⟩,(R u71 Z2022 71),Z3738,(R Z5616 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1220 84),(R Z7674 u44 44),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2485,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u71 Z361 71),Z6834,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7821 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2832,(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),Z7003,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1857,Z3357,(R Z5245 u60 60)⟩,⟨⟨(R u84 Z1013 84),Z7344,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2081,Z3829,(R (R Z5696 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z6743,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1322,(R Z7743 u28 28),Z1322,Z1322⟩,(R u121 Z2551 121),Z4510⟩,⟨⟨(R u65 Z424 65),Z6858,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1741,Z2875,(R (R (R Z4850 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z780 u12 12),Z7061,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1909,Z3427,(R (R Z5421 u42 42) u91 91)⟩,⟨⟨Z1054,(R Z7466 u116 116),Z1054,Z1054⟩,Z2285,(R (R Z3976 u12 12) u76 76),(R (R Z5790 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5836,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7572,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u126 (R u110 Z2388 110) 126),(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z296,Z6768,Z296,Z296⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7772 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2659,(R (R (R Z4735 u12 12) u26 26) u76 76)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z6883 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1773,(R u121 Z3045 121),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z7213 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u7 Z1992 7),Z3613,(R Z5511 u42 42)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5872 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),(R Z7627 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2449 u107 107),Z4240⟩,⟨⟨(R u71 Z331 71),Z6812,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1604 u91 91),(R Z7796 u116 116),(R Z1604 u91 91),(R Z1604 u91 91)⟩,Z2758,(R (R (R Z4796 u12 12) u26 26) u76 76)⟩,⟨⟨Z657,Z6950,Z657,Z657⟩,Z1824,(R (R Z3260 u125 125) u128 128),(R (R Z4900 u12 12) u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z7276 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2042,Z3759,(R (R Z5641 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1225 84),(R Z7703 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u110 Z2493 110),(R (R Z4364 u60 60) u91 91)⟩,⟨⟨(R u71 Z365 71),(R Z6843 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1692 65),(R Z7825 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2854,(R (R Z4837 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z7014 u116 116),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1867 u116 116),Z3375,(R (R Z5275 u42 42) u60 60)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z7370,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u121 Z2119 121),Z3866,Z5704⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6747,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7748 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4616 u60 60) u107 107)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6862,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1750,Z2884,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z798,Z7145,Z798,Z798⟩,Z1921,Z3446,(R Z5431 u91 91)⟩,⟨⟨Z1070,Z7471,Z1070,Z1070⟩,(R (R Z2292 u76 76) u107 107),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R Z5796 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5846,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R (R Z7593 u28 28) u44 44),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 (R u110 Z2394 110) 126),(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u71 Z318 71),Z6785,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1557,Z7777,Z1557,Z1557⟩,(R Z2663 u116 116),(R (R (R Z4749 u12 12) u60 60) u76 76)⟩,⟨⟨Z621,Z6902,Z621,Z621⟩,Z1794,Z3107,(R (R (R Z4883 u12 12) u50 50) u76 76)⟩,⟨⟨(R u84 Z903 84),Z7239,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2007 71),Z3620,(R Z5530 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u58 Z6321 58),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,(R Z7645 u28 28),Z1197,Z1197⟩,Z2454,(R (R Z4276 u26 26) u42 42)⟩,⟨⟨(R u7 Z336 7),Z6820,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7801 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4800 u12 12) u76 76) u91 91)⟩,⟨⟨(R u110 Z685 110),Z6964,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1831,Z3323,(R Z4952 u91 91)⟩,⟨⟨(R u84 Z997 84),(R Z7287 u44 44),(R u84 Z997 84),(R u84 Z997 84)⟩,Z2064,Z3795,(R Z5652 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6727 u44 44),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1232,(R Z7733 u28 28),Z1232,Z1232⟩,(R u121 Z2535 121),Z4404⟩,⟨⟨(R u71 Z369 71),(R Z6847 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1700 65),(R Z7833 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2860,(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),Z7019,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1871,Z3385,(R Z5312 u60 60)⟩,⟨⟨Z1025,Z7404,Z1025,Z1025⟩,(R u110 Z2173 110),Z3881,Z5744⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6753,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1433,(R (R Z7752 u28 28) u116 116),Z1433,Z1433⟩,Z2613,Z4648⟩,⟨⟨Z483,Z6866,Z483,Z483⟩,Z1755,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z4863 u12 12) u42 42) u76 76)⟩,⟨⟨(R Z807 u76 76),Z7153,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1925,Z3472,(R Z5443 u91 91)⟩,⟨⟨Z1075,(R Z7486 u116 116),Z1075,Z1075⟩,Z2310,(R (R Z3998 u12 12) u76 76),(R (R Z5804 u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5858 u50 50) u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),Z7605,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2407,Z4094⟩,⟨⟨(R u71 Z322 71),Z6793,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1582,(R Z7785 u116 116),Z1582,Z1582⟩,(R (R Z2689 u20 20) u50 50),(R (R (R Z4788 u12 12) u26 26) u76 76)⟩,⟨⟨Z641,(R Z6922 u28 28),Z641,Z641⟩,Z1814,(R (R Z3121 u116 116) u122 122),(R (R (R Z4890 u12 12) u50 50) u76 76)⟩,⟨⟨Z908,(R Z7263 u116 116),Z908,Z908⟩,(R u71 Z2016 71),Z3661,(R Z5576 u50 50)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u58 Z6661 58),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1213 84),(R Z7658 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2479 u44 44) u64 64),(R Z4316 u91 91)⟩,⟨⟨(R u7 Z340 7),Z6830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7812 u44 44),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2825,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z6988 u44 44),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1846,Z3351,Z4978⟩,⟨⟨(R u84 Z1002 84),Z7298,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2077,Z3805,Z5662⟩⟩,⟨⟨⟨Z141,Z6735,Z141,Z141⟩,⟨(R u121 Z1279 121),(R Z7738 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2544 121),Z4456⟩,⟨⟨(R u65 Z415 65),Z6853,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1706,(R Z7843 u44 44),Z1706,Z1706⟩,Z2868,(R (R Z4846 u12 12) u76 76)⟩,⟨⟨Z754,(R Z7034 u116 116),Z754,Z754⟩,Z1894,Z3413,(R (R Z5404 u26 26) u50 50)⟩,⟨⟨Z1041,(R Z7450 u28 28),Z1041,Z1041⟩,(R Z2186 u122 122),Z3886,(R (R Z5781 u42 42) u60 60)⟩⟩,⟨⟨⟨Z265,Z6757,Z265,Z265⟩,⟨Z1461,(R (R Z7759 u28 28) u44 44),Z1461,Z1461⟩,Z2632,Z4696⟩,⟨⟨(R Z488 u76 76),Z6871,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1760,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z4868 u12 12) u76 76) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z7161 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u110 Z1952 110),Z3517,(R (R Z5472 u42 42) u91 91)⟩,⟨⟨Z1082,(R Z7518 u44 44),Z1082,Z1082⟩,(R u110 Z2323 110),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z5815 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16096 ok16096)
