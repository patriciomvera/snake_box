import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33863 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440993) (lf 7674638252865355120666) (lf 155653)) (node (lf 12819095707) (lf 7379517370382741323804) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119008) (lf 15302606948) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000833945388945089052676) (lf 85767544340491) (lf 909835981346619428) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 9150620983040286703660) (lf 15503646887) (lf 15503646887)) (node (lf 12101532530700077023300) (lf 1103492968507588616) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507192090855) (lf 909828288926007304) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013723795) (lf 13422362635) (lf 7453376426261984362564) (lf 12013723795)) (node (lf 1450033) (lf 13691732044) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 1103475377529241626) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 891813890684928012) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805780617) (lf 9150359763266782461976) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361651826838) (lf 8486529204579442917448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 104465416306736) (lf 2023623) (lf 2023623)) (node (lf 3260711) (lf 7010483406417541988374) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3309935) (lf 101165807468576) (lf 1597587)) (node (lf 87046201075363972919787536) (lf 1080949679992766492) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 15705309280) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16376439010) (lf 7231799291609604079624) (lf 16376439010) (lf 16376439010))) (node (node (lf 918828892453707908) (lf 128654403534855) (lf 8781541983078813581350) (lf 918828892453707908)) (node (lf 102816082665643) (lf 7527172400960118521908) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 134702523580428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856716849) (lf 7674737322161552801800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339658901) (lf 688135) (lf 999907975907491910) (lf 99516339658901)) (node (lf 16174686381) (lf 131957100331120) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 1103489671583268896) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 675621314945531924) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 8265042148516679974936) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 1080976068271833164) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 13557497930) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 747680008495218710) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 83571943604235) (lf 909828290536620064) (lf 10000375941)) (node (lf 8264866511433774596240) (lf 15704752156) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8412634141899923931268) (lf 131956831289446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 7010483398720960593928) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 927837191354318982) (lf 12080021515) (lf 7305793455477668479024) (lf 927837191354318982)) (node (lf 24741897609229) (lf 1080983769416859700) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398212802) (lf 1103478675661520916) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007251) (lf 7010438364923710062604) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 15033491552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 1053965470992695360) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 12751192100) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260687) (lf 7674611227969055965204) (lf 3260687) (lf 3260687))) (node (node (lf 1279039888305586188) (lf 8486511163792654336024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1432179870104141854) (lf 126457528238156) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1576312652513787934) (lf 1103492972534120516) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162439) (lf 1071957876451164182) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 119856968171531) (lf 891800694129475616) (lf 79791760533807327459983364)) (node (lf 55528894341157) (lf 109962706092076) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503794375) (lf 81372987424776) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 6494001586253917896712) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10805715081) (lf 1523719) (lf 108864000032838) (lf 10805715081)) (node (lf 3154468903) (lf 8412616117599299239990) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301325) (lf 1103473178237517846) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781943) (lf 7231844329804901122060) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 16107044875) (lf 88520954929301) (lf 88520954929301)) (node (lf 170428463505446) (lf 1053954476413124680) (lf 170428463505446) (lf 170428463505446)) (node (lf 1794259) (lf 114360350015526) (lf 1794259) (lf 1794259)) (node (lf 3244315) (lf 8781541973183208931348) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 15301640276) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 134703731245130) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490125) (lf 936831192845123606) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 101165405372442) (lf 548875)) (node (lf 14966841503) (lf 8486367050803601473564) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 136355147104376) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8781280757807751200776) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 1026906486007955484) (lf 1071965570347876388) (lf 112709673787525)) (node (lf 11879637129) (lf 9150666019036560490540) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077006856) (lf 134699302060040) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132507192058031) (lf 1071957875511640072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1026932874287022156) (lf 8781541999571487998020) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 15705260218) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 1103489671180615706) (lf 14966989007) (lf 14966989007)) (node (lf 1157561459784024256) (lf 7305766414088694906892) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1269787) (lf 1053941279052169240) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 125357748158536) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843401) (lf 111062486171696) (lf 1843401) (lf 1843401)) (node (lf 3244331) (lf 7674566193072293806102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3252619) (lf 936836688792289312) (lf 872488965)) (node (lf 106113677910169) (lf 8412724189696705167388) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042054213) (lf 1053968771943546980) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 675614717875765256) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 819754097288069172) (lf 891813892698193962) (lf 647215)) (node (lf 129205167038635) (lf 9150485879449511854132) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 1103490769752735756) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792259289136) (lf 7674755336560062316552) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 702645114753925252) (lf 125358956118027) (lf 999913473465630800) (lf 702645114753925252)) (node (lf 12953460881) (lf 16644522104) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 1103496268653133856) (lf 53331750395921) (lf 53331750395921)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529))) (node (node (lf 981886983952629915) (lf 1053954473191899160) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276699) (lf 14631403596) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 14899675230) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424567) (lf 7305676347593705472022) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 9060384779) (lf 7305766425083811184672) (lf 1105927)) (node (lf 8265006124671490523280) (lf 9150395803058917769260) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1630279) (lf 16644915320) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 7674566185375712411656) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 891809490222497840) (lf 3288473613)) (node (lf 1351104630041640972) (lf 8486529193584326639668) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1103489670777962516) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 675616916899020812) (lf 2023603) (lf 2023603))) (node (node (lf 12282175639) (lf 1080989262411497483) (lf 12282175639) (lf 12282175639)) (node (lf 20669964324) (lf 1053967670015983680) (lf 20669964324) (lf 20669964324)) (node (lf 123709085556881) (lf 13959299108) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227925) (lf 891813891221798932) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 8486529178191163850776) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 9150666036628746534988) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195679) (lf 1103503967650562116) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293511) (lf 7453367393773962166294) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004101) (lf 1080947482513244184) (lf 8781559994178788212768) (lf 13490004101)) (node (lf 1368103) (lf 1008900880974118956) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1103469878763061256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 7305658325498614562824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 12886007872) (lf 114361558171728) (lf 14027071633)) (node (lf 7449468967) (lf 8412724203990356328502) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769868) (lf 134702523662358) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 25233924200) (lf 720652913172807692) (lf 25233924200) (lf 25233924200))) (node (node (lf 88520954929289) (lf 8264843990133075312664) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 1026930672914825288) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 130853024677926) (lf 14698569875) (lf 14698569875)) (node (lf 3490077) (lf 1071938082557460500) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 8264916049926136627228) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 15435874388) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 130855843250256) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342673) (lf 720660605190799386) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 7674737332057157451802) (lf 1106053)) (node (lf 35736342732825) (lf 8412616103305648078876) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 16644784248) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 7231790284410349322248) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293049477) (lf 1080949679992307723) (lf 891813892429758502) (lf 95118293049477)) (node (lf 12349472934) (lf 8264961099116549947444) (lf 12349472934) (lf 12349472934)) (node (lf 14027399367) (lf 1103464381473275916) (lf 14027399367) (lf 14027399367)) (node (lf 1080995317913796782) (lf 855758702970912776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190542357) (lf 13690830859) (lf 1071964470836527172) (lf 46731190542357)) (node (lf 11879702701) (lf 1035951072080609376) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 130852219371546) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7674737324360576057356) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 128655343943704) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639129) (lf 1080992566852059208) (lf 12416639129) (lf 12416639129)) (node (lf 1646745) (lf 11812012080) (lf 1646745) (lf 1646745)) (node (lf 3440941) (lf 765694402843934742) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 7674593220167616217120) (lf 1409392645)) (node (lf 123705863938201) (lf 9150593952646429409308) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907571876035) (lf 1080992568731107428) (lf 125907571876035) (lf 125907571876035)) (node (lf 1612345848116068390) (lf 828747002958528520) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 1433745) (lf 98965106884660) (lf 7674737340853250474026) (lf 1433745)) (node (lf 837765199746654370) (lf 119858847711284) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 120410416439491) (lf 9396092940) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419117745) (lf 999873891047030792) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 810733705035423876) (lf 136354072559627) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8855301943827497320592) (lf 112163071557696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901283135817486237712) (lf 10738270240) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 720657311219318804) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236565) (lf 1035911484024717336) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 8486529206778466173004) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305051) (lf 15973417070) (lf 15101305051) (lf 15101305051)) (node (lf 3309887) (lf 7453277321781414592534) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 702645106632753163) (lf 8781505950983259668512) (lf 581639)) (node (lf 2886000675) (lf 119859251085356) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 16443113520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 765686706262540296) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957257) (lf 109963646132296) (lf 909834889216999492) (lf 5435957257)) (node (lf 96768634470540) (lf 8855473082258443518004) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495237412451287052) (lf 1103496267847827476) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108019663920054450) (lf 828747003226963980) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1253401) (lf 1117019160485757030) (lf 1253401) (lf 1253401)) (node (lf 101716973740181) (lf 1117021363334217792) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178546321) (lf 15972810788) (lf 132505178546321) (lf 132505178546321)) (node (lf 3277079) (lf 101165002719252) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682645) (lf 125354526933016) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309471) (lf 1785940) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 1103512763743715396) (lf 14967070879) (lf 14967070879)) (node (lf 3457353) (lf 7453376400973216923670) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7379382255801213173892) (lf 810733703893778460) (lf 891806189405683748) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 128657491591212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1103475376321282056) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139946) (lf 6494019600652427411464) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1543675923) (lf 119860190306376) (lf 7305793463174249873470) (lf 1543675923)) (node (lf 12819243183) (lf 9150666024534118629430) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 1103492969447112726) (lf 5436465227) (lf 5436465227)) (node (lf 17249018041) (lf 7305658327697637818380) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393367) (lf 8855139800492854706200) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 13422461000) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681532436) (lf 1103490771766001706) (lf 186922681532436) (lf 186922681532436)) (node (lf 3277089) (lf 7305604289999667413014) (lf 3277089) (lf 3277089))) (node (node (lf 4228112407) (lf 94568469331996) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 1117024657037197396) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101304993) (lf 5903588682303826657288) (lf 15101304993) (lf 15101304993)) (node (lf 3490133) (lf 7305631313796454940698) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 936833391868379162) (lf 1204359)) (node (lf 53330676293657) (lf 112160655638556) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 8855473106447699329120) (lf 14161600707) (lf 14161600707)) (node (lf 195720049893412) (lf 666607518621007880) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 774704907479523460) (lf 102266124468235) (lf 7305793449980110340134) (lf 774704907479523460)) (node (lf 12349472904) (lf 1008908583192756276) (lf 12349472904) (lf 12349472904)) (node (lf 114912455598217) (lf 134699569938444) (lf 114912455598217) (lf 114912455598217)) (node (lf 1076488969238724782) (lf 8191237149027105013768) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 86321931657363) (lf 126452897726548) (lf 8781560015069509140550) (lf 86321931657363)) (node (lf 16174686383) (lf 1117018064396681316) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297862) (lf 96767761055776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3318163) (lf 675621310382129172) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 1053947876122034200) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 131954818023496) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610379350219) (lf 134703329247300) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 909809593067274262) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 792721502327144480) (lf 4630814725)) (node (lf 106113677861009) (lf 8855464061865049227292) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907571875973) (lf 131956697071716) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 693629116385280008) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695879) (lf 1035926879402246196) (lf 882806693846089776) (lf 1695879)) (node (lf 1053944579064422562) (lf 1080962874132299828) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 981897982156300482) (lf 87970862596116) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1153054011731607728) (lf 6124994649384040972300) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84022336846697872777953286) (lf 1026943869403299936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 128657491755072) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 134701985955876) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293453) (lf 747678908983590932) (lf 3293453) (lf 3293453))) (node (node (lf 10477894764999764770828) (lf 10201235480) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1103503967247908926) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 909828289865531414) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1630343) (lf 900803497418096664) (lf 882793494874718240) (lf 1630343)) (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 16443375696) (lf 13490512067) (lf 13490512067)) (node (lf 66528037642341) (lf 882780298319003656) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 125356808634379) (lf 1071964475802632260) (lf 9731940489)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 1103512760522489876) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 7674539165976971395084) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 136355146424440) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152768102548) (lf 136352327729216) (lf 134152768102548) (lf 134152768102548)) (node (lf 8855378520966094717072) (lf 107763280150566) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3490073) (lf 7453376399873705295892) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489084564) (lf 1117021360649863192) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144030826654) (lf 1035953265466703956) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818512) (lf 1103503967784779846) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293515) (lf 7674755344256643710998) (lf 3293515) (lf 3293515)))) (node (node (node (lf 614411) (lf 900805696441352220) (lf 114361557975076) (lf 614411)) (node (lf 12282290339) (lf 123156845821996) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 1103486371437723656) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 7305703361494888349704) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 7674737351848366751806) (lf 10403094675)) (node (lf 16040452267) (lf 13423296584) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 134700241584150) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 765688909446594572) (lf 2007261) (lf 2007261))) (node (node (lf 101715094446217) (lf 7084324427007554584600) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 14631370824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 130853293113386) (lf 1728663) (lf 1728663)) (node (lf 3309861) (lf 6125039690877872898070) (lf 3309861) (lf 3309861))) (node (node (lf 10805829783) (lf 1053941279320604700) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 1035953273251348580) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821409) (lf 6493884492663606050824) (lf 17248821409) (lf 17248821409)) (node (lf 3277151) (lf 828755800259641370) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 891813891624452122) (lf 286725)) (node (lf 14966579355) (lf 8412535038512355262492) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231053472) (lf 1080990369036763238) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789635) (lf 7674476113383164837896) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 119857237516316) (lf 936857579513495588) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 126455380754476) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101424440460528091144) (lf 1103496267042521096) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507192090831) (lf 936849886690279432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 112159246417996) (lf 7674737355146901635140) (lf 14161207443)) (node (lf 35737416622125) (lf 15704997972) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449862223) (lf 1103478676064174106) (lf 7449862223) (lf 7449862223)) (node (lf 17248952545) (lf 909828289194442764) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416458905) (lf 94568200896536) (lf 12416458905) (lf 12416458905)) (node (lf 9076653868811560468630) (lf 1053967670552854600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 1103489672657010736) (lf 1630359) (lf 1630359)) (node (lf 3309863) (lf 7231844335302459260950) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3342703) (lf 855771894291660832) (lf 1597603)) (node (lf 88521357631641) (lf 1116978477548601372) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 16376438980) (lf 7305586267904576503816) (lf 16376438980) (lf 16376438980))) (node (node (lf 647185) (lf 128654403534859) (lf 936839988938145830) (lf 647185)) (node (lf 129204361732267) (lf 8412616116499787612212) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486230763019452426) (lf 12349177868) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 62129454063665) (lf 8191246156226359771144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 1106004) (lf 8781650087062056714310) (lf 99516071190661)) (node (lf 106114751766673) (lf 1917114) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 107762877497376) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 720657306655916052) (lf 3514795) (lf 3514795))) (node (node (lf 120409073868947) (lf 8855337958876459368472) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 1117004865827668044) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 134704134553680) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 8781397859094644441110) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 85770966892555) (lf 936849888300892192) (lf 13221601413)) (node (lf 8265006124671624773784) (lf 131951865233436) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1026930679425286276) (lf 136354877866086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 7231844327605877866504) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1187857) (lf 900819990092513334) (lf 882802290967740464) (lf 1187857)) (node (lf 26941055082509) (lf 14631206964) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 134702523645972) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 7305586270103599759372) (lf 2007219) (lf 2007219))) (node (node (lf 100615582834835) (lf 15033171979) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824083) (lf 8855446067257749012544) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 134703328296996) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293455) (lf 828759098391920660) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 1053965468308340760) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432179319744348190) (lf 1080992567120494668) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 192420910841886) (lf 111063828348996) (lf 192420910841886) (lf 192420910841886)) (node (lf 3211591) (lf 7453340372176197894166) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 1008889888475185176) (lf 8781541979780278698016) (lf 9740205138888510980100)) (node (lf 55528894275589) (lf 918828887621337132) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893165251) (lf 1103464381204840456) (lf 13893165251) (lf 13893165251)) (node (lf 13282196226605860044872) (lf 828753600028393480) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11879456905) (lf 1523723) (lf 1071965575314260038) (lf 11879456905)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 1103475377260806166) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 7305631306099873546252) (lf 2023607) (lf 2023607))) (node (node (lf 84122774184073) (lf 16644104312) (lf 84122774184073) (lf 84122774184073)) (node (lf 170428463505430) (lf 8855355999663247949896) (lf 170428463505430) (lf 170428463505430)) (node (lf 1728707) (lf 134701315325990) (lf 1728707) (lf 1728707)) (node (lf 3293467) (lf 909808495569223700) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 6641602571436743295004) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 128658296324180) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 134704133898320) (lf 15101321425) (lf 15101321425)) (node (lf 3178833) (lf 8781587010278994346006) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 1071957876719599642) (lf 286739)) (node (lf 8191210140627843104918) (lf 1053947876390469660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 1917146) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 5903624711100845686792) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 1026906483658555403) (lf 114356189265956) (lf 95118293082253)) (node (lf 12416508041) (lf 131952938975276) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 9127657480) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411994831) (lf 7231979435594699227144) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 8191291225207982391364) (lf 1220629)) (node (lf 11215908654132681342992) (lf 131956026589296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 1103490770692259866) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371))) (node (node (lf 10404098780955983101962) (lf 8855247886883911794712) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 8855473093253559795784) (lf 12953526455) (lf 12953526455)) (node (lf 2040033) (lf 1103496269726875696) (lf 2040033) (lf 2040033)) (node (lf 3260715) (lf 8191075027137100775446) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 87967909838880) (lf 1409359877)) (node (lf 123708011454623) (lf 8486511165991677591580) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 5903651732698609958920) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 102266661404683) (lf 101166479114282) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 109963242962996) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 1103496267310956556) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303419363537) (lf 909801898499457032) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 810733705035423890) (lf 126458468032614) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16174817457) (lf 1053952276852965440) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 114359947362336) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913))) (node (node (lf 981886983818403986) (lf 8855355973274968883224) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911211163) (lf 1053965471798001740) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 16443179112) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522871) (lf 7674611229068567592982) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73735) (lf 123154362793995) (lf 7453340377673756033056) (lf 73735)) (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 136355548954736) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 8191075019440519381000) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 1080963975187660854) (lf 8781541988576371720240) (lf 5435957261)) (node (lf 97318390292621) (lf 8855464075059188760628) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 107762072190996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 8781325796003048243212) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 1117018060974129252) (lf 12282159251) (lf 12282159251)) (node (lf 20669964308) (lf 9150611986836148224064) (lf 20669964308) (lf 20669964308)) (node (lf 132505178579089) (lf 134705073340452) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162391) (lf 909828289731313684) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230805) (lf 1053967667331629080) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691372719) (lf 131955086458956) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 122058944790596) (lf 15101321423) (lf 15101321423)) (node (lf 3342663) (lf 7674728322658879438870) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268844169) (lf 1116976279532273688) (lf 8191291205416773091360) (lf 10268844169)) (node (lf 30239724199971) (lf 128654403862572) (lf 30239724199971) (lf 30239724199971)) (node (lf 1646665) (lf 87970057289736) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 7453232278088559411208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 12885426187) (lf 1071971072872398928) (lf 14027202705)) (node (lf 7449600047) (lf 8855446061760190873654) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 1103486372377247766) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3080313) (lf 8781370831999322030092) (lf 3080313) (lf 3080313))) (node (node (lf 101715631349911) (lf 8412417942723020161048) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 128656282910792) (lf 105015777091751) (lf 105015777091751)) (node (lf 22817710148) (lf 1103478677137915946) (lf 22817710148) (lf 22817710148)) (node (lf 3178785) (lf 5903651740395191353366) (lf 3178785) (lf 3178785))) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 131957099724884) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 134705073422430) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391829) (lf 828750302701420570) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 891797395594592282) (lf 1204357)) (node (lf 53328528777241) (lf 8855337961075482624028) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 1053967672163467360) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 7305577260705321746440) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093893) (lf 1116978478555529244) (lf 936849888703545382) (lf 112710479093893)) (node (lf 11812520072) (lf 8412535051706494795828) (lf 11812520072) (lf 11812520072)) (node (lf 114912455614601) (lf 1103466580496564236) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855513644349823500462) (lf 7305793433487435923464) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801155093) (lf 14630420491) (lf 7674755370644922777670) (lf 46732801155093)) (node (lf 106114751783085) (lf 128657894359136) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 134700912115744) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 891789699013197836) (lf 3252619) (lf 3252619))) (node (node (lf 102815008792731) (lf 12483493912) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 1117021363871088712) (lf 16711622839) (lf 16711622839)) (node (lf 2039961) (lf 1103512762401538096) (lf 2039961) (lf 2039961)) (node (lf 3506477) (lf 792716001010810902) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 747685506053357600) (lf 2483134469)) (node (lf 106113677893777) (lf 123155772080156) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 1117021365750136932) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526599) (lf 7010456377123196321800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 98961684070411) (lf 891806191687614506) (lf 1695889)) (node (lf 1053937981860438178) (lf 1026919677798547508) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129206509461699) (lf 1103512759985618956) (lf 129206509461699) (lf 129206509461699)) (node (lf 140753663541456) (lf 1071931485487693832) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237015) (lf 1785863) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1026926274868314176) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 1103512761327796256) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 765693303332306964) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 128653061685272) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 1053967670821290060) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853197) (lf 1103489673596534846) (lf 14832853197) (lf 14832853197)) (node (lf 3326271) (lf 7674638250666331865110) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1122439) (lf 774702707851493400) (lf 7305793446681575456800) (lf 1122439)) (node (lf 11476983971) (lf 128655344107564) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 2007224) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642343) (lf 792708304429416456) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 112162668904459) (lf 936856486981271620) (lf 3288604689)) (node (lf 11611226252) (lf 9150620987438333214772) (lf 11611226252) (lf 11611226252)) (node (lf 114912724082885) (lf 114359142055956) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 7231817308207136849932) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 15436144742) (lf 18143619768341) (lf 18143619768341)) (node (lf 134152768102578) (lf 15705047104) (lf 134152768102578) (lf 134152768102578)) (node (lf 132506252353681) (lf 1103478676869480486) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293463) (lf 1071957876316946452) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 8855473066865280729112) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299327662) (lf 128657893621844) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1008928926708908190) (lf 1103492972668338246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490121) (lf 7674737329858134196246) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 810733698323546123) (lf 93465468026916) (lf 106507)) (node (lf 10847144912192639614982) (lf 14631141420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 1103478674856214536) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857655943338) (lf 7305676339897124077576) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1812111379) (lf 119860189790219) (lf 7674728344649111994430) (lf 1812111379)) (node (lf 16040468655) (lf 105565599203392) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1103496267982045206) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315284664) (lf 828755799320117260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520954912905) (lf 9150287705672744402968) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 1035947774485250120) (lf 105015642841255) (lf 105015642841255)) (node (lf 186922681532436) (lf 1103496269324222506) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178789) (lf 7453178242589612261398) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 810733700471226396) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 16107044948) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709890896033) (lf 630578717038575624) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539285) (lf 7453205266386399789082) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 8781587012478017601562) (lf 1335431)) (node (lf 53330676293649) (lf 1026906483659014172) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 9150621011627589025888) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 5903633718300100444168) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 918820095555379332) (lf 918828887084204043) (lf 882796793409601574) (lf 918820095555379332)) (node (lf 1400875) (lf 12483723316) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 9395535884) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 882780300735184904) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 15704162315) (lf 8191291226307494019142) (lf 99516071190675)) (node (lf 132504104607919) (lf 15302344804) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 134702523744288) (lf 1712209) (lf 1712209)) (node (lf 3326211) (lf 6493929535256949604372) (lf 3326211) (lf 3326211))) (node (node (lf 120409073885339) (lf 8855301930079440338968) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 136352864600136) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 13154844740) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 936831191234150422) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 855785095008075808) (lf 9463472261)) (node (lf 123708011454617) (lf 125354795368476) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311429) (lf 136354743648356) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 720650709586149384) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433759) (lf 1080962874132037643) (lf 891813893100847152) (lf 1433759)) (node (lf 1417261) (lf 1116991671688134708) (lf 1417261) (lf 1417261)) (node (lf 1053955576194228418) (lf 134700106809364) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 140753663295664) (lf 6272568601973985820684) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 10256524826167014998022) (lf 1026943867054456843) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550856883) (lf 14631305280) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 16443179044) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162383) (lf 6494019607249497178132) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635348) (lf 1026940572009267224) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356211759) (lf 1053968770332934220) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832738461) (lf 134702925938750) (lf 14832738461) (lf 14832738461)) (node (lf 3506497) (lf 936849887629803542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 918817891967762443) (lf 7453376406470775062560) (lf 1122313)) (node (lf 15235113123) (lf 1053947877464211500) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 2007144) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454227529) (lf 891787497707962376) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715085) (lf 126456320548966) (lf 909835988728627270) (lf 10805715085)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1103469879702585366) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 720652908609404940) (lf 2040055) (lf 2040055))) (node (node (lf 1261025489527685140) (lf 1917063) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1499191) (lf 918844280784126024) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906966672) (lf 1103490771497566246) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3522841) (lf 7674737328758622568468) (lf 3522841) (lf 3522841))) (node (node (lf 990879889489084556) (lf 15704719384) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 860289795624386718) (lf 128658162090068) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 193520556818464) (lf 134703462809670) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342667) (lf 8191264178321450680342) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 900805692213133323) (lf 12348882980) (lf 1155085)) (node (lf 15503515811) (lf 8855464070661142249516) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1103489669972656136) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 792708308187611144) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 1117002667811340360) (lf 891817186803892286) (lf 12013707411)) (node (lf 12819226791) (lf 112162668970060) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 1103512760656707606) (lf 6375989323) (lf 6375989323)) (node (lf 17181868252) (lf 7305703363693911605260) (lf 17181868252) (lf 17181868252))) (node (node (lf 10268876937) (lf 774702704428941336) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651925158) (lf 8412724213885960978504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827015) (lf 134702523875376) (lf 1827015) (lf 1827015)) (node (lf 3162407) (lf 6272613643467817746454) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 8855247889082935050268) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 128658163056740) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345375905) (lf 828739306377019400) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 7674611231267590848538) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 909828290133966874) (lf 548869)) (node (lf 12819095703) (lf 12483526684) (lf 12819095703) (lf 12819095703)) (node (lf 1153027619828400288) (lf 15436824678) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789603) (lf 8190984947447971807240) (lf 15369789603) (lf 15369789603))) (node (node (lf 86321394720901) (lf 119857236639755) (lf 999907975236206628) (lf 86321394720901)) (node (lf 8486322024707295297670) (lf 1117021361992040492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532526851584983048) (lf 114358336749576) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132507192090799) (lf 999900281473581064) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 112155823800331) (lf 8191246189211708604484) (lf 12013756563)) (node (lf 62126769446959) (lf 131953878499412) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448523) (lf 96767358402586) (lf 14027448523) (lf 14027448523)) (node (lf 17248952513) (lf 936849886958714892) (lf 17248952513) (lf 17248952513))) (node (node (lf 12416393353) (lf 8412526029114077249560) (lf 12416393353) (lf 12416393353)) (node (lf 106115288719541) (lf 8855464086054305038408) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023575) (lf 1103490772168654896) (lf 2023575) (lf 2023575)) (node (lf 3162411) (lf 7305631311597431685142) (lf 3162411) (lf 3162411)))) (node (node (node (lf 873787397950718084) (lf 3457393) (lf 891800691847495712) (lf 873787397950718084)) (node (lf 106113677910173) (lf 10469670940) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412161093) (lf 131956428636256) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 1116987274648551468) (lf 7305703380186586021930) (lf 385055)) (node (lf 102815948431523) (lf 8486403092794760036404) (lf 102815948431523) (lf 102815948431523)) (node (lf 113813212455107) (lf 1103489670241091596) (lf 113813212455107) (lf 113813212455107)) (node (lf 1657386792662138960) (lf 891787499989942280) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516339626117) (lf 688139) (lf 1071965570348154950) (lf 99516339626117)) (node (lf 132504104607917) (lf 1117024661466447984) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 1103490771094913056) (lf 62127843418185) (lf 62127843418185)) (node (lf 3547567) (lf 6125039689778361270292) (lf 3547567) (lf 3547567))) (node (node (lf 837756402579759250) (lf 109961363914776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405433594008) (lf 13690896460) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 13960151120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 6494019608349008805910) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 100064618266635) (lf 999900283084193824) (lf 13221666949)) (node (lf 8265006124671624773776) (lf 136349911810076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878448541828) (lf 1117024664687673456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1071983720075411622) (lf 7305631303900850290696) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140957193) (lf 100064618512438) (lf 7453376415266868084784) (lf 1140957193)) (node (lf 1351106279510458404) (lf 8412724202890844700724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 12349243412) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 7453160222693544607756) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 1035953267681312868) (lf 10268893331) (lf 10268893331)) (node (lf 6863008549520194945170) (lf 123158187999296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724066449) (lf 134703462531108) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326223) (lf 7674638249566820237332) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 8855446045267516456984) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405495) (lf 1117021364139524172) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 1103496271069052996) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 7674701301061115166742) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 1026904286984699928) (lf 7674755349754201849888) (lf 9740205143287027277830)) (node (lf 10773348923200854310916) (lf 112161729380396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 82472499068936) (lf 15503777987) (lf 15503777987)) (node (lf 13282196226605860028488) (lf 7010510420318724866056) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14026940553) (lf 900825487650652224) (lf 936859785516154954) (lf 14026940553)) (node (lf 7449468971) (lf 1026920777310175286) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769924) (lf 1103478675795738646) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2039929) (lf 7453205258689818394636) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 16643981323) (lf 101715094462613) (lf 101715094462613)) (node (lf 170427993604118) (lf 9150503904843137646664) (lf 170427993604118) (lf 170427993604118)) (node (lf 1728659) (lf 11140923430) (lf 1728659) (lf 1728659)) (node (lf 3391773) (lf 936830093333495828) (lf 3391773) (lf 3391773))) (node (node (lf 2214846487) (lf 7084324429206577840156) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 1080990361923141716) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821471) (lf 13959495760) (lf 17248821471) (lf 17248821471)) (node (lf 3211601) (lf 999881587628425238) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 7305793443383040573466) (lf 548899)) (node (lf 1318945) (lf 8855301932278463594524) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 1117024663613931632) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 6124985639985762959368) (lf 15772442819) (lf 15772442819))) (node (node (lf 112710479126669) (lf 1035913685262712860) (lf 7305676356389798494246) (lf 112710479126669)) (node (lf 12416589961) (lf 136350985551916) (lf 12416589961) (lf 12416589961)) (node (lf 13490512069) (lf 1103512759717183496) (lf 13490512069) (lf 13490512069)) (node (lf 131407411994799) (lf 7305766411889671651336) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801122323) (lf 128656551280647) (lf 936856481612562500) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 1786042) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 1103492969715548186) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 882782499758440460) (lf 3187075) (lf 3187075))) (node (node (lf 10404098780955983101962) (lf 9150395792063801491480) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288719513) (lf 9150620998433449492552) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843353) (lf 1103503966308384816) (lf 1843353) (lf 1843353)) (node (lf 3309867) (lf 720658410730946582) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 7231871362397781671968) (lf 2483101701)) (node (lf 88521223381137) (lf 1053965468576776220) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505150469) (lf 9150621013826612281444) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 693629111821877256) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 900818890580885556) (lf 7305766430581369323562) (lf 1187975)) (node (lf 129205167055019) (lf 8855355988668131672116) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 1103503963892465676) (lf 129206375243971) (lf 129206375243971)) (node (lf 141303419363505) (lf 8191291192222633558024) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 810731505810817156) (lf 15705260043) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686353) (lf 109964048269376) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 1103503965234642976) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260681) (lf 7674566191972782178324) (lf 3260681) (lf 3260681))) (node (node (lf 981886983952621714) (lf 112160387203096) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 102816351084699) (lf 9150593979034708475980) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 1507432) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162431) (lf 828759098526138390) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 126452897726475) (lf 7674701306558673305632) (lf 188423)) (node (lf 2617548835) (lf 7379517379178834346028) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 16442785800) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243941) (lf 720650714149552136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 104465953521726) (lf 2214731785)) (node (lf 11812577450) (lf 9150611980239078457396) (lf 11812577450) (lf 11812577450)) (node (lf 12248998395249496195084) (lf 1103490770289606676) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859763) (lf 5903651734897633214476) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 15301640199) (lf 12282224791) (lf 12282224791)) (node (lf 169328347742228) (lf 125357211287616) (lf 169328347742228) (lf 169328347742228)) (node (lf 132506252353737) (lf 16442523684) (lf 132506252353737) (lf 132506252353737)) (node (lf 3211543) (lf 936849887495585812) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230797) (lf 8855464059666025971736) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372703) (lf 136353133035596) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 134703328591940) (lf 15101321375) (lf 15101321375)) (node (lf 3375433) (lf 8191237156723686408214) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13490069641) (lf 10201653272) (lf 936836690403262496) (lf 13490069641)) (node (lf 56628540203047) (lf 1116987273641623596) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 134699301502984) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7674593206973476683784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 918844284206678088) (lf 122058139566174) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 8855464076158700388406) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989720716) (lf 1103489670912180246) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 25233924200) (lf 101164465291276) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805780631) (lf 8486204919017992585240) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 1080973869248577608) (lf 105015777091735) (lf 105015777091735)) (node (lf 22817710100) (lf 96768432144426) (lf 22817710100) (lf 22817710100)) (node (lf 3211553) (lf 828747003898052630) (lf 3211553) (lf 3211553))) (node (node (lf 4228112411) (lf 1053936881274028060) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 136355146301524) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490593) (lf 134706147213416) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424597) (lf 7010483408616565243930) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 8781541976481743814682) (lf 1335429)) (node (lf 53330676293661) (lf 109961632350236) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 9150612004428334268512) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 7674512142180183867400) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835717) (lf 10469212171) (lf 101166210678822) (lf 112711552835717)) (node (lf 12349390984) (lf 918836590645182516) (lf 12349390984) (lf 12349390984)) (node (lf 13490512009) (lf 1103469879031496716) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913600174) (lf 7453367386077380771848) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 46732801187861) (lf 125353386082388) (lf 8191264204709729747014) (lf 46732801187861)) (node (lf 132503030849709) (lf 15033909344) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 1103473178908606496) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 8781541968785162420236) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 8412580072309605793816) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 15705112648) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 130853695766576) (lf 15101141145) (lf 15101141145)) (node (lf 3178801) (lf 101165136379926) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7305676353091263610912) (lf 2483200005)) (node (lf 123705863938193) (lf 8486529180390187106332) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840344261) (lf 15705342052) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 7305604282303086018568) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 119858847449099) (lf 8781541985277836836906) (lf 1302663)) (node (lf 1053944579064430763) (lf 1035926877187506228) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314800843) (lf 1103464382010146836) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541424) (lf 5903633720499123699724) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 30238247673875) (lf 1785991) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 128655746039872) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 134701314785316) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195149) (lf 792714901499183124) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1080947480969510936) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 8855464088253328293964) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853149) (lf 1103490773108179006) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 810731504870522904) (lf 7674728328156437577760) (lf 1237127)) (node (lf 12013854883) (lf 12483657772) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 16443228222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243913) (lf 101164196855816) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436088337) (lf 12482936843) (lf 999906881764573252) (lf 5436088337)) (node (lf 11812577420) (lf 126455917625396) (lf 11812577420) (lf 11812577420)) (node (lf 121510062301387) (lf 1103503964429336596) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007269) (lf 7305604284502109274124) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 15435874315) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296319124) (lf 9150666030031676768320) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8855446076609906966728) (lf 96768163708966) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3326231) (lf 7305793440084505690132) (lf 3326231) (lf 3326231))) (node (node (lf 121506572181645) (lf 126454038577176) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327646) (lf 1117015860944044116) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 1103496271203270726) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 8191246163922941165590) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 819740903148535836) (lf 96764002959396) (lf 221195)) (node (lf 10847144912193109417990) (lf 1053965469650518060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 134702523547656) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207784521898) (lf 7674611221371986198536) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812127763) (lf 1008916276754251848) (lf 882809987549134910) (lf 1812127763)) (node (lf 11745452199) (lf 12886425664) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 114359276273686) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 7305676342096147333132) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349909) (lf 85772107743256) (lf 101715631349909) (lf 101715631349909)) (node (lf 100617327796375) (lf 1080983770759037000) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 114360618450986) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 7674539171474529533974) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 8412526031313100505116) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 16643981396) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821457) (lf 6124949611188743929864) (lf 17248821457) (lf 17248821457)) (node (lf 3162463) (lf 7674566195271317061658) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 747685501624156192) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 1035913683047972892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 675614713312362504) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 918828891648401540) (lf 94563637493771) (lf 7674737338654227218470) (lf 918828891648401540)) (node (lf 10994466657705893576714) (lf 8486367063997741006900) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399305) (lf 1103475376589717516) (lf 14027399305) (lf 14027399305)) (node (lf 62129856913489) (lf 8781532959386884407304) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 131948912214027) (lf 936857581124190278) (lf 99516339626131)) (node (lf 12953460909) (lf 128658297012326) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412365) (lf 12349341728) (lf 53331750412365) (lf 53331750412365)) (node (lf 3350935) (lf 828744804740546580) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776339) (lf 105563317338136) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 1035940071327039564) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 134703463465030) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391797) (lf 7305658333195195957270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 882806692772347936) (lf 10000343173)) (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878649893058) (lf 15705358438) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143297191) (lf 6125039683181291503624) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 1116991672695062580) (lf 101166881767472) (lf 1695903)) (node (lf 26941055131685) (lf 12080283700) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398221003) (lf 1103473178103300116) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2023669) (lf 6493929530858903093260) (lf 2023669) (lf 2023669))) (node (node (lf 10256632912558071889926) (lf 1035951068658057312) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388643) (lf 8412724209487914467392) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595529) (lf 1507364) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211535) (lf 828755799856988180) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635340) (lf 14630977560) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356211743) (lf 8855473095452583051340) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008927827197264028) (lf 1103490773510832196) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 83571944095768) (lf 7674737335355692335136) (lf 40133852274697)) (node (lf 1017911383730471075) (lf 105564659515436) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 13893181639) (lf 1103458883646619656) (lf 13893181639) (lf 13893181639)) (node (lf 66527500738633) (lf 909801896485879816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 15704997899) (lf 936857586492899398) (lf 11879456909)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301381) (lf 134700241027094) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712130743) (lf 828750301761896460) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527685128) (lf 1916939) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638307581975) (lf 8265060189303468556360) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906933904) (lf 1103492970520854566) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162395) (lf 8191246162823429537812) (lf 3162395) (lf 3162395))) (node (node (lf 990878240020267148) (lf 9150666008041444212760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1080989262411497556) (lf 1581121) (lf 1581121)) (node (lf 193520556703776) (lf 1103512763877933126) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391821) (lf 909809595080851478) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217805837) (lf 918820090991050763) (lf 891817184522125348) (lf 42334217805837)) (node (lf 12282355879) (lf 9150611975841031946284) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 1103490769484300296) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143398363182) (lf 882806691161735176) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161191059) (lf 13422362631) (lf 8781541996272953114686) (lf 14161191059)) (node (lf 16040452263) (lf 119860459159628) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 130851950936086) (lf 7449731147) (lf 7449731147)) (node (lf 17249018097) (lf 792710507210866700) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416393365) (lf 8264916047727113371672) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 9150593976835685220424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023647) (lf 12349472816) (lf 2023647) (lf 2023647)) (node (lf 3211559) (lf 6493974572352735019030) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 9150395794262824747036) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 1080989269525135460) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005126304) (lf 7231754255613330292744) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342687) (lf 828759098794573850) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 286731) (lf 3539297) (lf 936849887898239002) (lf 286731)) (node (lf 14966579351) (lf 8412580074508629049372) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 131957100593264) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 630578721601978376) (lf 15772475619) (lf 15772475619))) (node (node (lf 95117487743109) (lf 1008892084880637963) (lf 108858631045156) (lf 95117487743109)) (node (lf 12416589991) (lf 15704883244) (lf 12416589991) (lf 12416589991)) (node (lf 12101532530700077023240) (lf 1103503963624030216) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 132507192058063) (lf 101164197412872) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 119860458258443) (lf 891820485338775620) (lf 14161240211)) (node (lf 35737416605713) (lf 1523796) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 134702523695130) (lf 14027448519) (lf 14027448519)) (node (lf 17248821441) (lf 101164465848332) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 8486313005409049673752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 9150611991234194735176) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568218308758) (lf 108863462883376) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195179) (lf 7453205264187376533526) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3482023) (lf 909815090625413152) (lf 1089541)) (node (lf 123705863954589) (lf 14631010332) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 136354475212896) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 8191029983444245594120) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 11543085067) (lf 792726999885283370) (lf 647199)) (node (lf 129204227498147) (lf 8855337974269622157364) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 107761535320076) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138928) (lf 8781541966586139164680) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 6641530511650192507012) (lf 123159932829707) (lf 8191291228506517274698) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 16107651184) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 108862389141536) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615122) (lf 8265060162915189489688) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911276715) (lf 128657491853388) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 134705074077790) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3359031) (lf 828755799991205910) (lf 3359031) (lf 3359031)))) (node (node (node (lf 882786900221427845) (lf 112159246352395) (lf 101165808025632) (lf 882786900221427845)) (node (lf 8265006124671624741008) (lf 810742496564248620) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1026932878649892996) (lf 16108044400) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108012517094375590) (lf 7453205256490795139080) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 7674737344151785357360) (lf 2214731789)) (node (lf 1351106279510458380) (lf 123157382692916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 1103486372243030036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 7674521151578461880332) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 128658162089995) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 8486529200181396406336) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 134704133701668) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195157) (lf 882806691967041556) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682651) (lf 123155503644696) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691405487) (lf 15705145420) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 114362363281476) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 7305793441184017317910) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778629) (lf 1035911486239457304) (lf 909815092638990368) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 119858310840364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 1103466580228128776) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962059) (lf 7231871349203642138632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 1035933476472012864) (lf 111063023288394) (lf 11879587985)) (node (lf 4228243495) (lf 12214501430) (lf 4228243495) (lf 4228243495)) (node (lf 936861435992506508) (lf 96767089967126) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 25233924200) (lf 7674566187574735667212) (lf 25233924200) (lf 25233924200))) (node (node (lf 10268893333) (lf 6346382606463792283672) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 112163608428616) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 1103512761730449446) (lf 14698569923) (lf 14698569923)) (node (lf 3440925) (lf 999880488116797460) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 774704903452196892) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 1117019159478976596) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1103512764549021776) (lf 15101321377) (lf 15101321377)) (node (lf 3244369) (lf 1071939182069088278) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 105563585773596) (lf 53328528793625) (lf 53328528793625)) (node (lf 13356277955) (lf 16107913328) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 828743704423596040) (lf 15772442787) (lf 15772442787))) (node (node (lf 112711552868493) (lf 128653329661963) (lf 7305703377987562766374) (lf 112711552868493)) (node (lf 101166882275464) (lf 7379517383576880857140) (lf 101166882275464) (lf 101166882275464)) (node (lf 110514274869385) (lf 81373255860236) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796814) (lf 7674701293364533772296) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 29139004497941) (lf 128656551280651) (lf 999906876395864132) (lf 29139004497941)) (node (lf 11216124835161333678096) (lf 1026943872825852000) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 134700510019610) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 7453376395475658784780) (lf 3195139) (lf 3195139))) (node (node (lf 1270031589404983306) (lf 98966247473176) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136902151184567) (lf 126457259802696) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040009) (lf 134701986414640) (lf 2040009) (lf 2040009)) (node (lf 3391789) (lf 8781370837496880168982) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 7305658338692754096160) (lf 4630585349)) (node (lf 106113677893785) (lf 8855446047466539712540) (lf 106113677893785) (lf 106113677893785)) (node (lf 112713432342723) (lf 126459138850916) (lf 112713432342723) (lf 112713432342723)) (node (lf 1612349146718330950) (lf 6125012661583527231496) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 1302673) (lf 900818886352863243) (lf 7453376411968333201450) (lf 1302673)) (node (lf 129205167022243) (lf 112162266251316) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 134699570495500) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507191877809) (lf 936823496263729160) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810733704834072708) (lf 131956025982987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607889) (lf 1053954475876253760) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553310987325458780586000) (lf 134700912672800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 8191075026037589147668) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1026904284635758616) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 123158993305676) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 134706147819630) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 7305703369191469744150) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 702645113813434392) (lf 855771897110446112) (lf 319495)) (node (lf 2885984291) (lf 8264961094718503436332) (lf 2885984291) (lf 2885984291)) (node (lf 12027628456416746422278) (lf 2007076) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755045) (lf 747672307484622856) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 12214255623) (lf 891820490707484740) (lf 3288473609)) (node (lf 96768634470540) (lf 125356405981236) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920104460) (lf 108861583835156) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 15301640203) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 169328347742228) (lf 126456722931776) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 134706147213348) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227927) (lf 999900282278887444) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 9150611964845915668504) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 15705260116) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 13154189380) (lf 14967070927) (lf 14967070927)) (node (lf 3408201) (lf 882787997316579350) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13490135177) (lf 774704900767711243) (lf 8781587015776552484896) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 11543412780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 1103473177297993736) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857656139978) (lf 747672311913824264) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1204243) (lf 109960223162440) (lf 130854232637544) (lf 1204243)) (node (lf 11879702695) (lf 15704965174) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 1103490770423824406) (lf 1695823) (lf 1695823)) (node (lf 141303956299961) (lf 76972793561100) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10268893321) (lf 1053928084912439320) (lf 10268893321) (lf 10268893321)) (node (lf 135802505339063) (lf 1117002666804412488) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922681532436) (lf 1103489672254357546) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244321) (lf 7010456384819777716246) (lf 3244321) (lf 3244321))) (node (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1917012) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305041) (lf 5682227753418909384712) (lf 15101305041) (lf 15101305041)) (node (lf 3473749) (lf 7231844337501482516506) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 7674755346455666966554) (lf 1597573)) (node (lf 53328528744465) (lf 1053954473460334620) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 125359358771296) (lf 13624729795) (lf 13624729795)) (node (lf 195720049893444) (lf 8191020976244990836744) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 112711552966797) (lf 810742494416699403) (lf 1071957877524906022) (lf 112711552966797)) (node (lf 101166882275464) (lf 119859251150900) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027399365) (lf 87970325725196) (lf 14027399365) (lf 14027399365)) (node (lf 1080995317645164718) (lf 7674728314962298044424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83418980732527781374738436) (lf 125351037141003) (lf 909835983359918150) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 128658162794596) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 1103478676466827296) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 909804097522712588) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 8486367048604578218008) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288703129) (lf 9150666034429723279432) (lf 106115288703129) (lf 106115288703129)) (node (lf 136354475868312) (lf 134702926594110) (lf 136354475868312) (lf 136354475868312)) (node (lf 3211569) (lf 891795194289356822) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 7305703374689027883040) (lf 4630683653)) (node (lf 123708011454621) (lf 1053967667600064540) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342661) (lf 9150666049822886068324) (lf 112713432342661) (lf 112713432342661)) (node (lf 127008828350631) (lf 7674539163777948139528) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 1026919677798285323) (lf 909820590197129258) (lf 1433735)) (node (lf 1053944578930204834) (lf 128654940733492) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314768067) (lf 1103469879568367636) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124760752) (lf 675616912335618060) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 30238650343447) (lf 1785867) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 12885590080) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 134701583253540) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 81370840072212) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 1116976278525345816) (lf 18143888187405) (lf 18143888187405)) (node (lf 855786745484361882) (lf 9150611993433217990732) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1103496270666399806) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 891813891356016662) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1368199) (lf 819738704125280280) (lf 8191237162221244547104) (lf 1368199)) (node (lf 15235080355) (lf 864785692092792876) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 16443277380) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755017) (lf 855758700152127496) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219409) (lf 14631256075) (lf 107764488405060) (lf 5436219409)) (node (lf 1433647) (lf 15704948788) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 134700107366420) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 7453178237092054122508) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 131957099724811) (lf 18143619768329) (lf 18143619768329)) (node (lf 134152566751380) (lf 131954281152576) (lf 134152566751380) (lf 134152566751380)) (node (lf 8265082710607389065360) (lf 1103489671985922086) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3408153) (lf 882786897804951572) (lf 3408153) (lf 3408153))) (node (node (lf 720662262378037388) (lf 1080992563630833688) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299262110) (lf 15033172052) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332689952801) (lf 114362497499206) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 891795196571336726) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 102265050595339) (lf 108863999754276) (lf 352267)) (node (lf 88859811120685952352403462) (lf 9150593961442522431532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 12349145096) (lf 57729259986953) (lf 57729259986953)) (node (lf 1071985919098699946) (lf 7231916385199915925512) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 1026930675263766600) (lf 7453376422963449479230) (lf 10134659219)) (node (lf 12819226795) (lf 1117002671233892424) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1103503964563554326) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 7453250294686092181516) (lf 2105565) (lf 2105565))) (node (node (lf 10805780629) (lf 6641602569237720039448) (lf 10805780629) (lf 10805780629)) (node (lf 105015642742935) (lf 1117012567778066504) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 134701583761450) (lf 1728711) (lf 1728711)) (node (lf 3227941) (lf 720658406167543830) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 8486313007608072929308) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695665) (lf 15034171488) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101206689) (lf 6272523563778688778248) (lf 15101206689) (lf 15101206689)) (node (lf 3244383) (lf 101165404815386) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 792721498568949792) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 128653330120732) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 1117021365481701472) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370116) (lf 828744803935240200) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 918828892453732493) (lf 119858310512651) (lf 891803992664358950) (lf 918828892453732493)) (node (lf 1342097980609806346) (lf 105565196386356) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 936859236700815496) (lf 1103478675124649996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856913457) (lf 7453376393276635529224) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321931657349) (lf 136348502523988) (lf 8781587036667273412678) (lf 86321931657349)) (node (lf 11879686289) (lf 15436562534) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 1103486373048336416) (lf 53331750412361) (lf 53331750412361)) (node (lf 3449251) (lf 7674521155976508391444) (lf 3449251) (lf 3449251))) (node (node (lf 120407194820755) (lf 7527172385566955733016) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526425) (lf 128656551346252) (lf 12953526425) (lf 12953526425)) (node (lf 122610245066955) (lf 134703731900490) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 7674593214670058078230) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 891813892027105312) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 1117021360918298652) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 918844288368394372) (lf 9150666050922397696102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 828750301493461000) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695919) (lf 12080701492) (lf 7305766433879904206896) (lf 1695919)) (node (lf 26941055131661) (lf 128657491656756) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173263995074) (lf 1103475377126588436) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007267) (lf 828744804203675660) (lf 2007267) (lf 2007267))) (node (node (lf 10256632915856673923078) (lf 1117015861950873696) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12282388627) (lf 8486511185782886891584) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353743) (lf 134702925594660) (lf 132506252353743) (lf 132506252353743)) (node (lf 3244303) (lf 7305676346494193844244) (lf 3244303) (lf 3244303))) (node (node (lf 1279038238836817932) (lf 8412724187497681911832) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 9150621000632472748108) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 101165136936982) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 83568521052171) (lf 8191246169420499304480) (lf 9739988966106397196292)) (node (lf 55528894275619) (lf 8486403088396713525292) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486189767) (lf 1103463281693196296) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 74773770305544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 131953878499339) (lf 999907981276201030) (lf 14026940557)) (node (lf 7449485359) (lf 12483739702) (lf 7449485359) (lf 7449485359)) (node (lf 114912724033677) (lf 10066624534) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023655) (lf 7010483400919983849484) (lf 2023655) (lf 2023655))) (node (node (lf 1261025489527668744) (lf 1117024657037197319) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1396149973036613654) (lf 8486421118188385828936) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 8855446076609772716176) (lf 1103496269055787046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3195163) (lf 891794097059708948) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489035404) (lf 131951596797976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 1117018059967332436) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 1103496271471706186) (lf 15101321437) (lf 15101321437)) (node (lf 3457357) (lf 8191291199919214952470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 80999653353768227677749252) (lf 85770967351324) (lf 107759119400996) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 125355869110316) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 108860778528776) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648379043718479918) (lf 891813890416492552) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10403111059) (lf 13422878792) (lf 936853183077679166) (lf 10403111059)) (node (lf 16040583343) (lf 128656552181836) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 10335059994) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 882806691430170636) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349897) (lf 1053936881005592600) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 123158724870216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826967) (lf 1103486374122078256) (lf 1826967) (lf 1826967)) (node (lf 3227943) (lf 828750302432985110) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 98966515908636) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231119024) (lf 1117018066544164964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (node (lf 3408225) (lf 7305703371390492999706) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p33863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a0b0c1f900aa05848de418b80ea03cc0d8818aa4f7183401251eb819e47aa0b4c05503f205a40a75279813a16ec0ec527787f21bea93ac589048d1e5e16e80d307be0c2a3c3c7970f0d1e360f692170f1a087290bc1ed009e0d7490b527383fa179c12052718ba649be2b085aca4db03a42ac47b18ff61ec2935c6f707fd1f6e3da87da8ebb20e43ae478380e60324161803300fd1c5e00787170f0549a607881530271499e101925aa4cb07e40605263828604228a3c03f228d498617c8698a4bf18546154271809e09c23a0c05324bd02ae3a080aaa4bf16342c48070a4bb03ac28380c0a4b703ac92cc509018147368e68082a4af0c5c060525586320302929c7c10e4d47468e880aaa35b0b848d652518f861f5e41d87d6a4930bb406047c5864e030239fc0e704811cee055873b0e7e20e441487270f8a4924227524f86ee0f6a926c05705de0302925c47b0a5d491e0f68075248d49260028062a3770d748dd524781ea0d7438952458052020a921c72b0f114906025847508a11f8e3f18530a47f152c060523d81be0b523a2c745015548ee055873b10721c9c03152398096055c09d52378e7602aa8d8d1b104e148c60259230a46b1cac3cc5233819a01960258064a46300b402f522f82ae033416d91baa45b012c8d2522b87be0c3a8eec5d70a6546ee02591dd0ff61e0c137800b000646ea8eec04b0e5e1d4c8ee51d1a3a209d2914c04b02ae04fa3d7c81f0f5d489e8ea8760a387003c05591c30e1d48961798698a44702fc2ae476383da01d43b1522181ee47f23e5c7b50f951d8e1df818b0f621fec3b151cda39a02aa39ec73d0155487e17986b2a43b2adc1f3521ba3f6087290cc72b0e6d485e07a8138a42b0bc41eb429d80ee0a72909c1f703bd1e368ea876e8e731e343fd8738956f20bc3dc4989a422262455b811113f14846908810f0226287a908c9b3022a25ba38bc7fb0e2d483e0b68586a41b11842c347238e461fc2905c55f0bb520be418882e8e871d0c05547eb907a1faa904c1530695481e3278b16a40b151c35c520384020f6a900c50b018147fe28b85d293d703644f551fd80aa08141b6814e8f0b20e43c2477f90521dfa8fdc76f0e5720a439551eb809e47aa8fcc15704391c4e0268712a3ef0e2c1ed51f581d217dc12351f3817a0f6a8f8c3db23df08242c3474fa33a1ba2389c0ab0e7e1c4c3a78140a3db1e1c3cb830c82e700f40b951eb8056017a39ac83b0e69469e8d3830ca3d320ec3c351d1a3a21dfa8f3c2370809477e02791dea39b1cec41c8732946b0324161830c93d700ec04c477b93d627dc1308a348e3b00ec01e81dc8e331f2c055871d0e891c363bd87830e1a1c6439387c92399479639f80aaa39b473403151e390521f128f0c7830ff61f228efc25104e1477602f80010271476e03f830b23b31cd43cbc83b0f2d475e28280c0a3a7474c05551cfa39e02aa8eac8290e9d474e3a791d190521cfa8e7c74122d604e23cdc7190f35473600284508e9720e43a551cb809a00b40668157234b017c05591a50e4d46de8db877aa39307ac09c51c785f60dfa8e2c8390ef51d7e41d875e8f8320e43e051c390761cf28e0c3ef07ad1dae069821d015646943b551bf81561cfc389874f027546f607b814e8ea31d4440f8780a37704e402f91b98e9646de41c87268e8f20ec3a351b58e321e0a8d9c0d5043946c63c180ab0e321d0a8d7c2f7056946b6128826ea35703fc0d651a98616469e0558795234b20e439d482580820262390c0b107b50f56390882487a70f5405d83d28f571aec28586988e4b1c943d5425784aa095c368517f8b7645fa391c7231069468e10985daa34305241bf519f811a13b28cec82d0f3b20f43ce51998dae466238fc82f0e3e1ee41f0519b86020f828ccc33306a9465e36986fd0de5465640187230f760f8a8c9c21907c51e9e41f87a6a3231fac41e87fe8f3f1e7c1f1871f0f71463e2d986faa31b1d9c3f6c8310fd91d663918758a3170ec41d98341056546168c286d0a3131d9c8c3c8310f3d0cbe197831b0181461600f80210c21460e2dd808d046a076a8c0c25b05f20aca8bfc233011a076a8bec6bf227d45ee17b82b0a2f30bd415951778b6612bc27251758bb2157e4178831100115562aa80b30abd187e36a861ea2e7004c010843ea2e30bdc15945fb882e17ea8b7c50d082e13025dfc6d7072a0d4a5ded16f177a193432c8bbe977b2f243278bbca2df2edc5da8653176145b605780b30ba51eb641c87ac82e7014c070817300e145ae40f8750a2d30cd41a95167817200928b2c50f0981458e0c18596a2c31acc35d82f322bf145c060515d8b6e13a28a7d14f0a61456e07080530302126c038515982ee165a3fac8390fe9092605680b50489090e12480af0485455e2f591558a1215728a9c0bb048945460738330a29f1f0441c87e2a29b0bcc34b45fb8a1a12e22f9c5fb0be61bea2f0c5e90bc21bea8a5c6d70c45122e28380590916103c23451438a0e450a8a4c1fd0bd614242e9514780a6039424c8070a28b141425c5143892615728a0c6c1227f16ec37d513d85f20ad289dc253056144e63748619226f20b4404c83d101144d62db86faa26718f4896454f81fa041c0ec453b8a76153c0605131820e069a897c3090d5144b612982f5050944ae292852b1759) (ReplayFast.packedGroup 6 0x1e1c14e538f85b2093c15e829ca6eb14043138450a3a714349ba413f83ca474c09f517b875645ea9c6d33d0bb14e2e1eb83a9257d4e262c4843ea70f461c3dc5385878a0cec1d753838b76025c0ef53818a2e45329bfc8090c314df638086fa826303e40d2412b8262004c095537b8eca1ffa9bcc2f707b14dde06f855aa6eb105c23444478dfa1bea21ec43d002e111a9b9c0df01394dc602184db082210fa9b7c7a506914db6366861ea6d712bc97653699012185a268c42b09a10e5e1cb8358a6cf16cc04b9365833607729b1c14926c31b8c2c3535f8dc60df29aec70506561ad29adc7030df54d663658620a6af1b8c0a4837ca6ab0aa41da53538c0219ba9a8c23708014d3e2d984af0b4d4d362da934b833616a29a4c5dd0abe1baa9a3c60500494d163f888350dd54d0e382832b08094d0636a86faa67f1c1437d533d8ffe4cee3f5856ca67308642ee53378846185a99ac6050c060092999c19b266315842d447c5862a1f12997c6eb265b2adc1f1532b846a089c060532986120b1a993c115037d4c961548670a64705f40ec53218c02188298fc2a9075d4c7603c8073099d4c6e98b8766899f149c267531980ea01cc0dec21503794c5e41786eaa62b14242a980c0a4070bdc1d59202800f013c3e491e3236a47940038270a62701e427e87d4a623036c060530f8b6616b2986c043013517ae07485eaa6171cd43e15309881a11dc983c451260b494c031525983fa03a492c53038e961cca980c02f019e11f403152ff8c0e19ba1dfc7b1077d4bf62dc81dea5f716c42db81a70026026a97cc03b01354bde2e785610b4d4bd60ff80ff034916862d09130a5e702cc05892a10c0e1a52978c3df03ce46f2977c1f106ba04e2976c5610b6217142d352eb834a06a408385a6a3db0af412791eca5d317d437d52a9805a018a93dc69725521a52893c60f24f5444e89384f509fe444a893d12709e64452973c6330c721b423d7c20506da0f623c5c29f0f161ebc1e052e58dae1bea971c60f0ce9488691091dea5c30bc41984419883610643685217a36e09c23a8c35d242e1d4413752df86ba03c48d6875102714b760c18246a5b7491421f52d987f61bea96bc50708d14b56284849d0ab94b4e126923125a346dc13752cf86660d4a966c49500e14b2e39384f50fa94b2602a820501814b1e300861ea4cb015493252c58d621bea961c0c50052017a2f5c5eb04894b060f6818ca57f0f5c1ec833b07694af61e480c0a4b70bc4104925aa57708248af52b9825204c407d8352a56f1a5c34a86070ce94ad6204844ea5671a0c060527d840a015493e52b1843e020439a876ca55f491422152ad84e2003422852ab8a2e4a828afc2ff22bd1d263a48736a553181c32350db8b06436a953d1fb043d1ce61608738a54b141c2ab52a38e4e47aa0eac0df03aa138404d47e38faa1f8a950c2ff0d2d489e09d92270319490e921829ca53f018c94ed1b723594a6e3958062a533145494bc40f08d14a5636b86d307494a4e2fc86faa5230814947c0f7029d4a360f580f502754a2e2a686baa513150c35d51ed85b247b414e528785fe0f5a8edc0f503c6476c39952858e56017a941c1e3036200ac8de528181be137c04e527f881e110a934c05f24bb1c9c3a588208e7300cc127807f0e720a72925d1d50275491e8dc805ea48b105420986d083df07bc3ea51c980be46e48e4524185fe0f6291cc05f246f1c9c3a5813aa3a3032401982c323a148be0748556a3b71d740c647818dc60e0a1c0d1db0f010de61bc86c9070147868f08450a4571d7c0c652218efa47a414f51dd81ea05028edc7af077d474603991daa39b01cc8e651b1809e46c28e5c04f23a11c36028870c907f07948e5483d81a2492a41dc4f523b920e616e922a9063140c2e1482985ce491a413c1e524d1208e02c925c9043079491c481f83ca48ba40ec4f324812066039924480c7012c031405f8096017a030c04b00c109be027826e810701cc041418d80ea06320c7c075031d1146028845080ff01cc03f444f80a2113a22ac05108a9114e028845284e7013c1394277809e09da13ac04f04e9050602681408277013409d413d809a04f209fc04d027d04e60268138894301e4250408180e6020214fc077053d128e03c84a28f5320c43d4480b9062202a3eec83d0fb91e3e41e878e8ecb20f43b2471190521c42402c82910311dde41487768e9320a43a447d5907248da385c8390e151efe41c87d48f7b1efc3de47a58f7e1e923adc7bf0eb5200e40288028fe320143f847e1900a1f823e9c8050fa51da64028768902b209c40a47df904e1f7a3e8c8270fa12036413880c902720fc40947b58f6a208a40dc7b510391ff63da87fc8fd31ed43f447fb8ff620823fcc7fb10351de63fd87788eeb207c3fc4771903e1dc2387c83b0e1d1c6e41d8774801f1c6c00747158e2a003a388c711001d1c3e387800e8e171c2c00751bd819a012c8de51ad809e46b28e4c0f5009a47220c5c1e30315450e0729142a2af03a48ab46218daa18821abc6d706ad44ce02b9132850b015c142446980b211a20a7c055029d01c602980708c471b5431143558dae0d521acc6d706b10d4e36b83528de71b4c379416582ca48828b4c6d722d1456e01f915aa25b015c896527d85fe480290dc05503f205ac0a751bda436)) (q (ReplayFast.packedGroup 6 0x14c9138c7f1cfe525e23f90e09fe342a415f90ba8e9306dc3a44ed59daa3fc40da8ee29dab06dc0d88ed498ff11aca2c948718fd52360ab905298ff523463f847f244e016402a949702aa3f5aa4bd22718fe11fc02c8f5ea9275064376548d98fe489c296948d292611fc02c80551fae3d7c0c1802b01e249a48305495805603c4934549388d651642cb54918dbe510aa47c4af0cdd52360be886c827f0d74173813e98ff0164913805318fd522e04b84eca8cb0934a1f522788ea11cc28f852308d6516405c80b500a65194743859702a2489aa44cc890df5489e2e9847308ea014ca2c846b290e3864a3a9465244e458ca38548782fa165a913c1e501e2489c09d8e390e9a168c3eb94811d55521690586eca90749442505481881a12824a5c0b5003244fc0d348a5914a22f4130894aa8ff20b4a3ec79d069151ee1ae91ce98c3014c6304def9bde37c40da8e2a9bdf06dc0d88deea8ef098430e474981021d2408b5473a8d239faa2cd463116251642c788ff016a02b40a8824700320044a39947128ea054ca3b812d073a51e602c80531cfe11cc743547780b2014c70c84731c2546468c88572a60f00340019306a8eb016402a80531c5211cc711547380b2015423f84751fae055c830547180b2014c72684731c8951be477811510f151b62d992e4a8d70164a35847508f63d52a35c05900a6384c2368e10a8a301540299450826b04dc09a91c2a8d311d423d90cea8cf1c9c3e0844ea6174c2c040438f8dba0e3c9f5546580b2014ca32912108fe3a8aa32c47508e63ac2a31c6db280951860898572a8bf4dbc30c4e27a46a0c32458d4590b1e22c47135451a88a5144707805500a651760a98e1ea8a30154a2280531c7d5116a22815702b23c72a22cf271c9705547bf48f9a27e2232472ce2502a63852458c0b9016a174c2be86d3288a392c378945d0742463c0a8805900ae0074008843f28be22c4836905d20aa40c4a28862b11de23e4a2188ec9163054402c805502ae22c4472545f80b2014c7248eaf1d423a5c23788e4a8bb02e4056918f0aad511605a857d02a202b412383a11c953e2e0aa8fba9e5f055c8224e278b1e516436d8e271c97054405c80b5015a1bcc9f586fd048e1574a224e278b1e51640a880530da602e4056801900221bc4a2f8e4b1d5a389c2ab913f0251392e1d0815100320044797945b1c953cbe02c80551fca3f547c5847711c9392e0aa81571e5d389e02a80531c4e5174725545f82a202d405683a1048d51760a98e16a8b70e7409654598b2621b2a2bc5b50336076247ac113289d239647a885904322392a2ac35d209d514e0ab81591e3d514682a847d20d9513e1a59187100122c67e984771fc121c643888b0a89b16d437d544b86760e0aa24c05900aa014c7db8e7f02ae40fa9b6d36d06a5511e02b805506660dfaa22c05500a63eec74181572085510e02c80570bfe191aa20c66b0cda1902a1fc2db23611c363868270a87b1b2c367825ca8770ae4a1cc33b076150de126929b85d209c2297c52f25361f9aa1ac03b01b201c2a19d16708d1493e28a84688ff71a2c30386408fb30bec927478989b60b9620884b8853b00cc172824f05821c443c4829c8cfb128433e87fb0fb150c60fa82eb078547760f591dca85f0fac1d7542d81b6071404c542b8ac6107c368542985c209daa13c045088950960e48130a84716cc25392f6a44f07ac07a81b102a6489a996c219265a1bb2a10c23d0a9217f2a0fc5110cce107c25d541da656503aa0dd41b135e25ac0898a1a935f043c08a89aea83726144fa8111156522c6427885d022a2152438c8b110e2044c43f48b18222043c4585419a6d220b2a0bc6e30da1505638386faa82715bca08c7f3069b1e941a6540d82921b8c2c8940ca81f16e42fe438987124662a06c5610b4e474c2c3480d884e197430b47a18f42203430c519da33a0d323d0c7a10699502e0fd9398a813196ca03c42926d150161d093eaa80712bc27554018bfe187a9ffc6f7095213a29fec09705a14fee218843900494fe618086a6a6df4dbc40853f788c2191a90bd21700c54fd60378298a7e7042c2b653f18e024fbe36d86f2a7db1b6437953eb8e021bca9f4c26106994f9e11d8404a7cb10ac30b53e38fe215aa9f0c5bb09d14f7e215856aa7bb0cac35d53db8d021ad29ecc11327a94f5e08a93d586961e949e9c8370dd54f46087834aa79f15b49e6c34b0f4a1fca984c4f926114f2e1b187258dd61c9441b53c9a68a15b29e3c7230ad94f16021809ca787096412d86d0a7831b4412d83b4a77f03ac2ad470b809e093438553bd897613042d99330a77701e427d87d4a773048c1ac53b780824ed606e82cb01394ece10083ab03494ec607393af83f603029d4c0e7226f07f406047db8fb607ec11f81fb07a60e949d483d905ee0ed40e183569717197432c8b8a970b194c32b864f1709242632c861d226e1ba247bd12d052523b647b88ed0852242247bc42b084a23da9d6c6a727570f5441953a9866a0f4a3edc1fb0b16091a007c7db001d4e9e2798475260a114a8f6c6a123d94e9601493a3898e02029d0c63d05094e7e0588246a73b07ac07a818ca737486403f539985ee03029cbc67122dd4e5608281aca37f01348df539384a20a729c8c0e1030201c23c3c6090dc21b4216cc2d90616) (ReplayFast.packedGroup 6 0x318423580b9015a157402c805700aa014c27f82171c22399c7108e9b02fa333c0f9862b1c8650fc73b86af0c8a3a74a51893ca87f18ac16d80d3000e1154004800d287d085e23584ff18c202e405685570aba015c02a8053081211bc70c8e2902fa333c0f98e4d1cde085c35594b2842f016402b80530c8a3a7402482e90c5a24f4433884d08aa478c10b91e4a71300048ef8f5f80b2014c7af52a7a3be000493bc05900a6321493b8e92990b3acc64252779d4211e47524e158002477c02c80531c2a3d7e7ae8e7e9c2b00048ef805900a6318470a8f5f1d263a94029805908f24ba4750510780b2015c835c6df0c8d3d7e8ef80011ebe385600c80110bde16e470a817d02513d7e8ef800118c2014c37d85f51ebe3ace2398eb291db11ac4764f5fa3be000463086fb0bea014c642cc851e7311b474d4e1580a651ac70a4c6180a6006400886d718be05f4096400198c211f40008f391ebe17d42f780591bb61bea7afcf3908d6318423e800123be0164a4f80591ebe02e4056906b0aad3ce6630847d08f6000479c510382ae417e953805e81070b0c0414c618002477c02c8c611eab440c23f91068fb70fac3ed4c6180b2477c00090cf1eaa01547e38dbd08d602e40568c610aae157482f8157199e414a82fc059220e05f493b905f10d5318602c91df0002433c7aa817d00aa3f1c00c80110bee414c0ab8c6124ee516c43552778cae1974433940110c931868ef800102eb01648834001a71211dc23891df289611c48ef81750bee00040ab8d2282eb00040a8847708ea11c48ef846b00aa31847ab817520ab055c7e741759d5a02d4056948320aa05d493b8246a9073ab405c80ad0aba4164667c1752951318602c949e8003477c02c949f23be11c423b800102fa3d5a000c64923be11c423a8477289607cc27f8c61221a210402c80570092426c00090c30d5e1914667911098c3477c238847508ee02e4056846b18c215748864c618b1621ac630885ca89701547e7538988ea11c48ef8dc6a44f4e242ab51df8c9211ac008801d088616fc8858620a39b0fdc37d5129849a09ba885c05900aa1b2c842c6c50b0d41ae0be948720bf1bc4a595057a44e15727efc6cf0e471b242c341d18e4615aa0bac0b5015a07440ba82409f9b02dc05a870707b1000606782db0faa46fc393800100bd3da66ea847b1b793d9e17091de9ec752b484f4eb183e246ea74bc35b07b1385e2db843e999f18b443349358ebe4e72226c2db049a0b0c8e68083089a1cdc3bf82708e9f1d3c1a54915803a004436a84428c93385c324846b00b2014c00e8011199e24542f185f51d0a3a8c0be8eb108de415c74c4915999e385c3248053126a3a5c75886491c2e333c49a8e970bbe179448a4ead8032004436b812c922b014ca444903833650e2476c8ed1206109c48a4e9788d6014c00e801108e611bc74b8ead1d0610fc2f28f64926b24d4667805300b2385c2e28ea2999f385c3248ccf1ec611c423e847b084601647b385e322413d9e02c805500320044a4e911b1fa605f42f3812920ba06bc066815703ca3d9c8414f639c2e192466780591ec6178c7b4817d1f9a437423b90e89f9b016423a94969ed3192470b8ccf1ec617942ef801900224b940964f6582fa52ca7b1c46b00b200740088f631ed211d47b28fcd1fbe415ea59843e9fbf05f40bb90449f9b442c2fb90569ecb17e42fa8f649ed3016400e8011220a437c82f843f02fa17e4a594f639ec6016402a8019002203347b490df1faa05f40f28129035e3d9c8424f6988d611d423b91290bde17d4887801d00224d042214f67a54e48c27b1c46b00b2015400e8019002205447b18443087e04a436a913f0bf217d42f28f6502ae3f5423a8fde9ecb41ac23a905e9ec7016402a8f6308ea44147e385e729193d8e7b1910b1f96179c0ab90549ec7178c2fb8fcd02ae415a7aece8708de39f2630cc610dd93ce602c911c9cc71b8ca254e17999e250249cc79d0695192602c80530c92384c49c8f5b08fe3d7a630c82d0fd615ca49cc649199e01647ae8f5f0bc6516449f86570cba24e2324cccf08d602e4056805718c211d42388477294e3d947ab8f391ece178c2ae85570986134c26e8f630c9224f431694831ed124e649e94911271383639186e6999f175463f8ccf1cc6014c02b8e0d1c2e0164709846b003a00442be8e1908de18ac7088443288652e2731c5d528b2333c235805900a6398ca438e7e91cf086447354a38cf2016402b86270c8a219c10c935d11cd398ea518e629d6711bc74b4e9d9d6611bc74e4e63999e014c743846b00a6333c63f80571cc60074008846f0c5639f4221949129734e3448c54b78dd621aaa5ac5ff0c41251632b865d128952ce00c8011025a04a4a58c6d7227d1f4e3e98834a95f4c4c39354ad85ce46eaa55c24709ba4cfaa54d33f25b9333e6679499294711aca2c9486999f31fc23580b9015a015c667847108ee529c7b28f391eae15742ab84d309ba1a6c2618f6309f21034a4194a31ed1520e35586fa8c93103427c862529061152322c6490d8a1912667c059199d4b7605a80ad25b9529e00e80110daa110c66454a580524692a51c2e90c5a19f2a50cfb502ae40f2a4fd49f08fa11c4870549fa19e11dc86b549da1ba526e23890d2a933015c0298294a44f4b1414b4c7f80b2))) (q (q (ReplayFast.packedGroup 6 0x61c23589150e521cd40a08475005602e405688450aae218c26184df104205d42df88b122ea52da410cf7f077e3afa0bac0010e4e1d2c0788175208a09260f9813a82eb24f4000414180b20504410949f0282000402a805910423edc0aa8d9d02ea00ac23580b9015a438423f90dd0bee155c2ae84c309ba137c78080c500be1ca439a8081035e4cfc124482188d6239c48a8001028205d470b88209c2707cc09c48218306384c02c80571042055407888411cb60fac96e85e71cc611fc84e90c7223647ac0f992369cc7055402c80570092427c88e90c922420b6c06891eb03e64b2a72dc82100b2015c72d909f223a432487d82db01a23ac272dc05900ae11fc84e90c721f20b6c0678eb09043016402a882091cf05d40a0805908d6239c70b8e149c430c241f34e17817202d405681830bee09042ab855d0b7652a2709c8e71c2538567aa847b08fa4472709c3f525ba17c41fa929325b9239e2358059122a239a708c47d1b79342e0f894ac82eb05d4444c0591a4d20867e9847f1fad0c36078888882eb0c34290814108fe05d400080cd0056208468545218baa1482685c05900aa3f5a667c159005631fe0f291bc861b0c340a0800100aa01647e980f102b23186066802b24d124f6078925c82eb0c340a0800102b20334056805900ae015400881af036e06c40ba909d1fa63c4480881e501320aec49e82cb210642c4918824d05c2490a49ec01900aa01647e98057213a431c63f91eb23761c9c87c878527664e4c85841758282016402a847f1fae050423f805900ae427c00081af028211fc49e81b700b205d47894889a4ba47aa40fc5b309d105d605a8019034e0c340a08001015a004404d8099103e0b2c23f847b00b2333c0ba84db18c2421c8598079111105d623f847b02e9333e02c84f509e2318426d85a32209318602c9116903f079400c80b5034a11fc0ac80cd00b231fc40f8ccf18c213c488b481f98fe02b4008809b016a00640d385b303ca11ec0ac80cd00b2136c2d18f692182441437d881f0bae13d48dd835b18c243c47e6884a999f01dc03c90af075646ec87b4c7f80b2006416d82e705c242fc9d990a498c307940ac80cd005601248d2493d83620164809488985c220fa410c1e522051d263ae939c8e2b07940669102861b0c340f2805500b207a47ea8cef028200042f0805500b20564066802b08d602e4056855709863f5c23e8fc700be137c3948ec30e6a0efa186c14100020564066802b08d602e405a80ad00b2006418685570aba130c41087150e9222242dd85b309ba069c76a893d08fa318439b83bf1e2531860ac80cd00564a1249ec05900aa3c2c7e3900d23b60efa444c4c302b20334015805900921bec96286ab111211f402f87270e521cd41df8efb1e2a3c2c16d84d326263c3a444c15900563c4c86483bf243247aa3a4c10b08d6016402a86d50df224546778dbd1952077c07881b70e9210a44444715817202b4235855d0aae016426f84d709c21c54473cdbd08fa376a38ac159019a00ac02c80490df64b14355871505d2239c23e9101295e017a473c2e902b2033402c8049222e432498992a2904302e4056846b0aae050402c800100ae208477884df213211f484f482180aa016402b8f9d01e202e40568557098600ac1df873723aa208238ad10908fa4492186c14100020564066802b0e2a0c32422c5ef25d11c56942876e861b17540a0800102b2033410f80b5035e006402c8001061a3b540d385b1036e016465492e8861b06c40d780b5015a0064008809b0b6e135c18692ed034d0c3602c8d0b25d1050602c8053000239fc0a08e45061a1c5475085ef00a6016463e92e88e2b1754029805900aa388c0f280f102a604ec8ea876f0eaa1ff463e80b5015a035410f81af036e06c46ff8e3525f61bec2f28ea309ea1702186c05300b2015471180011cfe050472281e501e2054c09d91d50ede1d4c3cd916b0e9a11ac38a8ea101aa148410f81af036e0c346ff45218bae31fa186c0d500a6016402a8e2303ca03c40a9813b0ea61e6c8b580571cd202b4024801101320aec4228e73061a0b2c29585211cf2212c16d80aa908b014c02c80551c460794078815302761d348f480571cd20b849c9471580a6016472280b9015a155c2ae869b0e2a211401880371bfe137c749484589861cd4029805900aa388c07880571cd201241df8dff09be3a4c26b830d1d3e39cc2058712861b02b400880990576015c02c80531cd20b2c73c82db01a60c321dfc1b7077d1c56261873500a6016402a8e231c8a03c402b8e69009206bc3248dff09be135c7498e9f006e102c03c8715049a396a389c07704a21c3a324c031077f031c040414180b2014c02a8e2301e2192496e83dd00a6016402a8e2307d63a340f880571cd20fd473c82db06ba05041df87528c93016402980551c4617e407887130b72014c02c86488e27060c02b805900a639a402a8e23016a02b400c9273047e090475183f507d617dc0f98e791d1a3a8416d80d706ba13d441487131c6a211473181a490cf00740088e168c9331f437d4217836e4ac2000c46b017202b402c80530c92477c0008e15254e155c2ae938918c2085c709805300b2333c7228ea502fa015c7348e111eca1aac753862900b2015c32286b5127a219c38288e69c2305f435894b2842f) (ReplayFast.packedGroup 6 0x15401b8053042e1926a3a8e2484931cdc3bb8264842f00dc02a814108ea33d201bc1410c9211c423a8477042e443401b817508d6092470b85f7061b1b4c2cb4249806e000432481551082050423b8471042e03c423580b9015a015c124855d0b2e516482c909b03e613fc066830d237e430c17486af22210926000864902aa050423b84710056085c078846b0baa178c82c80cd10ce0922324c217006e00040ba814108d6014c32481530efa218c28d85f718d22132431c21724ed21760e2809a909b21342378e428efb11ac2cb846b017202b402986d30de2516464285bf0a36155c885910710b91c7e078802b019a48e210bc21708d600dc0ba814100021c7c3be8155122a014c00e8011088610fc431949110b9218e37885970bea17e4724485d80ae014c426885d0c5639b470b8e3c90bb246408888f8909b014c7578e171c991df63be871f042e108c01b885d0b16218c2b5884b8fd61ffc2ee477d806e108c435852110b91c7e00081530c9300dc436452183a21baa110c7eb0ad5085e0a0805308ea11cc645413f80a631aa09dc77d04e102961fc92dc806f05040008175014a00dc10b864908e6015c0298e6f0b1a05040008175014a00dc10b864908e613cc0c1815101e201242c9947103ca0354290813b109624fc8ea813f237e1dbc16d82210cfb1c7c37646498c9211ac0c1815100a639cc261867d18d51c5e3df84a08cfb00c40788e628c93060c0a880f108d6015c02986490e1638046f88df500f213e433e87171bf119f620684f908d639cc261805300ae1c2c6fa8ea31c0e1a6c357862b1c120ba433e464983060544078805700a63aa47368e4909f210340f2813b0eaa1f2c22a862b1d5d085e01b846b003a004410b843e84d71a04322421788d600dc13580a502ea060c0a8800101e2014c26184db109a085c72481e50c91085e0008031014a05d40c18151019651c40f28521042d2136052814100a6380c2398e068e2f0b6c3dd444b8b46069a135c4d31ce500de05281750306054400080f1028211ac05c80ad00a61c5c42688830896079413585570986135c01b8dfd0c9306dc72d8648806f11ac05c80ad0aae135c26181e501e2014c01b846f114a1cd41df8e06908f1b0435e858684d705440c18847089603c42ea85e3128a102401b826b11da1b54422426b83ca014c26184d704d6028c27f82171c0909ae02b8053009224f4730826b1bf124f60f280f100ae014c06982171bea24f4702494583ca015c0298e671cee3a6416d80d309fe46fa441c141014a2134423871702ea060c0a8800101e2015c02980491106251427c894b1cce390c73b8e8b05b60794069947a9297014c2378e4d08de014c73d846f01e2015c029894b1cca0b743dd494b81a60794078805300920b6c8e7835d1d2125160298e5891070504052884d108e05d40c18151000203c402b80530092220c7238e6b1d2a07942048037114a1c3c1268e5c8f7707943dd4883828205d4052884d108e1c5c0c18151000211ac05c80ad00a62514630855709d61bdc37c85bb0b66252c6f7888298c317bc2fa86fb00a61b5463d84eb11d9251627c80f100ae014c4a285e3108a321c6348c6f18e624f60f9893c928b13e423580b9015a014c2ab84e1128a397c0f28e9718c2034c73d4e9780ae014c73d82db1cdd397e0298e4c98c313e48df4945816e02d402b805308de31847338e431cee1bec31581e501a60b6c1f68e972395211e4a2807900a6211c26b8e599d2a11bc755484788d602e405680530aae211c4228849084a31ea4a2c07300a637f42378e06914b1d3409d484d814a49da38bc0a502ea0504000927700a63a8c3578e9d00ae016432283a300a603c402b804906420e6c31188a51cde3a6c72f862d081200dc126884d0e2e50da452c05308de25144528e589d4711ac05c80ad1cf316342ae4c61991211bc63d444b80a6390c2378e4c814b05d40c1814108d611c423b844b18c202943859058814b31840a0847702ea060c02b903318c20504000802b02ea03c423b818302a23ba4052902a9ce70074008843e98c300040a88c6084930794078824923aa1dbc10f81b71e19219e066870b248e0926124910e8e172454433444b828200040ba818302a2318423a847720d902961268073018a48c4393874b238a1c2c09d844b014a09c2630c0f118c124f616d87bb81a646fa388c8030f7505d6000810b02ea51440a88053028211ac02a893d1c3e33a423884751f6a1c447c5493d800205d40aa8f5f00a605d4000815508d60544085945118ea24f4388c0b9016a02b42fb8557295615720bac05302ea1c4449ed4791d051c460a080530e2205d47ae471180a605d402b8c7508d602e4056893d09ba39cc82b426b806201cc07881e5077e031c39b873323aa1c443ea826b027139ce49e84c30002014c0ba846b18ea219c6fd803100aa387c07885f71c7e398e0f283bf1cb7492c39b493d88d602e4056801d0022489a433c0b9015a137c2ab85590e06219c37d4175828211ac05c80ad00b211d423b8175018a0334a4f90e91e0e411c26f85f70aad05d6000802b00be050423b847508d602e405680590e4e1efca4f90e902ea17dc2ab84c309a6439c473c4f9290105d60ba800100aa1c9c3a5814108ea410c7dd88b183ca2086078813a82eb014c000810b00aa)) (q (ReplayFast.packedGroup 6 0xc941664bc586420b325c9c41f0c21212ea018b9310962fba5c9c6fd28f5212ea0186d528960a94391937d15ae47ac5e28a3f022a212ca5a8b9328ea2d425c9d4b5147e045460f821527562566180915e90971b54a258c1f12b21bdc382941116a251e410a8b93084a148c4258572a3d7500c8f5947ba96a0c849d551eb8e46500c56b937d23d62902a3cd3fb0c4547ae37b87050daa512c998818916a604548f58c20a8eb0c949d55471853251ae4a282d4a8b74cf42ee544b8e0650fe2d886faa853141428886b8a82315a40d185a8a8072fbc391937d148230d43918ad7178e4f362158fc6a767141425d53b18c9e1ba29d5c6bb0d6a141493051cba3961e8a9d3d38918914e8619086baa7131bac9c4882ca7370e9c3685393882e143425d53898fd615b42b58115146e10ac50b537d8b6a066c2d48e5f0d8215a420e82a5267e1bec25d8703016602f48b3809103ba076c08f8246a6f70cec1e883ae9ecb0ebc10081a68e473d942d98e5f03424dec2d2937d00aa016405b8723075e4d841ec538786420b42391c5b31cbe016402a85a50e454df67b284a70b66397c0d087c505994dee382832505a2135c35d534b8a0a15724dfc215042226fa8ced19d0dd54d160cb81dca667196432e8aa69427196432e8a12a60f130428284ec932b265450352fb817a0f6297cc21512dd4ba632c865b17254b7e1c58378889b032422652dd800223fa47dc00111f54b2e5cc8c410ca230e2388c71107cd4ac6010801702594a9e2a280c08dff1b4c37f86faa547158c012529ba43a1baa949c22301814a2e1408644a50b08b40965283883e13022b8c57124ef1fc4407524b8a220be49255273883e49a6208861ea4bb096c310524b8572008c26052438cbe1b9a91cc37d246f07fc07f81a6a44f03a42ae51eba63641123cfc79f069547a632c86a6a3bf144434a51dba85613028e7c115042a07028e5c7f10ae1470ea08856c9ea71b643204f4d9ea61a847a651bf822a044c4ba51bb883a008436986db0b0e50ac19d814e9ecb3d946055175822a45d28c6c025068646262b286d0a303161c0a28596a2f315940a59360a2eb08548afc34b270e0f9a55bcab70dd1111e3698446a2771c0c2fe5121a68a15ca888c32305a9443e369937ca20f02ec123455f8abe1bb27b2c5b31eca4cc2882c31d05a9440e21b84eca17f10ec30f4f659646129c4ad8f651f17023c7c550b383ee03024b4c113022a25a284fc0011159426641686e6932b084c4ca508786420b5282fcf4d1e4e175c7a74879800221e2477c00111dd415e08a9045231a15ca822c2150375403608a900ca0270be435a500d842a17749bd81ba9fcf094c17a82b89fcb1b4c37d4fcd892219127e3c1151f434f342b94f9d83ee09127c5c31f05a93da66978deb0bae378a7b2c2a1034203027afc2f90d2914be068852e853b01cc14e48a58a2222927aec0d1274d3d560f892de8ea30b9c3a84aa38a362a8a041c0330105392e0ac8e4a8e27013c3894eb388ee3aca76ac5b328052e2e3278b8a9d630bc49d84eab8b724bea753c70325153a8e0ac92829077035441d483981a620e2731c5b51cc523e627888f890c7080c431444b8406112a052c5f901490efe01883be9d3b16eca4547d9840a1f6230cc64d0c313a6617e93a09d2f08249204e958b6a4cca2f5c1fd0bd5209e02688269033031440c4e8b866a0eba1c4c1210711168610185a083ab01040ea4e7b8cd2460273bc2f52275397672e8e67013939ce25e84bb004610749a582b69cd70a3435b4e67802a005c732c2b3017e12ea731c19b0b5539860cd8e5f8b521b3c1da4e5d816202cc15980230975396e28b8e5985f20302723d1890695385e29385d8859309841644e098ca61ba2703c237281d381603b807304c20b243c891870691380e19d837a9c031b343234dfd83ca37d60ab94ac9be31aa49d586ec8e1b033c3864def8d9e0dfa642c3350761319606f809e8d27144417c866b0d251c36983870c985b145c10485d2971b0944a144b698cb6195432f8c2c954711d470a4a1195462da408a8a10970b193432d865917192e065c38b851701219e014886698c3014c06c915e92970934173826e928b036497c493f840604c249ec60b0049245638286b891f3102c26284a091db0ed41ed48a58cd64ef2441c25322f1219e062939b00bd218e28785a30ba5213607f91fc90831834256866e8e6f16e49ad470b8dbe1902348c20507b11a3e34780bf0d21192615482cc842f010c04c417580ea03d40f591c28283193ca4940378c5a4a6a000c05500a600dc0ba814108d6000410b8c631c36385c324421788d611c4420847700aa219c70b8f8c8003085c02a803702820004085846b041a1cdc238847508ee2104426870b0eee218c7f08055017202b402c80570aba1bec3558ec91f423f9c32281b70c5a2232431c05510c613747e7470b88d611c423b805510ce1c2c7e7486788ee11d4431c0551fc11c5e38b8726909b11ac23b847500aa02e405685571fc11dde2dd81de8e6f014c01b805518c9085e01b81410002085c3bb87369083015448a8cec8eef11dc2f185f700aa1ddc3be81e91fc91df602a8f8c8eef11dc2fb80551f1a11dc238846b00aa1ddc7e780550e163b223bbc159019a00ac2ea81b720bd1cde10b805500a600dc6318844842f) (q (ReplayFast.packedGroup 6 0x10a45b254fb8a9214dc06043a1a9f60e8461a517f8b0e11842cb47a5a7a61e941a4826114e10e861d0917f2aab51fc543517fa2fe0cd456b476381e61d8aaa9c705065e1012a89c6df0da224f6304893c8c17182ca89555183360ec2aa7c38b109555362a193dc90971c1442554f583363a542e89378a2ff302c8bf94f51815552e1ec82ff05f61912a7ac3a117de53d4543954728fe2b5aa7ac19b076216d41d0937903f64e240ec43a1874231228bfc19b076a45c4441819b076a096c01183b1079216d474a85610b9e16b4a7a917f097555261cf9342aa231b8ca885547870e45a2aa2c705227d550e4418292aa4f1b3438553c7a78e1bb2a2cc0d70d420b7c8d34b63885610a45b14b5d885610a45ae53eb81261dda1d0c3a11815462e089834a87430e848c5480b901620021d0c3990b261b6c38086d3033616d474a85610b7e173c2e885ad278251641a193eb22fe03041e383b324920e841ff53eb8976005ca9343998db60e649f55541868645c29cfc5bb088d462e8c58c0aa54f0c24a84518b8da6066c2da918b0db63a542b085cf0b5a4f0425d83350686005ca8385930259462e2da819b0da61b6c74a85610ba216fc987945909564f0419d94eb0126462c953939f03b54f069e09170a54f047c04981dc900f1d6c40345358a6a4a9aa9fc015003e549aa9ec1d92a77076ca9cc041025954de0898fa0aa6b149c99c5533817a155aa98c0bd0ab554be2b18459084154b619a8bbeaa57158c3685529824a0d5aa93c12d2a0d46468c885d8aa4b044c9c6552380860772a90c3a30de5547e9fd861ea6f30ed49bc83b0aa3b0c24353430783064c8a181c307060602aaa8dc2ed075d462e1ec918aaa33143c25d55178a3616fc2ec55158dbe4fdaa89c27b0c8d54461c891a0aa1f0e349ab550d88c21c2aa85c6e127ed542610c83e68fbf1f7c3f7550783b2077406d809caa0b4e144418e03878a380aa81c015004610faa80c03f05252ebe5d7842516fd53f6219861ea9f753f4a7d54ff8b76005c049843b260d07460e886eca9fb066c60554fb8c421b343029170a9f3142425384e490b3000442c54f7a9d60ebaa7ac01b04ba0aac0604aa18a4e14ac55054f38c8e190413f8694a21702d42e9910aa9e3014c02c80ad0172156c24f54ef83f60762a76c3b129d70d041a18024a9d307640ee80db048d4c1e98384eaa9cf0c241f054e585da0acaa71c3af1cf61b42a70c4110975537e36a83410c0a1b42a6ed3851106380e3718e02a9b702ec104918a8f231b5489f42c78f221ee41f083e7077208341d781df053601ec163548d878a4e14371948ca9b304541a54e479c8e070264dc7ed0ad92e4603e8c9a97072e4432c865f17052e46618865d172124261308908a9af053c2c354d5842a176aa69c6990d6d53461448644a99f010406e8098a2e30ed48b883b0a99b1b341d7520ba4161baaa65c10f1c8e06fa0dec07d037953263028620a98f1b7c36854c586760f3c1d754c38a221adaa60c6d306761b7436854bfa9720aca9eec70527b952f61ec83aea9170c04a4553e3a7c6203a8cfc5bb233d46ee2c991ba96c310ac2148b60a977044c2b654b98c0a187aa5bc4290ad552ce215936893f30a044fc434f869e302aa57c2b3075d52b6088898ea68f1af435f8640a44b1fe43e44a69842a29a290fc8131055466e19686baa277188c310843b268d25661dc919a869f0d3c5f7484b86560ffa408d21f0d751c8e91286ba869f1c8c408834f12b2212c52049598b665044253819b1cc216a436586cf0762187c17b84db08760acc0ed89590036502a425c8110b66212c2a3913b0e060d3c36a933f035e52b4998858d034208faa56c0e70d75415e19d900d8dc20dfa425c8110b660d3c36a933f16a62b5c40885b310960d3ca5486d5267e308410a8115035e31245ca93310312164c82b900d0256090c23c8f30a957169436854a9886a188aa53c0bb047d0d3e1a78e95148151fe1309413a8fe1baa9d5c32d01814a160cd93aa92b302340ed928503b90d3e408872315ae16cc9eb834f294e3f94624434f8b6630d45438261069e151c89d820d28250d3e08a94a9069e04548e58429172a3084944821512b152a637e8c48a94f1c1437e8b50a9471bf49c3548d91065232a09c115069e504c3d184230ed213b4a4fc07b038152761958914a92f0be448a54918a8e17f23f9c7f30eb6057aa46c38b1c05522e10683e6a9071b3c1db5255865a49529c3c6dd07261bca408cbef102239849c38a40a80709841a44e618b6a39829c3cad7270e49cc25d85050a22520ca0153878e464e1aa44c42b2825520e37e86b2a8f71bcc14386b4a8eb153435953ab8b524e9e36086fa902320445f7538795ae045461a8bc70856472c9f48a869ccf14440604e6586760f141d849f98dc2380a408ce670e464e1c732881113f23a549d3538982164f224fcce9513f1399e3918e6718924e1e37e93870976008c809c2b305da404a9c3c6fd0a0a4df628886b29ccf1c8c7328811035e4e2456b4e65803e0084732484ba7ae2b5a408ce6724e612ec92e91668e471c8c9be884b1022111c2ce83b3076a0cec9c393ab23d60f629c3c0af017a12ec00b809b270d2046a3a8bee869b0d3440854758e464df45208ad7280704549e48c48a75702c405f831509760b4400b809aa3d7) (ReplayFast.packedGroup 6 0x25cab754458b6a556a703c7071c0d492e335924a98c3082463040838192020a934c5b1288947862da9268889b01442264135809a04d201bc62d23c200dab11c5470d0212eab10c1672b71587e39b83a086470c8414c431386460c4c060561d808a45cc094561b807a01c2b0cc045087d585e0749200ac27043c9ea47238e461aca888c08b222157c605d80bd0d29442e36a910b2b3618843668737290e0d5aaecc097210d442eaf8910b0b2d4dc68e992d709c9484e0a5837ea2174b74909960d29924dc430f86cb0d9a180cb0b93710c3e180c36686cb29924c84909960d004a0464aec861f0b7658340c880ff0c061b1436594012c26139429c92d72215585e012811903325762885c5d3221558560a1837eac2745bc8b28586ac231b3c9af560f86321a2435b5371a4265834a648433004a04642dd95ef0ad20664987937103b95676ac4959cac1b10ec311560b86321a1435b5609811a13a2b03d4eb004a04640cb85652bb1484e36a92130642188c31082d50d9a1b1402192da81b3036404e5605a722077aab6c5b52ad9580e31186210c0610fab00c6cd0d8a0df2affc27904b957f63af8728a427484c31155fb8c761b42afcc23725f9484e90995f18e0616e49a055e1a5da302aa69ce0f1325484e99095f12bc252d490995f92b1a1adc94094d2abf3578490993212be24f14a6955ed84fa1a62a69d4b50daa4cfc31086cd0d8a4b6c01f804505320a4c0ef839104fa534a909d5e12be257b419693c5242557de10483d6a4270c64196832b0daa188436686c525b6004401f804524260e440a4935f2ae2061a909d2132ae6077a909c0c124260772af0d5f72be21b5499f94b50c421b34362860525b6010c01f804505320a4c0ef83a5050a08b405f82fd2bc155b6ab685ad25ee080c06055f7abe20cb49e2832b06321b54a5a86210d9a1b1430292db050a00fc0228295074a060c0ef55f58a0a155aaf9c6e10c8d57c62da95efa642302aaf6c6d50e6e4c841d055eb81fa0772883c0b1220d57a60fb81aca9a755cc91794d2abcf011409655e5867e06b2af1d5a9004957862ab86b6abbf160420c55dd804a065ca7655db8ac61082aecc1450211575ea9985d2abab06b405a8024aa571b8ca9555d385a60b5418a82b8aba307ec9bc545d86661e1aa22c5c52661383ea228e3f28ba383aae7cad50cae2aaaae6c6810ce1462636f9188ab9739dcaae55c9ab1a1adaae3c5d310c6571610483b0a217181488554c38a72530aae1d589282d49a60cc9268a82f1584a0b55c185da0bcc33855bf85da0ac2a99c0af2a6556f6ac686b4ab770cd41aa55b983fe56de07f814e8f6b08040d647b38822009233fc67f0f6a1ecaadac32505a9444e27d9112ab670bdc15c55b1883a12e261fc6cf0d9a30fa3b1c2e30ec556be17f8698a30306440ec81f90211442e36286cb2302442aad6c333282d442e8b3910b004956ae96b924f0d6d56a62da8569033256a4a8c85acab5316d4ab685a9097606648b355a7832a16a2ac5c6bb2b161ad2ad2c6e12b121b42ad1c2ef0c8556862079592ab3f11cc23f8e7eab3b1b8c8c4559b8c421b341a955998cea1a1415855978c421b34301860506ae565608e8024ab270cdc19c8024ab130cf4ac4528180864a02ac8c3690da1563e2c285790da1563605880b30d31562e2858556ab130cfc01255878a12155aac2c1990b59497692e82b8ab071b8c2b2833f0da11e0661685d3040e1e028d0c6e32341560604b93e0aaff05241bc557d82420d62abdd3630b2d55e60a69360aaef2e642918bcaaaeb03ec07e86d0aae702cc05e8246a52708b4949557183f60f5aab7c5bb09d555b62da85a6aad703e40ed52698ad216a272fc5cd029a161a3c8c601055219c43c89269033616d472f83b305fe082495f5269aa8a49a2553caad0a462a9aaa2c2a92887025c16947918c020aa433886750a2255943c886c92ad649a436a82a90c0219d433885112aca1e4436490bf27fa12b4aa294eb28864532ab5d5650daa066c2da8e5f07664cfc95d9443255549a615486010cea19c4288926909714af61e392bcaad316e4a0a4791876a0ebc0c9819b078e030400e84b90f220fc49fe556581160c8c16847a184c21e82ab0c3a12abf559c605555d8dbe190a568c64f0cb22b42aadc19b0b5954fe05880af07b130fe21094ea95532b6432d8aa894e3194461f42c787420b1c38385b92a7e29c436186fa94e329c4605553f87420b1c55fc707157d29c60cd955b2a7d20be1ca9342858f559416383352ad220ba163c2c72aba29c4605555d874239ce3818abf8b724b92538c19b2aba55841da8e7326f120be3d28abe858f55a460395692aca20bc5e78a71074216e4163513984c244e2417d56916710b1e18486eb105a20bcaaf82c6aad3559c1d055578856555aab2c3a12aca3024ab3c5c51d2955962c583a0aac72a241308ad8aa7f0e8438382370b7245c41da81db2a7e00549da8307080955861d085b9033645c400a9507076a220c011953f1d2a171c25d816702fa16b4363837e9ce70e842dc80bd0b9239cc73154db8326536aaafc7eb27e555761d087030336557400d9170aabb16e40cd928507620ed48c185c70b924e623f2c7d70fc955661e783d12ab1556e0cd83b1078e0f24aacc3a1033645c48c1801b0182129c2e38e62aaaf))))) (q (q (q (ReplayFast.packedGroup 6 0xb949d48df508ea393406a84f3065a0a1c8b08e6f040620a471c4df5a5ba1bf4359868310221aec9d48eaf20da03348748df522c24aec103820321fe3f8480c81571bfe422c01691c89bff1aec1ae8287214537d637e919a89b315ec17284d91d66177c88684711d5d177e23a8f3889b31bf435d857b05ca0a3426c90e908da435a26cc46f08e6434a172d2dd0dfa1acc34188110d764eac172911d09b23a9406886fd0d760784103820903fa3f5c87d906102ae43841438f6289b30b9437e86bb051a4382172c6fd0d760b942c980e300e20a3401f90cf08f24372172d2dd0dfa1acc34188110d764ea43408df51d42391423c8e9305ca162c06a85d3185a081c1018e8d1c4638d4b7e80f51cd25bfc1ae84f123ba3a7c3a687890ebe37fc0d992c085cb1bf435d86b310221a0c3408ea125ba4ea472282e509b2080c196916089b349bc257941f0c4210f2172c0d50bbe0b94b7e8e9f1cd213c426c96ff8ba630b410382031d1a388c4148e349beb4b7437e86b30d06204435d93a90d021b4c70a847f20ba033437d85df2dfa427426c85d3185a078410390f91bea3f4a26cc5b3264210f2172c4d90b320b92b7ed321270e0a14b7dc0150046110ab7cc6f709d15bde1408296adeb149c2ee4ff18e0e4b9279ac2c1057e3cd2729c0290cca3fbc40d87309bf311dc70a4df79fe23c026f9cdf71ca637cc15e8df89ca70afc1608e52ade70a2c3234e718936188a700c6c91c01394624c8e6a9bef37dc72882c31ce10dde0108567261e0ddc2d356f185960bc41da820101815bbeb7682a529ed5bb601281a329d95bae25385c70b4d4fde154864905a6037404d48c5991223146f152a185fe19c290cc5112541206690c881895a31afc35e93f695931bd435d48c588ea376a454cad11592194c56548578dae231442b811311512806547811514015ba606880cf1b155b9e9268642adcb03c409e4273849a09cab71c19b1cc918769b7861cadc3135c06f85050ab15b7e1909288adbb0aa49c2545f84c2517ab6dc24d05b609c2aa4c4db08894c2e26f930c8197032cb2384c7261508ee11d9548adb328c408a8bd4adaf208467c56d5807e49fab69c6d524fd5b4605e86f50a124582b67c6d50da62f7c5f8865b16dd5b3636a86d32d8d5b2e3698bf4ad93194c4e64a23931a09844e749fd9446044c4fe56c797be2fc43268be6ad8b19c459156c38da61b5461d56bf8daa5afcb60c6530cb22f62b5fc6d517cb2f743278be4ad7b1bd42a8919aad7703740ef56b98d121ad2b5bc6e107055ad63038670ad6742547df835d21991cfe0fb873ea9c70e5442545a1875a1684a7156b181160b522cfc41d0b3e1302b57d575004924fe987893f0b4d5ab69e182b2ad57033c91856a9808202829fbc28127ed5a9e0708240ab3b56740124e63895e398ab52c291052601bc1d255c5840657120e9c6d503a55a8602596a0ad47033c06980d71c915a8602680511c455a7e1ef82dd23a15a762d885b9034d036601d80d8a95752ac1da444b85520ecc1d786cd020a112c33a55cd8c0e5732b4dc4d700824dcab4cc0f901fa16a2967c387259d5a5e34092fead2b0be4b0b400785b618ac00356938dbe182cb3780249fdf03140314ee185f20ae2769c4270c2d06d676981b503623b82769ced3036e3fba170c28905c1092601982c30492020a915c2ff0d291db6915876cad234f0c158568f84020eac97542e58a1e0b927b7c1e71edd5a3617387d4ad17103427c8450ad1302bc05e8558ad0f1414a70437784060692170c37706e20ff209dc2e102755a160d98033010128ae01f849b00e12826515896d04322822a74d4e903f207628d8c03d025900260708246800f001c2288009001a46c2507d685168a26741098a0ead0b5a145198211138d5a1610c821512e95a0e28184f70bb11c4e329863082771c4c09d5681a86a0a3ab3fc4af261d59f62d485ad0a1e104495e94ecacf7033c7138062acf308bcaa45677acde56248d05675873a4fbaacdc39d2b3559ce3668620acdb0e6cb36567184fe030208dd593004a046c1aa566f8c121194323566da992452c3108355082a011408d8024acd71b2c2d485ad083e5462b34c5b5088d1fce3f98572a8bb1b5ca2e56678c0e190aa14d4290d0619bab32c229079a0ff2b31c31d0c91598625b85a6acbf44b4148565d871a08bc1fe4385870a4662b2dc385259d596619296578e0a100a9bbc4d726ed595602a94ed01fe0092386c2db0e19594e1d886c3227d594615682a10741593e0fb80e923ad59360fb81a483a7074c37d564b838a07dc0d28019262147060fd91c0ac9307240d3523b809648ea925c66b2c92492cb2586c10df216a2b25c6ad05f219ac288924b0572008c8c784baac9332141a7564789f210342275645856a0ac412d866e82d707e40b58240a6070fcc37d4827877e4c0c41356438cd63d7ab20c6010ce158fe0678062ac7b181c992563b833658e636783b0ac6f0e441bc563581ae0f9a47fc00111fd3cbe7de8f2f1d0900de280824d006d47ee33584ba80c3033410e91fb00c158ce238910cac63083490548ff8b2223faa23c6e3070e511ab17c15502a63932b16c05700aa58ae36686c506fd1c963928364ac531c1419286b4ac4f026c16a56258d9a0e0aab7d32505525332458c1531161444e2df9112aab7) (ReplayFast.packedGroup 6 0x139aa33c47126091de63bc84f328cd5c360ed804103b14c169829646a34309e48d052a381fa4a8ab85c39104fa0f2cabf5709a4c256bc1d7570781f2069a615c0db0137010404d4b818dae564c36847898cea0b4c288878896d32e045b48a710cba195c6154a7196d229c461b57058b92293ab81c6bd282929c63098b6914e15c0601182b1056e0be4420496d8c1e575a38cc96d0a021c62b7fc17b0e215bf61cd957c9eef45bc7bb95ccad6b0aa416956878a4e1a92af2c7032269552609291b8a8f30f1473280ff07160df29b8d4c928f14ace340963ca5171c1419286baa3a31a149595137ab260d5a839c6f709d93bf6230928a9df3182423286409443104426049fb9442044408989fa944328840878ab89ccf015c17e8e669ddf143c89b4ebda0e63bf477782bd1df10de617591d08397552407c95e52a9203e4b7e95491d7a072c0e49687024a011400b886306f20a04b5385fb26e212444f156a7ac224d82b43d54910c60de407c80572c2209e4012841726c13af61bc96a72d0e070c75e56a781f2579638393512d6a069aaa4d54906f23af40fb95e4ad0f0de475e81f72d4d5526aa495e5abca4d7aaa4d687071e580405e81f708021bd438295832a925bf60d5833b26bd55261bc80572b0e1e242cb954926be11642fd80932b115a1e38396872d6b07dc2005687a6a21c1c0d3833f06fa10041ff86bd0be24b62af2c33b2bc94d463839350aceb48dc9af566783ee0902b24c0eb22a9589619c811d06ad485e126802d242d4fe6b5a82cd0cf24fe293cd27903ad57ee1548674abaf12bc33a55bf8dee139427595a781be0262ac8c6cd0d8a0dea9d7c2ff275d4b3607c9648a14f06dcb4f5075807a4b32839d073214e0b0483a507385860afc83955878dee077a5c5c2f30d5e0cc25c2c4d726e6005c9d94b8197022e2c5c28b96aa934ddc24f8596aa4b1a3c34b85110ce952b626b809ea8ab024caee544f89524bfa9c7c4db278946e619a8356827304e48dc9230a55b00bc23d8e909d6f012c39d4e9f805a018c3938785271d1de623a8e9084cb09340168e9104ca1de4397427384e600b475b437585b613cc239862b1d3e1f9c8f1877f2559095612a837505094eae0b8814f0af21614ac853a98ab216dc2ae537588ee4dd2910c2512441422e075908aa44b04140839160815702ac900c7750b8547e626084bb0b6616a28dfc3b10571458631b863f0da1457e31a95faa21b144433393bca14713dc17591e4a1170bcc900503982da47d2813c01700e1408e23692b492970d744a5501f8c4a1a5a7f4c8450ab93f5e357855c9f274f0c15c4f778c0e19ac3214f6388fe034427a923a9eab034491d459f8ce2167a79cc7e90ea93b6e07392649d7b0a241fe4eb7a36e018a3eac1e705ba1f52754c07705c64792137c02d1d21002e005826e9d23034403144519d22114274fc0d70d4614ca748d2250cc13a3626996869ceb179c2c34e6f8116077a734c32d0d76039414c4e238b0215dc3684df599ba0b046484ae9819a47e2548ca9105820af475e4a919d6e0afc7c94a47836a26e24f1c4ed008e16ec095497bab124d7a4bbc97712f6279c08989e292f7043c0888a4692ef25ec4b3811512ed293e2da95a693ef16ec272496d88124dd2414cded1bb618b46b1475180861b543a8477b808a04ba3a8c4112a9119a612687508bd717ac314862b1bb917ae6b386271ab5176602196d28aeb1b6422ac6812ccd11361da8201075d0e9e4b68a1d022627da0dad1bf295a27fa064c2770dfa1b6c33486b51bea03240728292819309dc28486d30bc21bf437d95870b66174c10181e10db619a435a8df50b2615d42bf8c2d1cde0b5426a845509ba130c9908681074e176473485eb0af61bcc28d85bf1cea01c4388839d004e113450781b5203e40748128fe91db63ddc8139023019213e441441b596f2388c32886150ef606d47944a019522293c1308ae8889b283c8158f31207216647749061206611345004e758dfa1b6c33486b51bea0a4a737c0df09c2561a334c2770dfa1b4c2f086fb0a121abc07595870b6613542e9866f0ce61b3430795c5064256fa2cccf8d28aa40ca1d3c6fd04ee1b4c2f086fb0aea142496e838f074e1ad4b1480eb065e0c6cac384d50cde19cc36695c52c890e9e36985e10db61bf437d85090d0a1abc73785d10b3616cc917840307b619a42cc83a68cd31b3433488ec874f1b441d386749cdf452461684028bb3164c73782770da61784734851b0b7e26e455e8bd7144a1764087944e9cdf1bf4b3a4e698da617842849669273e575a71cc3210c9138d620886749c47305c4e89525159d37fe0aa8f549beb1a1434085750da6095ca518284971b04140d2471181ca586a341c5d1161909de13b8b790ba21a0a26cc2190e22176a22ad6250da61b44a60833d2b310b96087915e84ef1bf435d84d904ee038c01f859300e109de37e86b310221a042bd82e509b237d46ff847708e61a0c10482031d1e38dcb7e8e6d0c560b9c1ae91dd0ea61d548da87cb171a09dc73a800d0cd6115427c8ea88d071bf435986bb0d06204496e93aa9beb15fc2bd82e51bea11dc2398e249beb15fc2bd82e51bea11d47144dffa5ba1bf435986bb0af60b946fa84751bfe3a4419692ba9bff15ec1728df508ea3a1c96e86fd0d661a0c40886bb0af6)) (q (ReplayFast.packedGroup 6 0x14448fd4b9d834615a408441ef80ea07ba5c6c20107522e32280c0cf00960b7c28091a496bf2d7c5ce84291761389e0678e2726015abe05780bd0ab9545e8bb9517269d59c6029806b2ce14cc6029803d2d5d262e0cf85d1266125c64fd8971022a262a79acf35191d42366218c4b0c9a30ea778cef1211e0afc8464a8195022a243268a7caeaf12d42d585ad25761b2c33b47b583ae077c2da87b4aeab00ac066815900bd591e075855ca4a34944b235753885615c49f2421789d2085c2724ed38ca23b4aaffc2a70c1e57fa931c33f24c55d462348586ae9f149c35451d982920e449af4a358106476451a574d88121de20d5c1ab035208049ab574b88d255e2706c65d1c1a52daba4c435258d5d1e3a588b0948f144425c498d8642188c35d930b05a906d60da8a47131a2892ba2c2a30ce5471e0a5810893fb27f43b749b7ab1226da55dca9b140a045458349fda3aa4a324dbc6e3238e25ea4c6c10f157925ce4b989fd0222043c55d4973936e25cc08a898cae871b34aae5333819a342a554d33315514616798962f1f1906965c6918503495d0652093d717dd5cfe50c93d717495cf62b08f9d048a17442d4573b8f461d64401815f08fe1772b8ac28b07052d06188831f0181270e97c8b41145a08444e1499b938a266c10a8970ae0728e45658bdd27ae30dab7fcbe127ae28eab75d3d515955b3636686c90d9e4f0c7f38ee10c85540ea8185ac835704140d553af81d24ebaa3cc33f28f1443620f910ca453079491445df88e6177a1bbc4ab06ed2ba60f28ae8ad0b031cb4256bf819e0192a10c01f28412176248885c84df11fc1374fd781d63f5ab37c5b72e05408e27990229df31b7c77c507582f641d25c5c0eb171540e60fc9038accb16c4b755643ad7e5b327f7c0291fdd470617891c0a6ef1b7cb3745058a0a4ddab11c5112c85571e1c6966491f316dc47c4c2b839e30aaad6c49d2dfd46ae0ff91aaa617037c98555a98a1e571aab6c5612ad91e0628b8780a8b313dca2c51bb882e46ea0bac04d02e953e63439622a843004cad452ef8dae56b272fc6e31cbd4a162d994f89cb316d494248f98e0e508242ec5072e2920463828810907b19bc33a85151cb11f9606d885c8eff13ec26285d711f21f9441e471182f21c42005d1d50efe002c97744418086104426d8440ae7308049cc573787e21bea6f7c5a322c91b1e3638deea8e751cc86e52f9a5f2084c10c8a0aa5f34be44cc46a78856524a2afc55f234519ee211856a860b0c1433d86a6ae6b0c0428d86a8a68758a49a1928aae67118424f5731822215b2b97c2190bb54eb69d686e8ae5b145c34a572b82224f1aa07c231281d4ebe28593aea4ef49dc30b572985fa0a5aa48c7030b6e5242b93c31d05995c96ae1912d075d09de13b8722ae4710f4221804322b95296039804b018a52927ebc50b1fad5c8619d81052c995c7eab684b501825c762e88a4eae3752d49909261178907560ea92e4a687142c425934301d24eba49fc4af127e15a4094804500823b52b8bc6750cde0be434b57158bee48ba7c8c04508852a467c88a911d75595e1c8838702551866073824684bb0abc12e434d869a1862ae1c2fb050904ee128813aa81b0f1419d9356a62b16cca0652038ac24d3a8fbc26126fd30b6aeb86cb2cfd1c66028871893c70cbcb2b4373a24e19d21a2c2810c76457c12b83448037145c17f82092e2a076c4f181df01f2006c95d83730dae30b4197955323ee4c54076817d236147de28b82ff2e2a08240ed89e3003630b4aa991ff033647da616c3730dea1b5c00d92bb05fe0824b8a81db13c6077c07c8517185a570c43192b709d613a490195e701d60e3420255c38daa1b5ca7d85890b1a3e942764c2d86e61bd400d92bb2e2a278c0ef82ff03b6145c6168863256e480c1c58eac985b1b5c07c820905fe145c2e281ad07564adcb8b84b886e70bfc104971503b6278c1b983db0336505461652f38cb619645cd4b6396c62db42138ba09d5b0ca42024373ae2a076c4f181df01f20f143da801b25761b8c99f92ab25e6505c1b983672cde570c01e829480375c540ed89e303be016402b971504120bfc28b922b23fe066c1ed86e324f61c1400d8ead267d006e02c80570036082417f85170b46066c1ed838d080a58b4af992ab2b5e0c94acc545d8dbe49ea915c58925b9278e17f82092e2a076c74b83d7032e077c4f180112456511c096522b85fe08241eb89e31d2e1b8c02a833b00ae0e441bf49e385fe0824b8a81db07ae066c616851703be0eac0cb922b255656bc38193150df61b5c35f858d025a579c8d886752562278c25c522b85fe0824b8a81db07ae066c6168e970a2e077c1d58197067648ac303867528ba53ec27680450f660a0c12e571983ca087aa2ed5b109725174b8bc58d256148ae17f82092e2a076c1eb819b185a4aec28b81df032e48ac39b93150dae16348d8832d01d95c562da85b9185931fe0ab8c7e9ca711f430a8e52aa3f1b3419f833d2a3d28862878a20ab430164ad05503834a06ac10185a69f4b011495884429f2301ec5488f9105863e92a53c015003e04a2957c0b1294d2ad600f80232a0644ec22149b1824a047449e4987808a4aba1d3c3a71362044408a8986936326c40878ab4ae2712bca479177103e1b34b88c043255d5c3e27685b30982) (q (ReplayFast.packedGroup 6 0x114c3e387f30eea044c45c9447119204dc2e1920a800723a44a08219016a23fc056824700fe02e40d7800102aa003400187730e361f043ae87291fde07bc7968ee703924e747fa41ef800201647488005005a4094279844e801b01fc0aa88e91282086405a88ff015a091c0ae8b77000201640298049003200441a3812d0f3e4a6c9e48f2b1e5a07c417396a3109213cc39d400391d2250410c80b511fe02b4123815d000222240f7800d000609343bc902883df05744a080b511fe02b412388e90432074c03f8155111207bc133862b2055099e5bb80b7224224620f7c941016a23fc056824711d208640e9888916ee00b413381411eba34aa0e9d2dd00b2014c211849e82bb01fc47f800111d202d4056805900ae014c9158941048e08648178e3d02aa3c940ae903103a640b4017974c83a702d447f80ad048e015c0298e3d00b240bc5bb80010032579c8198347203a00b41378f5d0ef21ca4327800d0e36099a0aec94116ee04fe28d9348814b17043fb91e3256a15ba03fc05700aa01fc96e88ff016a02b40ae92751ef101fe47492dd027e074c05180a9014a02dc03f8b770dca02e447f8923000207bc41a875902b600ac0318727238a09d41ad83a511b64f2c19a83b92aa224aa0f7c6eb16ed074e052807f16ee23fc00080b5015a016402a815d2456091c7c2870d0dd64874474415d91d204fc96e40a591d24b7409f92dd11fe02d4056805500a649d470d407fa5ba23a409f8b7711d21bac41b87bd106a1d6441983d5017206bc47f8001016a02b402c8055009200440ad815d005602947c2824723ea179c2ea8fd31faa034427a8e910a5e1c9c394873109861cd43f485330ca6388403f83051d8607bc3f28f70814b248c5bb88e90dd620d43ac815b02ba00ac41b87bd017206bc96e88ff000202d4056805900aa014c00e80110c561df412391f5014a17547f0849f01a213cc748852f0e521cc426187350fd2111429981d31c4201fc764426b80f201d47b9413f843216244a040b9a5ba02dc47f88e9016a02b402c80570032004411f858f0b1204a44a0813f042a02e44a8886b123e04447928f2b0c563cc205cd2dd0b12250409f88e9042a02d405688ff047e000494d86eb105a20d441b876510061ef498c94d50bba0f8c27a80d705ba07d405c413fa5ba163c47f887f112604fc43893c8827f4b742c78893124616244a080b7111a23a447f884f0432482c37588351006177427a88430032004409480b5015a08fc000805900ae01241c3887504d604dc09f815501a23c94795826d0e7504fe05a80ad11fe08fc09f426b816a02b447f823f00b2015c02a8f791f0a18ac7c640b980b2014c6938eb718d502de312826b00ae016432280b9016e51724a9c09705a909ae02c805712b609ac4a94923924621b696e859110d9248e5b9892296f70cd4aa84b7396ee2dcc9c4945096ef2c644b14b758e064b925b9c0b5015a0544915824696db015402981871c1e216258cc58f25b92bde28d8df08d8f58b402a80570d8e4bba554d48f0d964d3a551c64d0c2d293e36795fd14730abc1da4a11808a548a4c5c2a926aa0ecc366833b04124904992463f8da20eb4b48463784721012205c40b1d5e58cc88e45df8cde19d417c969088172a8c2ef8ea487a714e491f429d8daa537c8c642838dea1ad20a2c1810af6051431e8467051209ec14080670c6e18fc0299671004a051c35a935d0dea463491283d30415067637a86b2828b014c033827b033a009413f828900d618dc31f863d0506119c060814508160a748c68e79131619bc4fb8fe7059a03624c5c9eb25fe12167f382cc853b159436186f90b1a460414e440ba662046437c858d053b25148a184e4828b15ec31f863700ce09ec31e8467033a014c035827f01820514012829d272e39dc25c80972dc20a2c2b28b810b260a0ca00817b03021d046d6840b16322c9432d8af68817102c242865f1422417c5bd448594722b2c5ee81152dd5102e5548a130cba19649eb8b6c853b15944c585d1149e16cc4a2419d84f609fc144806b00ce18dc31f863d00a6119c01280c1053a05142429397033e174433893bc828b014c0128145231a06740bd8812853b18f4144829d25fe0b54441429d8c6e0a2c033863d0512164c13d8283280219dc14e82cf970630cc9748c44853b19dc1678053004a03bc75e90d71e0e42ac873907b21de2284205829c90271b0436181088f9b1c1435a47138b6a075e0eb83a10359123e057928e8507123c01f840f00a60a0c3898469017e2ad41424713891e00fc2078482890b0b5473b4483a96a110a141c48f007e0a0c038803f091e09e4b69840f050250cc19f82892b5611a43718423089209a402d85930b1a4b6ca1187130f9a300c24187cf0fa21fac419856b24862f9a241c4850906197c2958c1a8f9b204c60686570f99204e32a87cd890a1f3440986308e272dcc5ba8b771c12487c3894283881e123c01f96d300a602ccac48469050618dc7ed4ed780e601e476b4fdbaa5656727e8cfdb1fa213ec7ea4fdb89fe13e47ed55fd8ad2159c01243ef81ce0fbc1984fedabf614449924f8198963dbe56d93d717e5062e0c595fd2ea93dae24691d283db183c153867083d707b40f581e503e23fb20f6cf6b03c607b47c04f6b9ede3daabacd12d0ce147ee15482d09763) (ReplayFast.packedGroup 6 0x59a45bd898b17362aaca3f8a6087132be403f8c57172a4cfc5968b79269a16a450a81a107122dfc10a8d23048a036c0738ca723f601f45304389a6b601fa14dcb790ac201fc5ca829b0192128a14dc29b087a2dc45c48b6708562e545bc8af90712114c25b859d094614bc00a856f0d9a19b41da456f98ae01fc5ca8af9298215bcae686d9273515be5c791d32b8636fc6ac862b1b9d14be0008a1516ce2e5457c94eb26aa2984050807d194d128e21e8b7117122d9c2158c5700fe2e5457c8b9b02822e3c30395cd0dbe4e6a229c0011b962e5403f8b7915f25a5c2d78dc303460eac27d83730ce6005c9278dbf081a49442514389972a01fc5bc8af90b520eac22395cd173605045c7429b887a2dc45c48b670856315c03f8b7915f216d4b348737269a4cfc5cd8b7f0b7e08242b781410b2e15ec5558b8f0712552a03fc5c116f215845cc8b710a5e2e2403f871b15f22e5414d8b79095e1dcc2258a61142a16fc22987750c0e2e3c32685a1155604543d045a195f22de45ca852f00fe2e645bf8b890e3616fc229829b095e1dcc22587750d8a59fc5308a150da616cc745910f0b422cb4b8982150612455cb248d188eeb59fc36984af0cea523c156863f0a2e1b6434b4773ac765112229cb7f16e22de457c8b9b25e6114ca4293c715560834085811528ae285238dcb9524062de2297cb790b8a14ba386c115278d14be5cc85c10a5d1bfe1cd91688a5f00045bc85b1172a2be45c4852f095e4d3c2d586cb0ace068433a82ad29f65c8c8bb452f96e214bc5b38b9b25e61a9a363c115155514ce37f83ab2cfd0a6e363820905362e545bc8af90e1a180438d85b3095e1bfc299948e8e77145c938471b85362dfc5cc8b67172a1c345b886c70b7e385c3ff87138fd615ac21192c68e1b1b1c14d8b9516f22be403f85b3095e1bfc1d5926e8dff12bcaeb86730c0e4aaa363c29b15f22de45ca827500fe17069908b9484eb4d3c73186cb04e901fe5c48b7116fe2e645b38555087a01fa14dc29b0a5f2de41f9c5b10dfd0a6e5cd852f16fe0a6c55583f30b7e2dc42b7cb7915f24f240858115142a58c4a2b43f396e20a6c555852f17362de457c93c90216045450a8e5928ae0fcc384429b8a5e2e6414d8b71041216fc57c8b7f17362e545bc931708a620045c48e170c022d9c2d984af291e575c299c517075649c214dcb7115f22de45ca8315142a0cd42978b7f17362e6498b845310022e24300827516ce5bd410a8bbf165901ee03d829b265114be5cd852f15562dc45bc8af92792042c08a8113142a269411894568a5f2dc457c8b9517362e6422993211711114e97993c7088b042c8dc43158002066c8dc934d024a293a03fc52700fd09d62d984af2bae5a3c2d541ef96de555c5c3413f800257f4b3080248273000489340b5aa920152056c39d0de5029604591fa80ff10ac6e34059a32a177202bc2a50b76025c02b8413083a13aa02bc0012bba00941d595ea80ab0004730934d054a57f2029d5e903bd01260678138803b000409295948033000404b82d312a60c5419385bb2706077485985392b0212a428784a70032574c8dc834e8033007c15295e880231c0ca3a400381d64932000cb190022000c09f80190002114c09640018002000c2978275063a02d4056801d003200440298049013a1114afc81df26421c4a024d4990092000c29782750b764732029c00304ea0fd4a4c404984ea000c02b805300920fd414a404984ea000c02b805300920fa414a4049815a09d4001831d00021be429781df271e1b5436b8423065604fc02b805500a64b7c024805900fe02e4435886910a62194484885480ff32dc68f835d10ad0166001852f035e0f7402b80530a65000600080030a5e06bc13a832b027e0f7402c805700a600640089499072a0fd41f4838b025a127c28d80a529e216ec311877700fe135c8e6804903de0d74299cd1518de34d40168c7e83df000c13a949907ea0fa4008813f00320e54096800100a6016424f832b014a53c4297877709ae16ec8e68049035e0f7468f8cc7199e31e2024c05900ae0154029804919e2336c65a8cef18c633ac03c84f9019a00ac0ac81e7234a0b9c67040a58002014c02c82752932127c008813f0032000c1ca812d0a5e0c740568541013a57e203fc27500060cac18088cd118e232c32c8df0800304fc2cb813f10b214bc47d81ef000608dc09f805500320044a28810b025a1b1c000944911de230c375882d106a23c43f587590b8a029403f452f8006114c0088019027e049c13a80030a5e21ac44988bd021e23ec29983f50b1225041098cb88a6702d405694510b120902297c8bf027e21c49ea4453872a5262136c409006d04fe4b1858d0b2223bc9e4894104da04fa13ac05700a60a4a136c39f0005099e2db8ff083df000c000839f072a2164456961311e221e446895670b2d074e38391e6827f0004001810b16da0834117920b28de16fc84f813f06a9057671f8e850bae3a0a09fc05900aa3f7a05cc15702a6317a05bc1112ea5029609b8fbd03d2056a03fc5d5000601540298019002202947a7807f1e5d029627f80a480ff08dc094400d8b7a1bea001c86d25ba16244748b771282086409f81d311d2250410c80b511fe02b4123815d00fe2ddc05b800100b2014c0018e491c8a13cc726862b1232)))) (q (q (ReplayFast.packedGroup 6 0x2cb601288cd29f9210e311843310850a7614e837b8dca165a14ec1c1079a0dec37186e522162cb4219843b10aa5324a888391004a09f49ab8565169e55ecafb820907a62e2428b95af0c020a725c4c6b30d6e1bdc1968a4f0642143c10b4b4fa3a6122cad5924f0d660cb419086f7042d2cb631181c093af145cad747ab969e195c596437b8f5610ec219837b0a724f723d5c38d0e0a052430f92c72c020f2c19587ab26b918de05980bd04890f36a5a81c086f721541c6814926ae26dc1e68636838307042c489d683832e3c0e08657171107061bd8b8f185d06f62e991ff0a121aca0c7c6eb106e1ef441a8803105a1d9410c91a30bba4a6c1f184f501ae07d416e91a70fc61cf403e81bd0ebe0704079818e93af448489b89d713a22f849ec9547159d4486890865713ae16445c4513793ae2c6a890c9d706f630ba4ebc37b13ae193c8909137183a2d3c4ea821917d24f6456a83872b76042c99e972f0b7e34746028e95048544de327837b163d449e5bb85aea24316445c7c37b0c9e19745c7409b81360b52872c3c52a9d39a6382850b0d5e15445c0840293af275c89090e507160cac1e683cb0e0a1aec2858e6901814486aa789d6a1cb4d744eb50b38ac25c7284fd6450ce518de382832f0c6e0302845d2b1025616d4a1081952a75417e382832f2d720302819ca3b14fe01f45dc50318d021aca817c53d0aa20302815d73f155d40a615282cc9dfb0f3c1e880c09d5f16cc40f85a701122dda2f7c4e52e2213a222fc7030bde1aca1bdc9d705020dec1c5832b05210dee14089d706f6117c370845515ad24ae37b86b488bf117c495902927b240aa22fc9d70502118477e845f1c021a247578781018201b44eb8a4f05251e062e685d10f013abe75786cb0502117c23091792af2230c5278069052524ae14086e1072224ac033829486f70a04370837aa05b0c84753445f8d0e117c322437b86660e1c1bd502b96e219745f0502993a219744d2437ba2d20dec1bf8205242a0a42812c5430d6d3cae10480c093af275c79586591883193c620501d8b1201fa4ebc9d71e563fc632e807e93af4b3c757860715ae3cac32c828108c23804a888eaf0c0e2fac795865927b2275a7efc2dd2cf53f6e30a919c9fab0cec1e292391cc93ef61c5832907f93dce1e284009ee30cfcb0a4f4fa7b22f72797c5c70b4e599470384b1096a4eca4fcc3c5071627e2795cc390ca630bc32f807f1d5a30d2782c10f2e760d2a777c3cd01813ac642a8b729d5f0a04a854ead8502181ca854ea592b6531a742c56312a108f611e8eac9cb703e40944e1b896e57ea704c8651179372e1cf8d2296f70d2c56b40b583360cd45bd80b51b8f08249bc4dc38d024d726dfc0970b76076a6acc27f07b534ae18e96812209349e38382370805348e38393e69a3f16dc9724d198d161a340604ceb887a110c208915c999f00b438a4ccb8d161fec28692fe992f01f464b4cc7873e2aaa653c3b9265931fe0589152847f02cc05e823e8627064c18940cb8062032a264cebf1f2a0b047d344c5899231fc26384c51dfd31fe86884cb1e05132678290e50992434a029c05303b931aeb9a8e9c98af4e0ca458952988b09eca1e4c1b852a306c1484c3f852a0a4401f8c1b81c601c25f3d5b929d12efe179972897370804a774b99a94e0d5a463c329118d2e1e11e80c09707037404f40018002396a5c0c00121650f4e00083d296ef0004afe4b7380023f6a14ec00105392d060008b4096df0004bab49b7800226da41ec00110792db6000971e963300049d74ab580025ce2555c0012685293e000925486e700041b949e38002547a4d8c001226d25ee0008eee92c7000455a495b80024a8a49ec001127925460009512928300044d8492b800259da491c0011701247e00089e2923300048e849098002515247fc00123ad23ee000908a91e300044bd48ef80025bc2474c0012ddd236e00095a491a30004b7648cd80024cd2465c0012319232600096d0918f000492b48c380025a4a45fc0012d2922f600094f68627000418948b98002585a456c0012cf9224e000964e911b0004b36411b8002046a444c00126e121fe00095e290f30004aee48758002581a438c001252521b60008c3e90d70004ab648698002565a3d9c0010f65219600092bc90b30004ac94857800253ea42ac0012b1114d6000853490a70004aa9484f800253aa424c00129d9210e000913a900300049fd47f78002502a3e2c00124911e8600093988f3f0004758477d80021f123bcc00126211dd6000932a8ee7000492c471b80024aea363c00124b517060009266865f000419740c18002030229dc0010a75009600080248b431b5caf2456fa5d616aa297c001017a5a24a0e44a3820247f214dc0df0ab101fe2e08b790ac22e5403f8b79053612bcb4b8b8f17122be49a7844b084603240a08b9a88970004b3f81a1095e45dc2a583d323a20ab43394389800259fc0d1934f095e0eac1b986732576152c044881e85372dc45c48b79087a0a6c22585610711112e5b3842b172a2de457c85b5142a112c2ce84a308a70aa4a6695fa88972de42da8a15172a2be464283b315560aa408a8a6123964fa21c4cb7116ce10ac62b8b9515f20e242298a150896128e530807d194e02840208ccb23721b1a229caf900fe2e5499f8b790336) (ReplayFast.packedGroup 6 0x704190809b178a1adc16a886924c202f49208b0f090a321496691b88927075422281c106422f148968493052512663278b1e892712745b841d5888a075424c800d16e2026c5e2960f1fce0ae400f846111850756193844516e2126419082d5178a1b5c1978fe72d9a124c32283570d56075224cc445001a0c9c5e2809b0dae0cd48dc82a512823a92193c445001a2dc40e086e506421264b58832689330c84a5a8623178a21b4896928b09320a4a193c44516e20c840e086e50c164a2c193886c890b01540cd85171d2e49841d94327888a0c84305928b16e207043728485088a0c8430586b70d0e2b24945800d013612f4006844506421adc343960f0182064c35d86f72516026c5b88055064e07f49c984bb0822076424f806f211512f625e8b7103821b94b52863b0c7a18d437281c12d4a09ec2c883a50532232c2b1849b0841182e222800d01362dc481683210a3614f430596291556397cad786eb2cb220d410688030bba21fa72fc86524c259641d987e505a12aae222860b22a60034112965916e214f44328321093a0cba305c60b088a1b940e08b71064221b6b52912d05990c9e2da8e69064d182e0e084450c162dc437283210909182e5b8853d088a003404d832703261b7c23090b30c1612f443682050412161c36086cb0ac6232a436c3b1092e21b2193c32103821b94060827f2d49026e0489086801b111400683270136269604782d48137003405980b1088a2dc42a883270d6e1a64564806d0136269472f8293065e2e6431a83351d4a46e24d2cb71088a00342a8928b0b22475a04dc087210d003604d81c1001a02f405f844516e214f494583d906425b7ca6186b70dee1394343842f086e26941908bc51362216489682910736529c09480f9237d26965b8853d088a0c8435b8687038202f405f928b07b21b944d288bd2079269689696a4813711145b8800d0a7a4a2c2c8809a801b11145b8800d01fb52d4a548386801b11141908b71001a2aac04d85430d6e5b7c37b86f5134a2f1493082f917320b540608ee1012a0cd48dc81292b8a03e401080fd23f2457c272849b052540f60e086e5088a0c845b88485890a5a924d2caab025607045b88445001a1b941d28321205a090c14c8a0f1e4e408424d941b0c2a40f204dc44501360c840e082cd225a269204dc4450642479c8eb86d7178a5b3404d51e7888a0c848eb83350137026c1ab51d7888a1b9419081c1074a51c2893c1a1224d47465f78ad729b22902734c1a1198e16ac36795c4998f06842d64aab8b222dc2197c4850525003681683212c524a2c5558cc70e0a55341ca832f22a61a248f591d11dc22194b2c8e6903fa0ec41a786cf0d8616bc00651d1802a589a197c32f2c51472eae29378a33b12342c34b1d844a40ba588c32b1d4d2c3e9038b1c90ff2c3c3278b10888b21fc8ce844523950cbe34c95af01760cba8d2c343234921fe22286eb105a1fac8e58bef0ad615b45208423022a21fa8e5cc3d0c9e30d28d2d17101f246e28d1c1a32a814656037839f171b0cac14c432f8e0a09041974131971a08040988354888b11148ca919d8daa587c5915195888a2c8c1638c34a31b0d4c1ac812510b1454e82f868726b9247e05880af016608cc1ed891e9ab30e845914445948211142c48b70888b35648a98b2322d246341cd833526364f4c50787bd07c60ee41d88189088a06ea8c6cb531ab3454c0e0882f072a538c19581fb1ab12e6619b8b989ab30a448b48d58a2a752d48a98ad6a30324ac93586bb163210128a9d5551869450e43486210d9a54a2759cbc5064244b416a829305220e6ca1a438786420e1c3114c2992a60b54048960296bf10945af4b7180fe2dc461486570dd620b431187eb084615ac7594c298cae19746144eb396e22f8a296c5dd0a5a147c8d34ea1a86a0a4a749cdf91d663a4c23c8ea0a277567c741847721b944de1d2943505313c160958c8e96e352d45b84eb18b62540a0cfcb77033e4c3a72fc6d70dfe0e6c5e296cd06a52ed62128bb4973b0f6c5bfc27f05212dc603f865d1869285649e864293c702cc19849a5a8d60a4a14bc2f3052d2406aba812891fb023c274487fa2962b5a302c29906d60a4a14ec6d5282e181443f41c183824c84a5a829d0ca630f214ec29d03824c84623485381fa579a1e6c4331d610a7614e858903820a74a5a83cd0e06188c9909603007e214c35d86b5052614fcaf6485390a60a7438181c10d664c841e68621283e5782429c1c106320cb4311829d296a4d6429f848b1cbe03021e6c6d52bc90a7614e81c111120f341908623092e1adcb8d85150a2e45e21e6c1c1053a222401083cd11fa532400986e310a62c8a47ec6d50c02560a429c6d507421804465438785aa4c2c1c347ab9372584c51243cda59e0a740e0888902960f3401080132992278c36a812b1d6218045918b9d18150f362c8829c870f4c3406e95c8853b070434d86e522160f3414e8b7110a60e1c50787ab2b9e3c144d288fd142a2dfc480818e9e0b195c4ea8a3d1e0a30721c3c3870666452c31083550c0658624e0ca09042208544e048538e0a0e2c195935d0d7654cc285922f10a52dc60e08b71066622325b8c6e503820f3488595cf2242195c5b893d7142944865f493d714792e3e1009286971354641a74b4fa6161ada197c32f0805)) (q (ReplayFast.packedGroup 6 0x1c86390855893970cd48dc9171008a396a4dac5072c8d26ce0158029191d102e749840a9197232c4d9847f08f239f24d9ce8708f6435a11ec707047926a689d89a892e351cc4b8949b1d0526a674390e908ea43824ccc9e1184e084c52249918a462f224b8d46908da39f24a0c0bf23e5243e074855a921b01147c880210251232e8748e8308fa434a446d36d10ff25041ac4807900e057a2b8c571154521a67e08fbb0d423eb2056c6d901591e962da93408c631dd4b8641358f0e24f446d412192a6510c1768f9280af015c6e5800d0dd220b43ce91d11646015c0908ad7001a1d3c085823128ae302a090c121026a18c402b412196460484434413580ae372c00686e9105a1e74090805715ae21fc09a87a5146e53645ed47a5801a1ba4416879d227227b4a6c8a6a826b04d4006874f021608c4a2b87a517f521fe0908ad7026a21a61d08868826b0034374882d0f3a04d4529412180ae372c0908869801a04de374882d0f3a4742090c13702411dae212807e8243015c00686e9105a1e74090876a902b16d40cd966a8243042c0908b7a8ed70034374883510062c8c605886918411d6629396872dea385c354968305be07a43b546358efa5ac40604387a96a0e1a318d673111918be19090288b4316c45ba4599842629621f2c211137d0d268b2834e81fb3a743d99580816b31ac4a9405795de31145a980b500ae03f409bd55f164503f600686e7106e1ef41d08b2114a626449538b1280af03f48a180fd16a602d400686e7105a202402b8bef186a1a9c5e38953060204dc6f8851b266e3a7209bcb212ace301a02bc05705761b9409b83058dae1c2489f4137801a1b9c41a8803069204dc4e58c31182654d45d94137801a1b9c41b87bd106a200c3ac883307aa205441686a7135224345e18bbb121e2eac1829409026e042c503434993662fac5cf953517a502d605a80fd0c5e0d242cc83e51646188430194c922961684517961923710f96591800d0dce20b43f587650b420f9419a8b99237245c408581890ada06ec10889b28b332c8c00686e7106e1ef431780b50692270c1f183b9048603f47458c85110656e42cc434981fa450c05a80fd1ab20d2458b956717f50d2636b82c72bca00341a48b028c5f0034373882d0fd626643178a0b2e622cd2317c0fd016a450c5a48365858e2c8a09ad403162d03f637283a5119502d64b880b5026a1b5c02b80fd06ca40b4af2800d0dce20b41f28bc70c622f6c4e582110c5d18c640494b317c62e7c7698b6a87cb21fc51b436593862fbc52089db022218d209ac6e5026a52d41f240b5864200343728631026a254c5f780b5162e0d263538afe816b02d40068bfb0d4e2e9a09ac97106420034373882b0f4e20b43ce86e5074a2b5c1a4834b006a0f9484590bd05320a44230849b093a09a487090d721d20d841b2840909e6035c61a895d13b60eec12f813492e30c8400686e7105a1fac3ce899912e2282c9e88ad700ae2f1407e8b49166a1a9c0888b2f167215cca1184291656498481249718dca18c45a48321001a1b9c4168953165e52cc59a40fd81fa3aca436c97113f626d2318d4b522860f92317c635022227421f2c3a5064221b450641378432056c0af85dd0bb604dc06884f51d6e18c4317835d28b20f92845c321226e0b52506c321141915ae212856a8ef34abc3bc4b3d85de0a12517d1a5111103f607e9625111114be05d852e941b0b3416a912d2d01281e8dc8afe937f283410c8a2e932b281c4df89951679167e287859e9daf16d49b243ef85e20fba1bbc5b306ed232605988c89b8f0084a104bcf8c0653f25cec0751dad1e263c48670927f16cc49f4b6d8ac22db250fc02f28cd285e01692f092c700544b147d581a61f52503ca0712d608645144951a1ae438423690e89283011495c487f801a285c3538a1e80af372c5ce86d716460cd48dc887f12825524a21811d00ae25424a0cb9d10fe2c8c8dc952d066a4b3c36b86e51732250419095e505aa02546e34941973a21fc59191b92a5a4b3ca5a86e5128216cc8dc810b179d371e36f812912b603e407b93792b8a45fa4a0c3350dae4b9438489411b8e005c04a8045260d371e36f8129004203e49bc80bd23b616244228f9109c925064a08095008a2d8642284ec95ef0c0457b49418252008407c96991b8e23a243fcb9d164646e419a86d710fe5524222c11d12823a94222895090ff2d84591952d10fd2d86a5a8b60979f00349e38bce96c300345b05087889a52f272fc2d505a60c4415c4dcf8eea07625ced4b51cbd212e425832b17392d8621e8bef186a2d846e7503d8126011a4c3c6d7130e0d5a74bc56112a1397e6e58b23186a0b1c6224dcb8dfe2c8a622c00d18832fbc520972b13b528868b78a210b0d30f6022835896e30cd436b898723712c3e9348b0890ff1624006887e95575bcc24f48f7873621641a948cb801a36b2252c4a529e521fe12189c31a6121a62da945726ca083404885db0b7e0152343c27f03ab57c4b9694d6801b07540068653296a30f231dcc41187118d6375929b105a0c043b2949f05a90e5e09183968c17251447b400d801a311a25ec31d1b95124e10985dc890b1644adc4445854a3112193c50b0d2907560068c470cb230d204dc2db2cf5003604d800d2bb2111204dc44509264a2c0ea8327001a) (q (ReplayFast.packedGroup 6 0x46e05693b902460d4c19b811b1619048e1ca812310fd16f62ef8b2f17bd048e09185bd064251c22dec0ad277223dc2c885bc8fdf2ca458385730fde0f548f48b268b7b0d4c36683950e124b942de84b70cea19bc19c86cf087a108428a913316ea5c5a587c8f716ee00845874ba397ca2fc2252c60922de129259ec299167a0a52091c1230b2602b208dc37702352a8e33a8aa30cdd2cbe2128429176d177e21384291745048e1a986cd0d921b3c056835902462ca41ca8057161a1b5c2ef84b711ed281e8958b2e8be317e42f892e4815b02b42c48e288b5f16a42d78a0726fa47e2714c3950486283c68e4399873242324eec64d13b937ce58d84991651372e4ce8a0f265d325e23690f496a711cc23790f292e3396c9bc488d92e22d4a056d169015a162c1ac888d162f01fc57cc10b15132c6c594865d1511269e02b8c4892e3197c32e89cc90ff015c59440ada2d202b459145d381620a12056c5d306a60d6436786c9066a31ac19192b910fe005c02082d305aa0a8c18f8597192e269c0568b1712e22be258bd15525ae161a4b8c4e723a625c2056c0ad162e41ca4d3c9a715f1325e94796af0b062ce2635c23d286a038c16a4c4588ca5c5a618cc310b2d2cae19a88592e022caa618c6fd27dd301e58f865116352fe6234924f23a602fc84f4bebab9a181c34095ca97c756643374bdd817602bc1984bb5834e4de25c6d5b925220ec249fc9c1132d174e1a986c90ba6465c2cb45d390fe0d6495c803d072a45a41a983370d9a1b2436780fb171a02c405780b30562053c2e9893f0aaa45a414a86711d322ed22e9c5d30ce2161c74c8294976b25c457c4b8d976a2f7405f8b8c97bb0304ae08298976b02ec5c6c33105312cae3668abf10b12c860068c488c770ddc0124399873218ea322cd190c890e561ca859102612c3e25b8eb0872b0e542c481308fb31f6417d91f0960704e45b94abf895a19d2544d3c7160d256e28786728cef183433b48c392b6230c36f8bab0d0f1a1c77c4999896a4bda480ca8d148a266464b8bcc8ca719643298bf890971bdc1fd81da905f3a1c22cd04702ae3efa1ccc6530cb230ba1cac3952cb645a41a98337073220bc19594e303f60a4442595c287332c3c36b839506b20d4c36486cd066e596c4809331026201b48b4845905220e6488282cd039e3f9c89683fd16064a441048a8888b304c41ca83530d92596c1cc8b0f0dae0d64366833712024cc4034806d067245a422c82911cee2afc14282fd2d892afe36686c90d9e09fc55f4b0f961e0e548b48b22961f04c41ca835312021b5c1ac86c90d9a0cdc9988b0f22d20c5c18e833705621b345774399872a04c4480806907312c3e22d8b2a92030e545c6839505320e54b2d831702620d641a9833922d20cdc18e82b1120246340928c07063a0ca418b86c90d9a1b3c22d8abfaa4e075468c8225161e161c38d8203157d2c3eadc9291157f100437b867503b612b404e4a898d921b3c9064901872a596c18b8c0722d20d4c09883390d9a1b24367835908c221fc385849f03aa1a2c9df893f16190e6695c8358847b01c401e835882630e54b2d835302620d6401e8859066e1b24367817322d208f414883fd2b860bec3ec83db08ca47ba11ec13106b200f4071817b00e104c60988abf02620e54abe839504790e1600b86cd0d921b3caed858710c6174c2da84ab2a0d08f69f8859682c32ed45ee4131acb60e5414c831d070a16341ca838502c208f41c2839522d204c4587426794fa196c544423da2d204c493483530d9a1b2436783590dae099c4808017128212e42ef4161862e0e541ac8353070a08f436486cf0e0e10040b0822b1cea03042338c06870b0e549f8965b07090e5e3829180870b2fac1ca8353070a119442c83970b2d0e161c283990e0a51b41ca882f29c607ec8ac95bb0b2e2f8c4a085d287330e141ca8353072a0a6419a8597072e23dc1bb832907322c845844399872a2cd21c2d65b07320e145f5cbeb062e0e546034c13ac3a102a603c353052a0cdc1424385870a11941ca835906a621640918596870b0e142aa94b517f710f45294beb872a0a621c2d46306560e125f1d15906aa1b3c364920e97b74e4cae691d2870b1c141ca84050b2e2f6c0bb838497b71c141ca84050b2e0ffc0fd8bdb07b6250417f922f0d712f6e382840502ee56ea5e9c57d0da12e9e6f98a91174e26cc7ae81551e6a3cfa5e4ce9b21ea416484d8b6526652f0e8c2815902ae3c825ddce23081527164e28e289757181c5d54bb38dbe181c7118646975746247428024974f2e7c0aa8c8f1e8a0afc7a04b9f9d8e3eac15f8fb296fb13948e9840a96f700842214b758dbe4ddc49e892296cb416482a8e9a965f2e5c5b2852716f9268e2028b1907fd2686b178e28933f268c4cf8527134127167f0847b1f9d269e2aa88ca8a4b2cbc4e28525134d2dae26384a096a7277432d89ce967325c403f4b35935201fa597c5230a5626aa595c2891c012c862ae850b108223da58bd6af1fae23fc97f4b13962618a431590e29627424431390969607346413f92ff09660302577d5250ce12a8e17c82b094d729648a695250c1a459a52cc1390ce1294e205807e93f70b6c4fd4a3789aa57d2517c4dd0879283606280cd1db9281e26a93b293f7033c187923500bd04a601080170251) (ReplayFast.packedGroup 6 0x1fc11a8f9112c610f420a84ad108219d4b8b8b2f225a142c14980fd06b108d604c811d024a02b41a88b530dae04e45df4099815a0e741ca89a700fe026411e4129901a1baa04cc0ad073a0e6c1ca8351013200f403880af00fe25c457c4099815a0d441ce812116a60e6c1ca8235050e44b40948041059a01fc04c80a12b4e2cbc2db8b7d088219ca094d12d16d21b5c1688ebd00fe24348968b610252304c4d083af14a904a609494a708d202fc1424235815a0d441ce8395052608d4a6782cb0622421c58b4235815a0e74090829306a22d4c1cd8395046a5ad458b42358dae01fc4868b61046a21146094235846a02ccaef8468846b474c1ac8331017e0bb433b846882432d4c056839b073a0e54090828b0536269c2dc94351766077c1ab8227046a3464ba1429b815a04841ca839d07360a2c4d38bb30bbd048636b82cf053611141aa91b906ae1b3c36485f1024210f22f8c445059e0d541ab86c916a60a6c665843d12a64e0c1138b40888b0a6c22286df130d111636b8b53059e0a6c1aa8445015a10f41cd86cf0d920ce42f888592b421a1c9bb45f1a7d617e489a4445853610f41aa8b53059e16e45b8805306ad0d5614d82cf015a0e6c36b8351024a04747c8896306a9014e19c83370d9a2a8c257805285370b3c5a980ad073a0e5414d8445237201fc43f83570d9216e436b8ccb0be217cc73793830ab117c620585f108ca4bf404889b0888b0e540568b53138a015c1ce8b29015a0b3c14d812506a21b5c22249c586a21b5c3038bbf00fd248e07592e12a360cc214dc0ad072a2d7c1678b5300fe27148dc892306ae0a6c36485070ff5248e30383950dae2eec20586cf0d920cdc2328923008e02144ec829306b25d0a4ecc6071cee3a64338429b86ae0a6c595937324da4bf214dc04701260a6a4e2c0ad059e27141a88607072a1b5c36f86d10ac6276413d801c93b30a4c5c5955c938b02b41a8807f0c0e1b5c5dd44e7817e106ca5742f1866a181c324932505520c7c2268d18859f02b41ce8bc3165246e45a986d7108a02b41cd8335294e24340948395073a2f0c03f8b530dae102c5dd84670aee45843038293059e0cd45c689c505e20ec41d780f929ca2edc2f885bd17910bc6205857b2a7e0bc43cf83d904020cc49de88ef09ce16f45b289d896e31b7c5b84bc3978601fc11ed1b9015a0e741cd823c97871b5c056839b072a01fc02b860706a224345a98bbf908a2eea5d9c3510dae2eca5bac5e316e92edeb878b7f812a00925bac5f70416215a406c82d10122ea44068c0096c316dc5b045dfa372177a4d0d53f08361562247cbc313423862029c48f0086014a5b1c0ad16bf0e744d34b53815a0e741cd859695fb4fcc5e84a8980fe2c1c5948b1b0852015c0a08beb163d1fbe8e98bf900461fba22bc5bd08ae195c5af48c3980e2c1c58d84291652524c58d480f807e01c23a0c03f228e466c0384695a94e3a92304d42b0049177e03f823d940a2c1c11e8a888ba7203c3f894b686a718dc9134297a69613aa11ec1111325075636b86df0c0e1b442b08b0c815b0a5c05685b90dae4d6c1a980ad2afa02b414b81d5231a005c19b85890479123e19c80531656541c04e80af035908f659e8c1b0ba608f2182c6e7060a20b20eac1d506a50d5623288c283ab0a5c2c680ad231a02b414b86df0d9e0ce477c846526ee0bf40ea848f26420d52247c0170dae2cac25688452b010d5600b858908ca1b3c36f85b90dae211437d8bfb0bca1d046358355091e161a14bd169052d12960cd85b50ace12dc2d6416196c6058220dc0bf25f50a5e056829723190d5606c9604852f2c8c14b860d0bbe19ba191c32316a643c423c90f8864743ec64b90fe860b2c6c58394b315f90a5e056918d015a0c1419185150046106c74c84a50c121a548cb86c90db20d54ac6869920ea0a5a34ac39510fd18265f183210521129618280ad0a2a1294347869505e62dfa252c41b064614546224323882e4632182c0ad064616ec252830529621aac27489f7012646345db8b22860b02b48c680ad064612941828b750d1e1b64304802108261054a7980bf0b260752304c68f0b7613948c6850b0c1253ca5bacb75187a46345dbc023004210542178aa301fa3f5c4a94b75aab64634417c60d0dff5c0455f4305872a02b41828322894b0c8c05684a5273e02b41ca8323231a12b402b84ab18111296056918d095a12ac34786ff0db2129237fc39506090c8e191858f0646566c37f80ad087a20ba597c0b101661a5a417c82f06a50c8e05696fd0645278e06c818103bd20be36686cf084246323f7c60d17c50d66179833086471bfc33c80ad231a008c010882f06a60d6436786cd021610842cb84231002126c14c832306021fbc58d482f8dfe165c2b1882f093610843068b22905f165c2b183950dfe20bc4f18023165e10545f18b22965f108424f860d0a7a2e2cb94869893c720bc37f9697164520be37f8395105e1a3c30685972bb6126c5df869713c60a62417c6ff0c12165ca5a93772bb609fc24d8021072a0a645ee9151029e264c58d8b29105e2c3e32c8b2691ef218c2c346ff815a463459185df896e2c3222bc6570cba2f6208dc6570cba30ba056c0ad0dfe0d4c3668621015a164c1ca811b134d048e20b84572e2d046e056835302364ee419b8b0f1619)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371c0cd966b0c3e10e4218880100aa23a442782a504120f1c47645df8daa55a22edc6e9105a1e7455d834a85e34c84178801d07762b5c3a78dad073e48422b7c4af291e16ccafd97170a2e02f42b745a185521e22296c819258514a69fb80432d69149610180c08a3b12bca479717165e142c10b4249849a0922273c2c31e01117e0b88586888b5c243be86b688831bec0ef82310e110a7636a94170c060a721dec707287d06fe0888765037e06249348c0087774c8400640118d0200421cec0af2a610e6e24f807e872b12a4060400f881a003c47343858d9619ba1b9c0eb0aad0d668558f511f7e42547438dff21990d5e963800c86ab15048a2433997aa10ac5d6433790ae457212ec2a904b90cd630495be86471d0414941ef8b7a07ba050d45311c9027e5c189eb013e028414980b1002a0a1218ad35503925ad2181c525133d0bc69908056859f3cd479942b1923219c214dc1390dfe009211ac025096e0dca0ddc2ff05ee19c2092cb012ea62c1a023c219008d0076967801c815b145cb8b40858846524a023c21113d10076056839d072a007499089a6803b0494023801d010a02b41ce8b2916361c0c2d0902d1a3e01fc32e8304824b0e54023801d010a02b41ce8b2900ae39cc502839b13262fac6f9812504221ba441b87bd07ce0c047538a88831f0a3435d4125808e0e5457a4085815a0e741ca8047003a1a6c1cd812506420214594899315ea2c5410c82bb11c6238456f83bb077a1bac94d88351006063c502895316021774294851d234d063e10c852d031d0496056839d072a011c1cd808514aa2c544c98b2915ea086456f88e311c20ef4375929b106a200c2ed85dd09ea48041814085815a0e740238b29015a0e54023839b15ea2c5437588370f7a0f8c10c899280db16ec257960916d9014e34081ba808f011c1ca808516c5011e1ca8b63008e02b41ce8395046a30441ca8047046a1bac41687eb15fa46e2023c047015a0e6c1ca8053024a4c840364125866a5c245cc84e68237046c03f406da37204942c480ad07360e741ca824300da0a6cb548900853702b41ce806d072a00740928053066a1a14843866b008e44b436b854305361ab48c78c1080db0e54056839b003a04940298047066a042c34290870cd60abc89682b10dd60c0441682930fd601a403689192b8a449c08e429b85261aec4f596f8824b46e400e86d716a61c0ca1f80ad073a304400e86d716a6011c0858703287e01fc08d812480a702b41cd80530c464c845cc89ca80a70e54056839d134e02b400e91b900a656b47354053a372042c1ca80ad0736007414d801104860e74023833517325c941498301299e014c48082b18dd620b43f58a0f0ada4a6c59b40538216150c35986f700a613b421180451cb60ec41dc8c110dd620b441b87eb0f7a15cc1f08be902822cca14dc01d0dae2d4c22f935a84bb0ed42269706847b02ec159844c808f02b41ce8395134e007434086072a1a011a04cc21900b1011e056839d0736007436b86810c0e5574143892b26b6165a00ec39516c64c841ca80ad073a269c00e80ad073a2ca404c80ad073a0074023839b07322c7c59386e910660f544c98b07163605043538423160202d4b958a04813302b41ce801d165202b41ce801d008e0e541cc86e9105a20cc40483d5161a295458f8b27160e2bd458d8141225e4f94211851b22ee2c0200ec395003a08d4056839d0132304211ac3350336472c18a4099a372011c0858099024b4f1c5e84121935a1a9c4dc40998ca6300c3278bfc810b0cd41ca82a90c920c44843401d803a162402380ad07360e741ca82430732283c6984053895e45dc734804512e1011e1ca8b63015a00740928047072a0bc41ce86d70b121c24a268b0c808f02641ab801d015a011c14584951c01011e04c812506ae1b2400e86070242014c056839b008e216422d86470ff639dc1ab88590672162471a849f0ab602bc0a78384808f0484092809906ae0cdc056839b003a06ec34682b10d16005c364860700a60e5431284610b12191c1438047092e010c11a85b517ce29545d38992808f011c24f80850ab508d625c867483ab5c14060405386ae0ce419b85bb0dfe014c0128069207906ee303950c8253181c3388e770c85049604c801d02420e54056839b0b12090c4c98a05160e04445078cb8824346e404cc099024209ec056812506a2181c36b8ea482432ecc0564099815a026400e80690241026604c80ad06a2075204cc099008a02b4090c3510c0e0e6c36b8694813300742c48098823b15b45e8409985e202b41a8801d08d60e6c1ce83952e66248c149827b08c20d445c696a10a361c2408586070dae1b7c5d591890da21fec01380410ac22ed4057855b0df6135404c811d076206246088a0f263606ec519945b144904761dc8201173a04745fa93f30fd61ffc50785dd184d04765078dcb023a19646128a43031e2d5a08ecc1700b22d3204cc243141e3934774906720c20314982401d872a02b41ce89a716a60264056839d02420e6c1ca8235051a0a2c11e943506a204940b9871100fe01c4a9f8b2f1186049408e813919d616e40ed807f035e2da436b819b04ba00744208e23064604a4786907f20b25a7c8614129825216f211ac235015a0e74090823d80fe46e44614235813204841ca8125023a) (ReplayFast.packedGroup 6 0x1c423c4c33b0cf91c4651d8acf27ae2f82008c01d002240aa33ed31f12b219222f8c3b9060219f2008c01d002104962938df0802300440e0812503821d3c2f894928d2b181c46d45f18be210b62c881b485e344e452a41258e22524a04dc1c10d4d004604d8011024909a632c86e51f02290a04fd49308562b9a008c011013700748154011802219740358057013601fc029806b0c9e027c02b409b8cba015c03f864f003a014c56a40118022104c0359493084e10ac21691390d36007402b86e50be22b9c3748dad105620dc1d287a70f7a01bc64582f1013609a414383611fbe364204dc01d1b5a0e940378c8b0d36359440c809b06420f9c53489e685e32bcc71c8a568023004409282f10cb22f2a178c695024b0074092865915b62fcc9e68a42824b524c178801d0f1210ac03580570dd220cc1ea81250bb60aa49fc8bf28f13524c00e871085e3015437282f1177a1a5634a874f174a045450c4695803a2aba178c0550dca0e641789493093310ac5f442f1803a01ac02b86e9028220dc21587bd024a0bc459b85db05521924180831107c20ee4229956f283e5492178c01d1579049643f8abc802301ac02b82f10c9e19740928bc100222d9a092c65d00d6015c092801100fd0496327806b00ae0c1404fc4991c72027c0924305803a2b52178c06b00ae0c1471c82f1003a1a5455742f180d6015c38182f10c0e1a04aae93db050e36b2178c06b00ae38e4381801d0f12153417894931962132c6f247898f124262182c70300aa0c12158c0bb05ee0ac22efc26126de51da197c59100fd049651e8a8304c22e42035c05500d65bfc05bc01d159d01ae03580b7073e0494197865d00fe01bc14c831d09271964a3f8a8a865f0494343831d0d0e5cfc3538bef037f1924583412580d60074209865915b501ae09280b7073e0cac9fa870500d6562a05bc0b7037e070430540b780aa00740df81c1016e2b3a0dfc01d00aa0cbc0df84930bbe196446145df90da4f52249c60b037f0cbc00e8055037e2b6c32c8ace865f007402a8493115a00349ae8681065e027c2ef88c3a8364f522efc12b0c9e0e9c647973f0bbe01f451e48ad8926182e00e81b50e9d124e1958705003a049402a81bf001a1aec9ae851b0d021bac41a8803087e2b144c2849313e910fe3278ad4837f007402a843e824b1634092838b2cb604ac0da8cc4816f2af455789ff016e263a092c01d0b1a182c0df8055024a230c4568f4f1399230e56588ad8cbe4072305c1250cba407225ec01d1585049602a8125097a182c43f8be10e1a28ea43fd1390cef1d3c537811513e1182e00e843f86ba2b3a092cc41003a0154092941b0e9e4f1c55941258826007434381b5063a19240924413803a0d7655e86a7155d0cbe18e91050c160b32035c06b06520a6211dd139158506fe02a832b037e0034753835d26b906fe1958413037e56d481684bd251658a4a1a85530a7e1a0434480c1087e0f2419741bf84760cac753801d037d10fe383843f0805104e195841323d656d481684bd225a3a821aec681023506fe02a812b036a06fc21e8f371eae19dc13085f1155d067e009819e80170d74005459f8d96167a42cc60d157d0d1600e834490330074b52480d8b72373a38cc46f0e3114ce1ee89c087130e2413ac53304e920060598b6e80170b9c00547fb819e3a7a3d2c0dd11dd177e4f88a4b2c26260a209c01d00aa177c1cf919508261b9c41688090f49177e00e80550826027c373882d0f3a00743fd85df19611fee4c189f127a2292a3c4c8090ff647dc3c447fb955e2b54769807e8f4b1e24373882d003a177c04f8f068f132a0c5308ed314c9104e2098be08bbf47dc2ef4305860a316ca1f47418d4e2fba189c6492d6a4444048831310ca3fb43668139032e4d520eac5b91e5e0752388c42b15790c4e1548453076655bc28883128dff0aa4992844d1a322bba34ad13914c91a1e89c867794ca1a9c53741bf97c2274451d90330dce06fc4164653a2722af22f8c42700fd177e4ff807d155d104e51d870d159d0bc65c18c650d750a7621281d0826f1b147b888cc80ab104c14e8055026e177c37287090f4a2c3214ec13708260a7402a87910dca177c32940558bbe04dc33b9321053a22246e394c90c4601541788321178a0cbc92e85f105f23942178c62311120bc41e883cf0c6a40bc19086b723fe14548bc429d8c46177c09b932107422c2402a81370cee4c8414e46778dca177c209813722164c84329c7090f4a302a2efd321164604dcab395ee826f4c8400e83bb026d10e63868a4088630cec8ec4405845e101214ec4390862215414e441380aa194c209932100aa0e2c2ef831d29ba2c8a329c3c50c11177e1c58e710531104e209831d0bbd18269908b228be33f9c31094c92b6656422efc055264217c4a828b2288274c8402a85df08260b3416a838b0c1259741fe9435038a0a3c7328fe68c130f2c1e2925c8827104c9908d590bbd17ce0bd89e28be30e2c02a45df80aa104c9908b2306760f14732948d05aa0e2c9ab83fd01b6599a209c623264201548b986d50716104c591443f84562e1a209c707282a39947b9822b2d390bc621c843110f101569908c0b0bbe0bc49908057164616d4888819b00aa59ac30f8a11087e104c45645df85e24c846ac932105e2177c02b40558b6a)) (q (ReplayFast.packedGroup 6 0xfbe00e83ef05e3067c37282f1074a36b222dc17b03024e0a178c151033e02140d786e50e120bc415d8097227e116c1fd8ca110ce31d4033849288b701bc22d42f1833e015c04288c305e20d961ed86cb06c9124e9c8817b2705116e04b82bb02a2130c1fd832e880b1bb441694070c7644e455843fb830605f49c1432584760fb4192432f9d0e14b4783431388a620b20cfc01d00d104fe2da91e1027d0486256842f0c1a54ba034c069001a193c042819f062658a4090868112320894249965886270cbc034845b0dd620b43f5865906262ab49ef8ab886271bac41687eb07f64f7c375882d0fd619644d583131fb651821fdc65917e5067e034800d0c9e197404283fb0e0a0cac9ae8dc30d761a142028dc3205e067c249c3c9163d116e042827507f601a4006865d0c9e55346e1840594be51fc55243fb80d20fbe32c849315b50cbe034865d065d0fb60cb811903b1048e22d812286b303e4af3409f81aa1e32034c085013e09d403441bba562579c9834069837602140348d58864b210433882af004908ee08f93ea80d31b940dd8325013e02142dd82f1047608bc03486bf0c1a183c9818879080a10dc2cb4069846608941e08d1900d20fac1f792190e8101a6117822504660f0439d859700d20fec46388fb2ca612a41f64069845e08942ed82331a321d0425684a91cce1a4c70483b3038601a41ac4741acbe19d239dc2250b760fe437d86c3285e0ec445f962307db07149f0423b85e2027c04285bb04761b3435f917d0c1e181cb9286e707da5cdc14846e78c1e18344848879080a01143bb44058c1e183436685bb075e242433684ea87b712bca22423b8376021404f82f106ca08ec53943c18ce219bcb288394847706ec04f808505e208ec1b2c5bb095e523c731819b1cd21cea1afc5bb095e06542d54325813e06ec04286e52a9a59e42cb41bb810a027c0dd8275812e44120ddc08506ca0c940428707013e16ec37d91410d860d7c376882d23ee06ec1ed83c104ea29ca1edce0711f214dc4328d270762064c46341bb8dda20b48fb80850e0e45f41ed81bb07810f6e042870722824d3c528435f810a1c1c04f914122fa0c94373883307aa0d7c1e081bb04ea2b0a1e0c7070b761bec6a687070b761bec9a88d27051a322411b8d2f0baa06bc2bf8ccf19f106ee10481bb07b50d7e0428707013e45048be8325046e16ec70388f9269e146c2a08537158237c435283010cf2349c338866f156a5b840ed4325810a027c11b94910a8e0caca4e8d270e36023400d43139356044c5d0430baaca2192134c39f0809027e1348085013e2c041898bc6813f027c19286ed106a200c41587a710660f5441687dd04d20aec1ee87410eb21e9470b96f52e9e4c74b43850303d20b7c069830b23521e54026804f119e1eb41e0835e8f4b02141898c208eb3027c13487410dda20d4401883307aa20b43ee82bb07ba1d6470b96f52e9e4c74b43850303d20b7c06988e123511d661928b148e8302145938313188d1c8641a880310660f5441687dd263a1d62343c8ed10f1176eadc814f06860ec2192c589013e01fc0428269063a349c19283c70dda20b42ed8677a80e2fba2edd56905521b0c35f95650dfd14be0b2884d03b10c9604f8085064a1714586432592821c1c703852f0e41027e04f8741178d048648f82a92ac9027e0428269064a1c14b3c85db0cee1aecb1485510d0a24640cf822507720d7404f86e9105a20ac3ce87a706c604849048d30813f027c5714677810a1a1c48f86768d0f0c9438282a92aca562a33bc705064a562a2edcdc32cf20c943828b111a4e1cdc36086bd0d7e50a488885b9056203049648b9b04124ac4ba842698d0e0d720cfc32b0e0a2c742014085803a0214134819f00ae176c0298ff10109176e042864f22422b52042c085033e015c00885db101244e433b841b85521924b5a8859012a213c45e841b0f49202656d8a9f1012239452548098dd220cc1ea882d101208ec89785b3095e146c99b84e48bb7176c54d42f185e22a6a042c0851202067c71c805692032c340cf805700220214480890d895e16cc2b0942324de4d3c101890d09d2023c06089192e892436355974507a524060cf8057002223bc04248fda2ee13a404a84428ca70aa4843463b8dda20b4a038a66810b067c02b80110ca6150c31d808522ed23b615788bc8ca71ba4416865314de23a64f893d71495194e329940700fd230e11d8a728c771ba4416879d047629bc4f894d91495067e00e819e8a8b193c32c8c02833f067c006864f0cba196400888c311d23dba0cfc01d0a8a23b4ba0966300222c34257831d220a0b347c5809505460a9c31d8b77033e4d3c0608085250923be2d984af231e1b0435f85a7261e523c101868512320f4c47e48ed8a8a2b5c0088a9b11cb0e24561487fa2722a1a2a2c87f11de23b456b890100222b1c55e86e9292610a441a842300fe2b0c40188e50b6612bc8bb948f0a3a39a42a28d1892030044a4984230dd220d454b8803153212bc8bb8ed52a2e569c3658015154523be38380110b6e316c37d48ed802221fc55e9493085223a6aa6807e88a74dfc54b826114a10e2625795fb08a61b2c1c448e58d9618343079517071210dc468468d855258f43469086918728f46e18a428023007400848ad83821d3a008c0550022) (q (ReplayFast.packedGroup 6 0x1ac6d08da51946131c5e641cb8d961b142d38fd4838f143473293850676071c33696e30dea0f141c5950f2b1e072a286c33b07160f149af81c70dea4e14336833b1cca505c91b41c7a70a4394b11838b055a39941e2840107fe224c194897b0a1a0e2c1e284011cca0d6c0e386fb1b5e369c6d18d971b561a7433f450d878a0e2c2008e6507fe07dc46384b50a1a4e14156832912f644c491b93608cff0bac281867f2861250611980c0809303c40244335804a491419a4853a7d6024c42984ea9257207c19b916c8f2316e411b8d2722f6076a2d0c43b258e53fa294c6010f220aa496385a12bae14a2172c2431e4d084610882e4872f0e5c99f4923951e0984526491f81e2384a1dbc84f076d09de37e8276921b077c0ed80f9236114ce0a88a090a66084c59f43e5937e084c1f28b42831f56b40c7490187420ad246dc2812be6103c527950111b520260cf80568bc3493c96b86b28adf2024237847d1c8914762d9856f0a390fbe9aa86cd2bf50f6e2da84af07b6398c73486c10d9617841f748f98e0e23be36a913491db035c8d387e30576130c06c43a987524e52472c4d50df50b4e15182d29013414c23b8e4283bb077c40481dc91c357441d848cf80262dea461d573244d22f611e81a722e121e67968e4902aa3e2243ac0c124ca07ecb0848559e9a3d0a417d435236205ccab540098dee561c0ee81f7001120ae28586968fef52a402a47b3944626023a0c8230c950f362d984d324dd0c4e1e694a9296a0c4c72f809516590f3619e83cc857352a418e82b91a561d0414784050f650ae688280952e4e1b54371827904fa0f343fb82b9119a0ceca0b8fd4879b1b5430092c7217e0f32404c1f70c311d0637187408fef5c9ca3c82b88fcf0d6474e4325867e0c923d9c06716591e9e300948e8627004c010814b0aca0c4c47847a594761e945674433886610ec42a47a5822a2f823c6c7b309d11ddeae08a6a84bb183470d825c8eb32464359475596525b8c608474794da04544f74297852e155230dc4290c350f3e6478f3505863cea052c33b263e4d541e787470dfe0c7c0524747832e04e404896b48e770a0400e873b23620a523a0c33f242512b60a681fd2d4d10de53b8981042627ba19ec33d2bfd108621b80931da9048e09184ad08411cee19f80f708a5193656c864d15a51ab648688ee8d330cec98f45d38ba6185a30dd3e30c351a1e03f94b70cb649da31dc6f7080118be5038c2313222e5a2edc62f004915169a784af0159114e140900c880b0cf48d043fb86624544b5d43d7a58a13a21e0c5170d6d0dee153813e864b15948e34313936e0f5cafb80bd2e950c1605d80bd0d310bc6b3280c08563302cb6e8b0c8477004c0cc81192a0d01b6042806d2bb20bc2111c66b0d6d01b6178806d0a863fc418282f100da150c2a386e50b2e02140cf82f100da152c29c85bb00ae088c34286ab123221c489f8193264636aa111c085033e015c178806d0a8e0ac42a585390a862104234831304460d9436586cd0d8a183cad488750b0e05b411d43138b7619bc339965110e20fb411d81388447045c11183c0860b067c02b82f100da2fac2a58085062612bc182868510d50c16257948f213e19cc3658319225a4c3c0cc81390126540476a42b18c0e57343409697022e59442548870822f16ec192406d85e2067c02b806d0e06045c3279031150651fc18241178dca02140cf82f100da045c00e83a51b561cda036c06d0cba01fc202806d822e0dec158819f003a045c1788057010a0fecb058121033e1ba4416957300ae02140368453109e1a1c843953f0fed0ac6158865d00fe0ac4202c01d022e067c02b82f10c9e014c375882d0f3a2fa44ea918b15a90ac6158840488b7110c7c893ea880b045c1bd42b1833e1b9400e8117074a0bc434d8057010a130c23590471b5643a406a8053080a0ac489f440588d6126c24a90d721c213cc8a7902285631a6c261845b1d0e0a6435690ef09ee14c43f3872b1fde4ab478384db21ad045e178819f00ae021408b8223045a582c48c887110821acc25493ff0126101208bc5911fe20bc40a8869b098602140d782b102f606140b7904721d23d447df80d501e20794410874d0eaa47543a387e90ede5c642eb90ed0af6438483d84f3006a14c4706811685631644178819f00ae02142dd861304760ac4221882f108212b434084e908b602342a2830685630074158454583262462158c0850476067c374882d05e2015c2dd917713ee467c256845307da1a1c4278875055e04e4158908688b70a5459e912d25c5101648c83d90d0e427a113c01d1d3a56042548359044e176a1acc0970b764e0c1ac81da8627007418943fb8b76024c881431386261ba2178c085080a025c00e82f1033e015c2dd86e50c2618ec9c181db01f258841fd83a52362579cb5a8e9d108a346c6748c7502ae264a1fdc097057606bc0a8859507f6116c2a288451942219c63a463b844e17dcac084a90bb71dd45a082a327f915162dd915d09da4bf42568f90880b067c00e854500fe197402b82f126d610122a2c58905e10fbe8ae866f0cea023400040ad815a19ba178c08507de025c0cf8057003a0bc432e807f0bb6067c02b8085003a0bc42a283ef0cba01fca2184610dbe5104ac084972ab5176e2578ed5092e5602249c4ad0049) (ReplayFast.packedGroup 6 0xde1cf8329065600dc36393510b22455201bc03700ca08bc1cf809f1c7d00de032839f006e027c2bd8e7e81eb318400d40cb8a26032c10488c68197144c11784010dee0304101884b03b2027408c884324fe27da01bc0cb00ca002c1cf8329062e0cac20680f5022e11240908289162641ec84a803721dd048674486271d0d045e195831706520e7c00580cb01ea01940a881af07ba5a2c3e387c90ee246d408b91b303ca027c2bf8e1e822f3a0c8758289212650dc83c40f5a7021894b4587c30fae1c6c9c0851709f2103411784012e5a1bdc68c92b70942080c261884b2e1a4ed2065c06500160e7c740809f80de01fa032c57f0196016c005822f073e06bc0c38065019a0314068809f20ca3b9c0e488c71fea144c28b905d20de103407a89350f8503d69ba906c80cb08bc1cf805b030e032c0058151035e0ca403287270e521f0439a80f5022e071c0e488c70e360484289904103964e9482141cb9dc610349ba8ee8838f045c0a880650e521cd4393800b045e06bc0e581e303d61d240e341eb9fea4e9476641e3845e0e7c82041cb822e054403287270e9608bc065800b118e13bc28981cb1fe64a347c341cb863a0e7c02d822f030e047c194809d02a2019439387bf207e130ca40411782a201943968771073e06bc1ee821d15d2078c7b6815100ca1cb43b881af07ba2ba407a87290e6a1c9c3e0822f073e016c0c380cb00160ca40e488c70e36144c7dc81171d963b0c20693751d91045e0148081098e3eea07ac15100ca1cb43b887290e6a1c9c3e0839f00b608bc0c380cb001606bc194831707ba0304289851701ea07ac0e4811715d2079c7608fc3274a3f1208bc121022e07c47c381c79f124e9475a4117a09641242069375209d03d61cf831701960ca411780c10a2e144c277815100ca1cb43b887290e6a1c9c3df805b030e002c0d783dd043a03d40e48121022e412c824904d1dbe10345b54121a0d23bac01493a320dd045e02582eb294a4c4c77240f582a201943968771035e0f7410e839f062e032c194822f0802030428b84ef0e621fa4395805b030e047c025800b063a212c04e84c3022e03d41358f8921463e3a08bd04d20a2413c34e85308197002c117839f02a206bc1ee80bd03c2082410182070af6032c032872d0ee2087481d83dd00ca1cb43b8821d0e4e1f04395804b062e0cac07a8f8704d63e247c290a32d16407c7c740f587ba01943968771043a1c9c3ae939d1fd5032e06680d12085027e06680d11f11002e117839f0a1e231c005805b0406082420086f726a20cac4258505063a0ca49c7970d013a0c5c04f80f5019615ec20540f59cee2404336866b022d032e195831d073e08bc28788c70412100410186f72e1a0ca4425809d0016076408c809f062e0ecc06591df0d2e09ec14d40cb8a1e231c101820906560c741cf822f26a2100437a86f72e1a0ca4425938f0a0a002c02d81d90232027c2cf8a59019615f412b40cb804a105c24f8b94813f016c14a400b845e143c4638203073e082420086f703b205ec0054069940201a4295892315c101a6578806915d9002e1ee832b035e0e7c117850f118e07841048203040e4d44200884b0a0a032c0a8809f01ea387c0908e2b1c6638bc8d9800b0edd04864fe91b31c8219a471e40f59cda3a3c71286691c6d027e117839f0a1e231c10383dd065606bc0f0820904064d44200884b0a0a032c0a88e83035e395c7278e1d1c5a027c71d40cb82a20a2471f8e831c62387c06a80f50eda0872035c3c50716071c03593510dc64bb47ea406b838e27e48729385055a0abc73283c5071e01ac0c980cb03964c845b48535024224249f041cb80d6032c2dd8e65035e071c1c589f921ca4e1415683c507ba08cc1fe81c509d220ac0e5423380d6032c2dd81c707160cec00e9385055e0f14a8786e31b564b643738b7310a61b42065d0e52dba0cec9c282af055a27e41c581c700d639940cb8193078a032c7de83fd08021bd41c786f701820de4170935f0dda20ccac785830afe0f5473d82330a361462170c38f06760f149c28e652dba0abc15690e513f20e2c0e3806b032e032c7de83fd08021bd437b819301820de41709353111220ac31790e885c30e3c19d83c5270a3994b6e82af055a43944fc838b038e01ac0cb80cb1f7a0ff420086f50dee064c0608379078a0e2c20086f5038e007419d96dd071e543c9af8e0305c23a1c873904720f603343d981591ea2563c2c1813921c2011450f90d686f30de4415935307310de61bc92c716d22ef426293b50076117424f4379a78a077c0228b02819701ac1c78755270a0ab4732806b07160714b7181af21ca27e41e281c10196146c41591490dda20cc1ea837904670d6c18086a921da433433f90ee819707041c590e906760e2c1e2806b045e4d7c9c282ad1cca08cc5c081c5038606bc0e396dd071e1cfc73d85152b1e165c6cf8ca11b3a330c23580ca8e7f15fc2c1851886f30f740e5d0cd21de3c1c85e837920f501ae19d90e5038e0e2c4fc8e65078a01ac935873f0cde58042bf81ca8e7f0e2c1fe81f7165e543c120406b871601ac6d4833b071639941e295c52cea231c2cd899880d70cec73283c500d6543c39f450d8e8e2922035c5bf0652071c1c589f921ca4e1415696dd078a0e3c20086f7039619bc41582171706)))) (q (q (ReplayFast.packedGroup 6 0xab400a833b22e202242d1834e81130cd415580150522072c156833b047a16cc381808904d6139427586b107a627acaa194c4866b02242b0844a855b0a4437e8705134d0aae00e808903960a44381826b07ae56fa10bc041237102260e582910e0609ac37a821701120f1c15782ad00862ddcb3f81a3075a15f419a421785221bf438285b3055639a41e682170086105427442178b660a4415581cb0e0609ac24186f50a72207c10b80dd0d6e56342a283411d2d15160e582ab05221c0c13585b30a72085c40f80dd09061adcac6893d016639a437e87050dea2ddc46d89a68a730f342d98291055639a437e8705082b16941e943cd85220aac38181cb0906210c13588830a8a166c2a183cd08860eb420a85388b3716cc40f821713d6037414945459106005401f94e505250aae00e81cb05221bf438284ab07ae0d3c00a8def055645c2156c5b3095e022473484e9055a0f4a29cc2910e0a1bf437a85388907007c8d143d785221c1437a81cb069e15842e884af095637bc42793c10dc64de21e3c5b3052212bc0448aa91cd20abc3558eaf12310aae19d89a685230aac044829086f7059c1bd413b8df61b0c1d740898b6612bc616896d0cea19cc09d81a10d961a1448c83d30b4e022449542918906072c15583d70b660a441968319042e39a41e9429183960aac1eb85b309060f1c94486b50d7615142cd83d305fa0a4414989eb09d60c8c1d18391134d166e0d09483198d15162a585b30e360bfc2d581a107a50f1e2d9933f065639a436186bb075e0f1c1e943d783360f5cb0f4483855616cc972834f0b461bec1ebc6c307690aae2d983d7095e120c1554539a82e269a241c5a30df61b5c1a742ab83960f5c25785b3095614e4809825b1106129c15586bb0e46545400a85b30ba21f1406e848309d90aae0e583d7095e16cc255853920260aac2e883d28a734e9c2d743d78b661bec2d986c1198e169c1eb8539103d0f5e36085b30b4e331c1eb85398a72152c3e280010d690f5e3609445039616cc10b80dd0d75072e2d983d70a8a39a40e5832105aa0b3404782a100020f4c35c41cb8b361bd42a285b3039639a42cf8389088e1c1404780c10b4b53144d3459f8a8a16cc97b459b8a8a16cc37a81cb1cd2023c15092f701811516190854509560b541668095054a00922a2c3d70956129c2d1801f00260d0c46895c5076a1e843be89a487af15142d994110b4e1b042b381cb012a176a0e5c5b31cd2207c1eb81cb07a515161c4801d069d0e5e36a832b072d14ce2e78e948a633464b1e451992e63c12289c01d131d131ea1a890c898b1694898421b843658d42ee44a183d6015222ed74900a910ee36a81eb04d655a402b833b2ab2240a21ac0f92ba910363d883c28393010407c81c9024d102e9ec8be080d322a403443f1a53a3fba06cc20301b200921f2c0b105e65b9a1e7c8390faa1e520c6c66b2279058e37e93ec807b03dc01e816303190eae0bd961a87530ea4b6489ce8753193c4ee438f858614b21bdc0f72bcd0de600e812a865f130c008418d803a04b2079c0f303190b8666b86fa85a34e9c2a2421d812e12bca4786730d960a8cb3f821d05a9078e0cd82a903c50a6e5bb9585004909ae1b283a084cb190c32385151ebd08d616a82cd01220dea09bc6d50c4609ac21d86210d9a4c84a6494a903d62634a5a82bb0c261bec4778f8b09ba138c72f813700e208d49c38596846b007409582432e4a0a6c11a886d04ca0b3e1f2899a853704ac12183a704ca09d6299893e84cb3c8c7968f251c163cc423f8264846b04ac121898913863cc47918f2d1e4a382c32a8264826f188c36a86fb09c64c8411a830111de09ac21d86210d8a07ac00e84c3057604dca908b5115ae307c5f69175147d04de0a893210776015c1c8813705120cba135c31d0469003e0288079001d095e0aa852c846b1bec27182d484670544296421d8b7656042e085a683d707ac6df938301f2210a0f5d32103d6025c2dd94c91086397c08c934483d707ac36a85f9227d07aeaec82752ae607ac5e7821c83d7560407481ea843b210c13a9573098209d48f081fd0c32254a0f5d5812ab610d42ae41e3931639820ebc2a5055e55820e5c2a105a1071e29a95808277068c11a410f821e084c7234121965201b458d41178d1e0bf48968aee8213142479540d98d961b3408440cb82f6579a04fc6bb092e188a034c64d159901961e782ce806f067c56740358dca07040cf83a480170cac18b809f0512032c005851728ba4e02005c01d06560c5c194831d073e002c01b822f08d6019404f80670512032ca688117024202f40b780d9038e210c01a9351080255fc3808b6921d25acc034907a806b0c5c01b832b06520e7c235806701960c7400594d1022e02f4144812101b2071c421817b0b7605bc1f881cb0756164c5b486fb1bb6335c6f08cf91a9a358c6bb8ded081a18b407880350275072e05e8329062e21ac0d641c7862e0c740058067065204840cc8197213e2c2206cc17b045e17cc06c86f70df216e42cd960308020ea40e3801f0042065c083909f0c222f4a0e3c7b503ae0eac3394121845e05ec93c4117873e08bc46382090406100437b817b03b1032e01b846b00ce0cac18b8329073e0194005831d0195027e2bd839f065600dc23589a900cb142436393512c8d) (ReplayFast.packedGroup 6 0x1d9c8c394d91249084e1f989648117022c44a41b9803a22ca0ccc01d118104fe46985291215022e4b2810f0b16022c49b410582262f5a045c8e301160e8430888eb1286229c03c807300ee59a44b093290f261f84109409189ae4dca045c937011601d403980770b6a02440cd8ed703c62e740ed8ecf054a0a8409f8dc7033255cc0cd8b9d00ea01dc0398ecf054204fc00e8ed703362e742da81db00ea01dc0398ecf054a0a846e3819925625464082419990e2047c2589166827f16d40cd81db1dae07ac25384ab020a07f43b980c1233e163c7c841058b6a066c0ed85a90d9e0b543cf83b081230074048808b020a06544ae807900e601dc2578ed5043a4f8477b88bf0b260d62082cb9d095e2572048c5b5088e022c4a1809103b625844888b9d00ea01cc46e8527096a243c76c409191ba02442d1808b0b6a1b4c37d807900e61bc4781409181160cfc18f82348117022cb348936811724dc04585b5128602444b08097020a149c488410580ea01e403b90171ff60b2cb11900120361a7c80c40918a0a49ba045c105126e06540cc81b90116024409c866f0cea0a9c000813e8427133c48841ed827257ea0dcc19b11b904160dc86fd042604140d6c08b0122025c0f18193032e0aa432485310e0604e43bb41058372084c37e8091020a008430684b70966107420b81ad03da0b2cb118f5306f21b741854379896e46ac20b841d11ed07b605d86fd0da6296457786d9039b0d1493d41058372084c43186fd038a07340488097020a0b340f6813f004a17ec8d583790a9e42120f6c08b012e0f340f68195096a34648a64105838a073404886d3054e0b2c33680250a9e041436886dd0db20c2e377965e8427218c04b88dd0326066c8dd84be837307347f2410f821e162c4b2411185520c2a087c111037224c400e85930e021b4c03988b510c2163c48988f30226084c0878907227e2212109c07900e610920dcc92702232594088801d0e021b4c0dc944d093106e688785b30372084c2c9885e842701d40398115264e1d9c3f685730b1e164c3b5885a8373164c4c74111803a1c04369807500e61b1c887944d0b661d342c784cd042604440dc8c9b0ecd133603c807310e621ec43e8113084b148c21285730fbe13323a6c07500e62b1ca6588868d8f2f5c00e87010da601cc459810f289a2202290c19b0b6a01d403c807300ee1c1499f8e590d8634046868c930a1e1b1c5d880dd01be245224cc59310a106fe03681bf17ae04945ae838700fd06fe092807f1c1a01b44048413037e12645318e3915f512660df812500da2d6c32e8ba10aaa14ac6f241bf884e01fc092c809087e1d3424c80531012104c2908bd714de2fcc32c8125060206fa290c42b0a411d360cf8809010a104c0a0842b0e9329bc58381e317a1126621f84990a422fa221fc19f101201b4042841314ca10b658081e31751104e20981c1085a44e400e835d13fe2b5c56186111535104e209843f003a3fc489c806d06b9104e3a4806d0cb244e4209443f9012014c036874d003a504c21f474d80da098400e843f887e0d723a4c01d28fe2b6a216c1af010a070489c801d035e02140e09493157a10a49e3842d00fd1d1e6688cc10d4233621e5c3cb1ddd028605088788e7f13ec2e1470380460f3630782a706f1052e1e6807e824f052c09343798ce2291c33a433f85a62db20a5c14b06f10c4e446807e82970c4c0a880f9029603bc1ad83911f2a3fdc0bb817b027a408472a916b019a472483d872d005248cc776847f261641e2189c391067e052c9af801f0042054407c80ef06b616447c8817702f645cc36a84c30c0a1c0c70f8e3f1c6204f43a687352d0a0c4c6fd4703898603e40a580ef06b600b43818a0d00be1c9c394874b0e6a04f47bf8f6d2d0a3afa381c6d5067e052c9af801f0c0a03e4189c4e3299e0b2cb9b83b506251b9e22586e399861bea363c86507611ade05892228d631094a30469d8886010c16a4697809e5a32251c3b509460eca347c1012311048e2178122869b09841a6468b8ca201fa33fc3a9003a01a40898ba32d825b1a1d4c3a913a6272432c8c428b331ffc99c4047808e259c4bc821512f9011e023859913c919a67c18e4302aa3ca2327c6fd2741193600e890c882b0db43ed423f882a071411f43a5803a0e922b7c1c10dd10f362b783cc87ff1a041ff441583ee10521a4c349171110ee308843a895b07ec256461981be52b2308c3db06c910161c884048bf30e34a0645f38d16513a22fc45f0b2d115e2358456826f04dc02a45d1a992188c5e283211cbe3b845a7409f8dfa4c8409b809e8b834a2cb14850b2e3516963868bd68aeb3bf434c43ff8db21bf4a3d857487fb45dc06f8ed487f71bdc1fd43c5863a39941e2838b07fe0ff48828707038a036c0fb940d0481167e2fb88c28b37462c2a2c7a30fe252ea213c427070f1974a49409f8dfa0e1c190809f185113a66ed84711b99120e0e08069090613a46214539930229240898a6c89d3044c1d4448383825b1a225c973010a506a20ac1c50ef10f5e0068c42879b418482c84711c990d260448348878f01ac0cf4291852257ba1d6c8651dfa015a19ac33509f6140c88c4335a22a13f489142ada0c60f7c87e42918daa512a11ec3c90805072e05e80af017607f45c091f88113072c00e83350556)) (q (ReplayFast.packedGroup 6 0x40490d42a5a1f20f7c82e41cb87ba3ecc7dd8fd91fa60c240e582a38c7a016c149429f88fa01fa0e5cfe11f663dac8e98fcb08d6163c2c89301074a1cbc0e087f90cca18547cd40fb87ba13ec27f84f5014602a427782bb17160a7c7dd8fd91fa603ec7b591d3050e3f2c235858f0b223e7c01783a50546018c1ad92d081f72e2c2bb84171fc233cc179805b0c4a18f423092e71f3e0a9423e8fcb04e247143938f9b2462054400e81cb22a2028407d95e68397293c34094b503963e4405042a5a42e3e6a138c271054709347cd429f8b060bcc15d8b8b09fe13d427785bf2226375488e9083053e030406e8f11058242c433581b8853f0aec5c5908300b602bc5ee820503fe492c85882c11e224e3c6fc839a84b7000c7d18583214109667f1824b8b06447a120c583217508deadc8369282d08d68478faf1ffe087e1b8821382e256e2018c21303d206dc06397550e5a1dc410f85d70e4e1fd43d68785006246f41ee872b10ce0aec025818b046e4bc4120824b04b6096414f8235110619ac39f8d88853f01cc34b8d0b09fe339c2c18d8684b301cc5c582871ac21a5c68584ff04b2160c6eb425b83d2031c0db88672eaa1c9c01891bd07ba1cb43b8821f0bae084c0c5823725e2090415d8da5171635f2125c2bb04b635b41718ea907860a7c27f835b049609446c38e990469096e15d8b8b1aea0b046a44241857636c46ca8d11048235e41608d50848301cc6f480eb05da0a1c6b486971a1613bc12c81ff018108de0c581b72eaa1c9c3a5886704820b0c4588d3d1a8233fc11b8cde8483084c0f481b7018e5d543968771043e175c4338031237a0f7415d82411b4a35f45c58db0848307a40db80c72eaa1cb43b8821f10ce00c48de83e10f721ea43db878f0316084c2eb87270fea47143a583dd04825d1c1b191ad058a4b4c05485c284b333f45c58cf484830aec1b0891f046a0a1c6738d811a0a08de1b68171040a56da11acd551ac22e2c6b4421383d25d5439387f51061074612d82592b1d06e605882b3056a0d0412d958e835300740da419992e60704225413f85c61e2a097c2ef225a421a087c5090a49022e039862b09e6519203cd2d701ca409a03bc3c9032608f40ec81db2ca64edc1d94075964a559c6064073846e01d40458073105a1ba432c894e80eb022c039882d00ea25549d88237129d01d64b0895d0c0e238c95988a703323814310894e80e706a44ae823500ee01cc48288d50712244c039c23500ee20dc3de807512ba04bc1ee808b00e6004448381e311a501ce039892912ba022c09788d70f1201b2039c95d011601e403984af0712007446c88ab03a201b404b81c11e2d01d603b80750c2604fc4ae407580ea1d9403981eb021e084c9938884821f07ac00e895d071207444604077846e1e3c0398077129e06e44a7808b0826226c0878075113e1d944ae8073264e2264308886e846f4c844ae42358116130c11a8055129d06e644e82c9037108d63ee82a31249084e00e88b4825f04bc0d4c6eb011504be475882d025e06a41098235003a1d9411b824111c50a8e03c807309a107463b2807500e60742120c08b033e01d403996e3078e223c56b9327123508de382808b00ea01e40398077116e236448b8089264e222c2da819b267e324c72c85210d863434680850f094a554472e9111075908d646b808b125243940cf4213811625244ab83c711bd06a600e88e3105a1d9404581a90e0a04dc990808b00aa1c1436a86fb0116084c11a800d00f201cc78b84e109c652fc18d9496846b022c006807900ee42da109d273069106a6045807500e622ec4ab805511f22474993892f06ca2242097c8eb025e06a20e8d32710ed06a6045819f105a06a44a3801d00aa246c03a892d0eca022c0398ad711ba4c9c21d888e8353074400e81a883a3022c0cf882d03a2084c045819f0fba1e7400880550b6a2364485834b03364c7408581d9046e24ea109c82d00e6022c0cf876500ea084c46c861111164c9c48b4213905a180430f8423044224920e8c08b125218041dd861f1226108c0e841a98116067c45b86010d3620cc1ea808b07760154a5a845d115e22d43d385b30cf21a942958ac70e0e0b42097c08b11d6084c20988eb025e238c03596e3125904be4758213046a0f141c588eb042608d4097965b0116070403a82a313260c2c12081a905e20b2c17d82a500210bee03a8079200a4bd47dc42f180ea01dc7fc92f51f4d0a9618584d7012a090434d8075054a588c434898925ea19b42498d072b05090634d808b00f201dc79e8f4b0596588c00884d710a906a60998153208e40240fb80db2e4259340d482410026041c3f2966f05e20dfc17d837c8617022c0e080731e0d0a8e4758213046a0c7415195c71a46022c0e0807921ce06a404581c100ee218c855808b0d36588c0088aa911b90a8e34d807500f201cc03b90051ff23b44b1182cb20163ff469186a10a0a401a097c12f00824412097d65b06160e2c095833f011601d4039812f01f23b4416595c7002225747c582a307290cfe03a807300ee4e147798ff9284a072418e95c6854b0a9c15288dc8617022c0e080790716439a11ac08b11460f1c44c4213842608d499088dc846b01ac4ae421391b201ac4a3410f803a225a045c9370332022c08788eb046a084c4a14235a632) (q (ReplayFast.packedGroup 6 0x150404081af02d6418c16881b3202a08dc42181d11725029e36f80a70153160c6ee40a78576220c05484c10ac24f0c05340a9882e107c32540a785760acc05888831f9a3fa2050c50319fa018405082bb09de16fc7e8849109f63ee405382c51f61029e6788b8b0d5e03ac1fb93a90df5028603084ff057602846778fb7014e3ebc5c588fb0d5e0fdc47288450739029e15d82a481430184050849123a5028631e863900c213bc2df84910aee02842fb80e9244e28dc3448f77112616a2050c2bb01f601842df80a1026a18f431c8625082e029c054813f1f1902a6015806101f6029c15d85bf027e336c7bc80a901b63dea054ccdb014613bc15d8f67238a1c9c031847d1f064a0475a80a9057e3df209fc15900565d5401891bd0e4e06bc8e2861919223ae47b380db1d7504d601580a7026a3dfc7258031237a0b8c75f41359f7e124442e84d3053e3ed2050c639057602846748f1d2d3615dc06d84c881530aec5c588fb0d5e0fdc1f483f511ca082cb1184b90b3a02a2050c4170922028465a813f0bea53e4b708c8f026a3c6c47d88e52d1104fe7eb8f1b026a323c06f84d7254904d61618f1881b70be40e540a185765a6c0be84170142135405482f90cd60634452916f01b60aca054c2bb15222e2c8e68df519c5028615d969b0922105c5d88bdb2d1223ec548406181f613ec27f84f50a06028c05481351f763f647f18fd3082e018478f813f014200a40178ec71f96136c2469618827f05f467982bb23a63dac2c0858f027e55d471183511f3654e40968ec7002a0b041618fab1f6619aca72413f9f963f84333800d1f36188c30a8c3281b7066ca5340a182fa3f8467986250c7218cc31e95751f3e09c48e2872700c611f47e58e2306a2579a030c4f50a063f8c27f8fd309f63f6467980a909de0aec2df806101423e2406d86331c45036e8e98f6b1c46507c333910d250616cca548b93002a50b427640a19fb23f846798159034a474c711858f0b22199c00689e080c300ac08584f50a063f8c27f8fd309f63f647f0805b0146029c05484ef0b7e04fc06d8f89014206948e98f6b08d6163c2c8806113c206bc0e0808506ae26bc28941a58c4a18f47cf9755236e09c206dc02b1fc207dc0d286250c7a3e7c13891c50e4e018c23e8fcb1f36036c9c984db1d8e0b0c1608fb31f56039c3e240db8cd6346407380db152106960c186cd0d921b3c7f08cf323a63dac2c781a50cd608d20d2c1f722de4e4c2ce861f0cfe022427681c5034908d60fb8fe1258e19fc11a868512320cecb2580e7173d04fe36784171eea47e43358fab1d463e2409f81830cd63eac7f091d31ed6163c963823506b60d9c19981c11f8a25cc0d78762846b0e9433f83f907ea1aea09fc6250c7a48847cf41358b0604fc27f84f50a06028c05380a909de16fc86e911f2226375409a8213221a563c86e821320220ad482e805b003a3a8c7ad837b14a5072e33596ac826b0dc41b68369213a072c1ad8dd5057615e48bc958f026a39eca0f802721624a7c70a84db1e220b0484141cba1f242741ad82c921620e048d6413f89fe13d405185bf0396160c86e9113046a444c0b884f509fe375405384ef0b7e092c109910d2b1e04040a791fd017643e412a909d060a19ac8588251027d092e6ea835b06e20da4164909d2b1e42c4a0f846b00b6127c26d83f11e2108d66ea846b0c4a08d484e824b06b609cc841424b9baa08d4109910d1c02563a11ac57902e2016c10f915f0202127c1a28411114a128a0e5c4ff09ea140c12540fb89fe13d428180fb04b203ec0e583dd09fe140c05180a9057640e411a846b0922125c8719063221205c401780630e4e471416891fd055a432c14390a105e20d6c894908885e305c42c783a485a313fc2df83350a06004c07b80911ec200c478a42a38b060cd211ac4ff0a060aec2c182a31e2a4a0411a42a38a0613fc2c183dd2072418c0188f61048300741bd8235a2120a7c89241cb81f6140c67e40fb89f613fc2df80fb039608d41208faf09223ebc7d882a323a5090615d82411fa20b1624882d11d8a4a0416242d185863e62162cfdd053e3f22120c2bb04820a961528fa90cd62e147cb82c31d850a9615e8f968483124420b82a325ad08d60e580fb00b613ec27f823521b6090415d82a50cd6220c14742a5854a160c6fb42a587ba40e406f927d0b060a9481f403182b200c211ac1cb01f60f7427d84ff0b7e40e41628583046a0b42176c47d07e10b4615d8e7b206a416c81b82bf283e135c771423582e2160c15d8e7b05a2507c88684d309ae0624109884d06b60a9485290c11df608d41f8847d21910b461ee90c5054a0bfc3d742c5858a160c1ee8171207213ec27f8d2520b640dc168958f06d204041d293ab0b1e162c18295330cd6135c81a82bf1dc50b8e0d7861885a340e469281712b1e1a3c1b493ab074a163c2c5953320c2134c14f9052854b0f7c15290f6858b160c1ee82c509f613fc16890c507be43da168c3dd058a13fc1528d86859319ac93042a587be0a92162c17106da47f494a81012b1d0a9615d82a51e122e14335907d057a42b2152c2c320f9072e07d84fb09fe13d42df81cb0b0643748898dd5218e05c42bc8585058a1b4408082b523fa0a92162c3dd057639ec88690b1109a0afc87c8f1107be08fc82e42b586d2) (ReplayFast.packedGroup 6 0x4d7204fc2550412080c05e94b52992027c37e82910192404c12c8277060a2f3cb06851b0d6a0edc18094c9040e16fc2c986210c460364211810b13262c5426c9191166d06f612a86fd052206f212cc25504ee032437e82910aae0dccade42558dfa528c2c785930db61884a5a93210d96180c2f085872b7216bc60542518ba259cc12895c5296a188c5e2832105420b5412a83c10889095628486352615094612886210bfe180c311832105aa010c2ed9179091a56aa128d4c90b8252d404f8623178a0c84310912d0d961b143018819059a0b54ad582a10086161c3489654848b31fc31b8b81048a23841e883b08283035c27a81408497163c37e83210c9e48f4ac541e795ae21fc61a40d583ce13dc06a83c30f620502120cc17082629e2039c073079d08de03988ec846b01cc280421f80e61c6210dc0731d6d084e039922c841701cc7aa41ff80e63d8a0e8c073247507360399458839701cc3dd41b980e61f8a0d9c0730e1d06960398744831b01cc39e415b80e647920a0c0730e85047603991a6820301cc41f40fb8aaa10f431781ef21a502ae707818713c1011e02384131329029e5508aa6814710a42e9407d80fa473a035c053182201ac2c78b7880a712f40298c0100d61fdc5bc405380a6104c539405380d62de402981c10776300432c81bf205a303a029c05318022f4405181eb0e1a289a051c05300aa3002029c6e501462cec0298bd081470ac40cf406b8156029c03586570cba3014a5a8c0080d702ac03583911b5901ae0358b3b00ae028c9908c0080d702ac07d806b0dda20b408087eb033e300402a85a117a22c3402a85bb045e0fb4466867b0c3d01ae586806b1815040600e8ac3144e1c345e840fb8cbe003432b8c0f1b863012055c0ab182200744de8ac327b22f42055c9bd00e61b6c00e8ac3126650142c58b3b17ee08645e8811301b61d5c3db87ff02b654248c9821b26725cbc0f982dd0a3e02aa06dc1131271029e2c98c1081472f44053805381b630440518ba908560e1c0a08b79180a014c60540a38dca03ec00e80a281f7036c03681c1003a2b0c89c95d914e5036e00e80a71822303c32c8ac3014644e453994930e9e2adc215810b18ae2ea2053c4bd01b6044c05340db86961e8c3f8811c81530454a6c87a30fe215b2053c5931379028e5e88a271586045460888ad01090286050850309ea447a050d11b09ee448a030c06105820b0c6b540619a6e0afc69c400389f613fc27780fb00c2028400180a3014e436c07582bb05e600745c5858311fe3b6c93e81ff207e18ec8018ea31e92059cb4d81db0255029e14386af05e6160c2c2927a814713ec27f84ef0576029c2c180db014635c46c282bd1a89028e27f84fb014e160c054810106d2028c333958e820313fc27784fb014e160c05481710576036c05186670b0a04048fe8213029e486c2bc8103015e02ec1d9813f0d560734415413f8206211420186fb074a163c51b41038dea100c94a41018576004c0808103012204d436840a38b0a13fc2df84ef09f6029c2c182bb0152036c5c2813501460bf410f910d0af2563c0808255003a0d149d5834f2be1028e27784ff09f6029c2c180a90576036c5c281350146191cac78101060a4eaa051c4ff0b7e13bc27d80a70b060aec05480db170a3bc474680a3221a084c1ad818d027e429486482ed218106367898ef51e1600bc23e929e827f13bc27f84fb014e160c15d80db05860afc8384135995235c415f8d8481b7160c73d82f90cd606341598883002a008c2608bb1055641ac34940a9857642ec054866b170a139c83b40a9a17642a415e9076814f436c2c190c5014e004c0778101020603fc80785851ba60aec3688e7b215e0afc78780df2502569c93e9101035e43dc96091170ec21cac98040a78b06431415d80a7015242ba053c5850af205c48fe85831ba639ec17c80a72d224eac31f905b190a05348078845026a5abc06d9532826b403c82d858f074a100c75186f71eb254f409540db9ba61aac89f812b1d463d62054c2bd2101029e0fc88be8007028403080fb09fe140c2df82a30152000c27f85030576160c87190cb02e2036c053903920c60b4409a83a5029e163c2c596ae826b140c27f858321c6016c1b88292814f140c27f858321c613bc09a85030b0613fc87190630716084c80a82bb1d46029c7b041358bee03a41fc88e50ab5036e2c190cb0d36036c7b087cd005640e4831815913f6428410f8ea32029036e15d80a7ad363c5416190888007140c27f8061014216fc15180fb09de0aec06d90e300061a6c892832b2072418c0538f612d363c5400e837b211209048848e5303820bc2053cea3202a07fc52740038142140c27f80db21c6018407580a70b7e0a8c05484ef0576000c1fb88e50ab216249df40038a0613fc871817101d6028c2778bdd23ea1f14001825b20c6590485a8645224a4224168802d029e0d6c0e0839314e24a7a06dc5830141029e050858300c2028405382bb0b7e140c27f82a3170a3c5485a82c12111029e2df850309fe0a8c05484ef0576029c2c190e3026a130425d808903a20ada053c5bf09de140c27f82a3014e0aec2c190e3037204d406d8fe8826b008c010841f056602ec9d540db8a0613fc5c28f150052028c23580630e521cd48718171037213bc26084bb0986))))) (q (q (q (ReplayFast.packedGroup 6 0x163403396af24fe368c23c8d9881771be436a86f50da61b5c09586e680670cac013c0d10d7a1b4c013803318a60a1c22a89a6806702ec5ee80d10c4a1afc07d81210662038c06e80c308c254541438da318ea328469d8d9d00663d72061c0bb01a22f74090833101c6030c8a880fb004e1be435f86bd0dea01fc0968287252a191c0a8858d025e34bc6448d4d24621c9c2c1817d0e9633e445882e0825f1b4c03f86d7025e04ec0df95630c365b3a09dc6d5187104be36a86d30cb6197c60a852b18b104b66d58da308fe31d2090c6bf0d7a067207dcbdd0d7e1af407588fb2b460cc205dc02701a21be436a86f50da61b5c05d80fb03f608041028209108e118409083a50b2e06f468d8ce90bfa0c4cb4481531b7e04b2090c0d101761bd401380fb04120814423846100fe119410081fb03c21be436a858d136a04bc09d814d1b461b8c23c8120829b082410081fb0df21b54369810b1736369c68d8d07029a368a09dc15100fe1be436a86d3051a0c1c0be813b18ce320c6348c8718be05362eb81b11462284c514413b88fe34a4668871f19e504be0a886f90dea34bc6878cf9251a36ac8b5828d02fa1cb4644975505c104867c88d9881f70c441ec40bb8176009c06886d50d7e1af436186d3050e4a54aae864708ce2d04af8858d263e02f659481bf163502ee068802706220aec37c86bf0d7a1b0c37a86d30d8202ec594868d076204ec1658d3b19425b2cb6180bd024231d46d586151b3203eca86972d090a467207dc6d50da603ec2cb84c30465048635f86bd0512099205ec0d1004e1b0c34685890df21b5437a86d30dae01fc2148d99087a233c05e877b0dc616344b940bd8d860c4401386bd0dea1b04a7a81931682215c19b85cb281e56e451040bb8daa1b0c3698057263e048458d8b07037e162403f843d08523662013c12f029a02f405d835b01a21be436a86bf0d861bd436986d705022b4422995112d6e0a343cf820904024ddcaae85970bfa1abcb448b8b064e130c6df833d2cae204c0128027012a07fc12d820b1a5e066465b425b8daa1b4c36b8cf9033232d2105c0cd0daa1b4c0ab91c90626343a0ffcc5d18d2318c4138c5e825f034435f86bd025e067605f83e4825f034435f86bd025e039c14080c1029f119c323412f81a21b0c369828115a254440a785970df21bd409785fc829f1afc35e88fb0e8104be06882810d7e1af42bd8646825b04ac37140d181a21b54369839918b50346068828d18a5040632e901d037d034609686bd0d861b4c080832b025e310c4f0814f052a4a540688d63191200b40ce80bd029a33e41c181570f3e34ba0cecc8906320c843608a4f09de23246f5819d1bb64d84316836d1bda36ec5c582e703ea23141058de281a30cac080812d0da604bc62189e1029e0a5494a831903fe31bc01680d104b6293c0cec8230a2a067212dc6bd0d8602f40a6838319c21e7c0ab8d1481a30c8436186c11ab617ac23b8b8b1abe03449828d5d0a22293c3c0957883ff0cac080812d0da604bc62189e1029e0a5494a83210c5618a412d814d06da293c4648269005a160c6ee8db51bb22e2c17381f503fe3752134cc7d0a2a323212dc6d3025e310c314862b025a0404195832d052a4a541ad83210d361af436186f5070609a412d8c8d18c62e2c38d85151906321c3918a4f1dfa1e7c10087ef18d2319c235883b1e724772134cddd0e36211a12dc12d0d861af419581010da604bc62189e1029e0a5494a8383065a0c8434d825b19f62e2c38d851519e633dc3cf847f04de336c39887e91075096e09686c30d7a0cac08086d3025e278414a929507060c6437a815704b61acc69981fb1045096e09686c30d7a0cac08086d3025e310c4f0814f052a4a541c1832d06421b5437a8b8b0a2a1c8c77e879f0fde123461d86151a41053e35e86c31a9a0a5494a8c6d1a6a18ac3148d451a9e1454527814d19ba0e0c0ab81fb1a2504be1958101025a0a5494a81c118b5046e6f18c89029e01fa080c32b0b2204bc08d86af025a0c6414a807f02a2096c6b18c891bda353417482691b9a11c46ed857b0b06060c6f58cf91a5e140c08042698daa10f426984df07a6378465781e109fa529212dc07f0daa1afc369826904b610f4269848b0cde17ac02b8c4284d311f4626425b80fe1afc3698c7b1ba2355c23b86291b7a310c8e9866f00ad046e369811b18860674b61859100fe194412d414f829e231208dc19d0daa164403f811b04b723146448de3029f4a6423d8dcc825f04b43619510825b0a24143812d0b2201fc63a8dab08fa11fc23b8d991b46122c6ce412d850e0cac14482ef0df21b5436186f50da61b5c63a825b050a005400f812d0dc6112c0a78ce902aa04bc4c9414f8df2053cadc8be7017a203212dc28706420a24369832b18ea34ec0168dab065a0bbc13c81c11886096c0a685831b3a189c23b8daf1716399c6d18d9f01a24c1212dc6d31b5607044f086f90d861bd436b935f19d205540ab86e31a3604ac0fd81c323ea55c43ac91708173318c05c8c6884b316d404b84ab085e13aa053c0a7158d0956a1a961b25f9081e56385a51451072e1a08a38837b0e946d540f1aa6e278206cc0f10395032640980248017002c134409f813e06f4a5a82550b1e173c064825901122c8a04fd4b504aa163c064809f060a) (ReplayFast.packedGroup 6 0x2f416f81010212009cb748625102e206c3e0873100c64aa40028d471a9e207431e8d44820302f416f862500ea005c05c846b0502368c0808daf102e206c31e87c10e6236747488005103902f63128075002e02e41408027017a0a62080c46b0c4a19840808662817b11ac01396e90da602f4084c6630cc21b5c0df8595006902f6402881b0f321cc418796bf07ba05441d240b98daa01fc05e847708fe37546e2863d087a17646f384c3195602e46a34075802e1b5464186a300ea01fc05e847318f631f421e85d90c7a130c62e8c8d18da02e616f8a3480eb0a0400b8c830d46189436a80751872067c0df8595252a31d203ac46b002e320c35180270daa1b4c36b8663186e205c3e08c6d0192558c24682d518fa1d44b458c8080cb1afc0e0800d022e5d6200dc0110daa1af436986d70ff60b0c2868a81288232fa00bcc5b004e1b5435e86d30dae1b0400b807f16d205b414c8293050209ec13f801b00ca0344283863d021222342cb8103252a02e409581210ab221940ea8953025200345ff865b00e9048601386d50d7e1b4c06f91110f2219c4030800d04cd04260be80910b1a1552048c50702da024406f8e7881231b543698b69050201fc01386f905aa077c2bd858d0122099c0df865f14f5024601382d50daa1b4c03f86d70d820184441934f0122104c32f970281231b4c6084065804e316c36986d5002e0a4c5b48281053205b403f86bf087a130c26984df05aa0194081815102fa024431e866f001a220c0844091804e030c048812118e631e463690a718d1048601384770a5a3614063c2c31a89019636a801718b605b401386d305320a4c5b48281003609fc032839f02410246666847718bd019601386d5087a137c16a84d30da62da413f82810df21afc36b859703223e9494a85370a92215c31e8b9b10ca19bc0cc91af001a01940d8401b80fe009c36a858302e2034408188cf23f9005e0138491029a006c063850b05fa005c04882d48247185468940c998da185463d40178922053400d80c701920bf4285849718b6009c37c86d50d7a1b4c36b80171106510409184eb026a243c14082990b22211c08181650a5e066400885191976330465b82c3086d04d60a680171cee031c06482fd004e1bd42fb85950a7608f414c82812529048e248809181be03043609579004e1bd436982990b22211c1d2820503f2100a00bc14d018e0bf428586f9256e048c03080df0c32141404880c10bee005cb86819506a9048e62d86d5024629fc32c8a8a82471b4c54641098da62a14030c02700c2327c64c82bd1939032617e882a818f316c248814d0d7a1afc32080270532006c36080c90ce244b41b89360803712440a68c5b004e1afc2f1801b0532031c17a86710191031e35e86bf0c82009c36a86d3018e0dac084912d01be0b34338800d18862a0403081350c4e32ca063c6bd0d7e190436180c7019219c43378e7710c60ec2064c6d31641031e01386bf05aa0b3406f850504a644b4087866f2875006e0a682fd0afe164462d801b0bc614242df849709221afc35e86c30dae1b043b980c7015e5714101839d2be249ec4158123027e141433a82531cee556c04a812b019104fe01386f50b22125c37c84eb05323ab409f40c78da6009c62d851b0daa1b5c29a829902060704568848313c201a4b218bbd271a54dc2158c1480371b5436986d704120bfc38d8b190a6a16442bf80df00360664008812b196a031c4f041b18da62a120c9c63d1d32008c234416d8da617dc0c9816d0b2d067636985f722c5064e07491570bee1574283884683231b4c2cb85e3108d053e0138d831b0a34e41368d52818b009c06780c5193d05360138292827717ac414412f8c56310a096cccd0c5632f2090c58d2d5e0f6207dc0270dea268a071cd9909be328206ec05b09d203460688e1118f90346237847718f5030e6578ca908ee317205ec47d08f2320a03bc07f0df21b546f18c8908da373421e88cf12c600fc3c6405d8daa1b0c3698da72b8a02f2019c7cb0349009e013805d01a21afc35e85830c8d009e02e8033004e034435e86c306fe0fa4b5b405d80660a040684033804e034436a8033062e0ca4061805d050e34ec63a8dab005a037492680e300ee119423089b500fe5a24115858d08fa02ec22d8d9880ef01740138329050e36ac0688033062e030c63a8d3b005a037492686f90d7a1bd43608d9d08ee01fc2c880bb044a01dc3ec840081c731d4312812d1b4601fc7ae84611b39037631286bf0d7a119c6658d9d0e163d741938da280bb034435f86bd029e009c46386bf01a2545403f80c30066009c02e839f0b1a5abc096405d8d7e0344a8a802700ba0c3411580c3004e034435f86bd1912191c6d58d631a5e160c1f480cd19f237f46dd405d81a21afc36995150b2e0344013831700661afcaae86d50da6545418993770d7a191c06186f90dea1b5c11585cd0bfa160cb44829507d22dd402e812b0896096c063cc5f02ae32da02ec6d50da60c4c03f86f90dae06bc22d8191017254e42759623018e017423e8d431b6632946b780dd1aad031e6368c6f18ba31a463c8c71018e037617387388173037423e80b881bb19a463d81591991030e01383290066034435f86bd0da60a2414695150c8e36ac23388c70186586c05d8597286a57e2061c07f0daa)) (q (ReplayFast.packedGroup 6 0x1fc0018005004e1bd423a80230a8e179c9028d2900965c8c6ef840709f2351c03181570afe33ca031c0271b16130c38b96aa809734a40138d8b00061b5420887511f2232ac0768cd11a8e1c6c0ac81b7142e36da011c0490da601fc23b859702a2000c2bf8005004e1bd42a584d309be031435a8d8f018633e46f0871b005213e46dd82dd03e2084a001c0030daa012c05c86c10d7a1b4c0248005087a151c22f840f09be134c245969724fe0054013869d119e1be42d386c3033a521c0ef88bd056e018401189b30b2e05442c180c50986018c03281e900be14b43938c91191e1d2c41040658a5a3252025c0490172000c0ce806300fe008c002804b08fa019469786d50da601fc2a385bd0baa11f4238802f1bb6160c67c8715035e0042032c00300fe008c00280490172018c025847d033a34bc05c80030da6165c0be807f004600140248063009611f437c86f505c2018c0f480030da6165c0a880b90d821af422f858300fe008c0028049009611f4baa87270e965b5a025c19d004e1af436986c11b063484067804b0a8e117c2cb858302a205f467694951991012e0ce8d210d7a1b4c360804b08be165c952817d01be33240188ca480970194025850309f637446e091d30d024e4a025c19d1a4201942c18ced02ae14fc2a980271b0601fc025869b0df21b5436986c1010637446e680731b660bfc06082010b5234240c58cc902fa278432e89ba8107009c37a86790d69019606e807e80c7000c03f80b90046012400286d50d7a1b4c360806319ee160c22f80651bb1018e6f580271b1a01fc36a847708fa37646e4819d0bb210f46968cad0986055c04140038172008c02480050d36009c37a85510922125c35a80031b1a37246f580cf26021cbc3cd8847004e363493e8db905ba20e41878d2d07ba40e2001c0270dea1ad424b84910a8615342a8846b0d36211c099927d0006360c6c28d7f005e102427f81f5089e1f0c3e5875f0e62018c06680c51a2e05ac61581af038a33040798d028007012c067800309fe02f46e68dbb256a07d416e8032817b13fc05e8db3256a494c98040bd89fe033c0fa82dd0435000e067804b1b7a376c6da930103ea0b743958e270006056a05cc0230092001405c8da7017a346c0648551004e35ec025869b0dea124435a8d9d09fe49f40398d96819302f468d8da70172008c02480050daa01fc0648547087a366423885831b39032603f81e9004e35ec067804b0df21b5437a86d30b2e059c2c181470dc636742388d99087a134c26180e307a6367c1df82d727761cca05ec005009202e481c80270dea03ec35a40b98092211c248807f004602e423e8daa8173012442384910046009c37c86d50dea33a46bd8d990bb2103c21e8ca11f22130c69d86e30586095a041c38f1a9501962388547087a3722011c065190e012428d8005004e1b5435e86f50da6211c2248507092201fc0118547087a31ec0f780830d6a32240c9845708aa0032041c1c10ade1f4c24340238922318c369859718ea054424881f3009a009c639819d02fa31a462f80d310421d4c8ea91b5004e31cc00286f50d6a008c312863d18de5b6c6364023800a009c37a86b518e656ac8e9802319020e4474c84fb18de0b6c0ad4065990e009c6398049000a1bd436980650b0631f402884ff0106165c23585510a7a125c35a8c8918f64ad493e87cb18f20b740fa81a501a631a481c81f91172417c48c82fd001a04bc6374083800a1b542a6854700fe10f403ac0d1191101960b88c74809300140138ac8802f00d461c4005829a001400b80270daa1b4c36b80491b16378c03480650172351c03a8261057a30dc6b98309225a0e2c5a54075804e005c03a96e9000a1b5436980491bc62da423580b91a8e4aa4397879b1b161b5c04182d5059a44b43028391090636dc66887970256073c69440b9802e368c024c02700ea001437c86c30dea1b5c62980b9057602f48968e7706b60e2c302839106e20ec40648d8f1a9a36ec67c82c303e232bc0e4823f05c2123c02440c9804e1b5436986d700ca120c1d480c919ca33040ab812b0386345a064c6d50da61b5c3518c3716aa558c69f8cbb07be04ac0e18d12817b02f4627802700ca1b4c36a86d700d2098461b86a318a102f60138d8f1a9a0af46bb40b998a6009c00b80752dd2001405c83dd071644b416680831b1e35346bb824f05b102e6629802700ea001436a86d30dae02e4896860507220dc405e80650106120c1d482d502021a8c0648b55197634fc1ef9657039e344a080c02719823394b2b81cf02ae345a064c02d08fe1a8cb3d82dd18a902f601380172dd2012c6c78d4d1b7633e401682dd03e207346f686930236378423584f103a102e6013801700ea5ba400282cd0106363c6a68d77017211ac08d91ed1bd902e60138005059a020c6c78d7700ea1fec6a640838daa1b4c0328a8080eb001464480650da61b540138c73002e320c3518c3712be1b5c03480d7053231b4064956304c20b541668751225a3204302837109e231e463182dd03e20472002c00518b5006e0f8815a800b009c6288625002e01d4002869f0d46379c31e80171baa11dc03f849f004e5ba436a8d47005a4aa498487291bbe1cd428884110ea232ac16a80830f06130c0d7942700365382002c0750c4a005c14080b908d6) (q (ReplayFast.packedGroup 6 0x9c37a86b500061be436a86d30dae00cc33f8007007237146648d8319da34846de86a109e604ac16f804d03ca08dc48640078002000c0138d931bce33ec6d78d331bba035c27981e50516001c6b340398006009c01c8d7b0516053a01cc6d30daa0ea433f82df0d3e0124069803919de189c10f820f183101266948d2509e61024313812308a100e6026869f05be000c37c86d701a6079410f8dd5199a13dc11b864d025500ce00080271bda33e46c78de31bb6373469782df09ee013406b902303ca00ca01ac001268e009c37a86b500061be436a86d30dae01fc5b48ded19f2363c6f18ddb05be13dc2368dcd119e456c0658d2f05c2054c06c401781ca178c96a40158af6001600080030d7e001400a8017093a0644145955d00f1005e00b8015800600d40378035002a001400080270dea1ad400180e50daa1afc35e86d31b562da432086430a0e02442ac40358002009c37a86b5000a000c37c86d50da636ac674849d2b5a05b418986e302a6346a00ac17b0005001600a800100061be435f86bd0dea1b4c01a8847000a11943218467028a165c2fe828104fe0a2c3ba80ba800b001403f8001004e1bd435c86f90daa1b4c5b491d31bda363c6f18dcd09ca1a840b040358002009c001846b093612546de8ddb1b0a37746778dd91baa028434f82df009a07cc06b81b9099608dc65440158892211a000c0150006009c37a849d0d76000436a86d318a6061435f849b0d7a1254555867f18b500066298017006a1b5c00191b101f2005401e828b004e127424a849b000237346c78d4d1bc6358c67c8d0f1bb600e406b82db049a1024279817480031afc0008c53002e1af40018015093a126c24a8aab006a1bd40c786d7025600f436989e10daa590c034884700a2012c01fc0db0ead00d60018c530516005400086f90d7e1af437a86d305c2127424a849b155604b46214017830a000a00acc530006061400a807f0002314c00180270df21b5437a86d30dae50d426382d512e6017428c8cbb19820b0c145801705c20c8c133401580fe0004629800300b6009c37c86d50d7e1b4c36b80e102fe05cc0389435002a00fc16a80170a7225cc030871d05f20acc33581f7107a13ac48c8d19117216f45b480771b79005e01382d50df21b5437a86d305c232ec6608cc9191e18541618a7c8003314c00180270df21bd436b8017041a05fc01a800102e650d416a8caf1b1e353417082c3009100d6001805b0daa1b5c01a8be113a22b3c089815f0eb64f4a000c00318a6005c070817f000237ac02784951b761054423404f83ea000c013828b1b1e35346b1915b093a125416e804f049a37346f18ddb0072035c27a8141081206348da81b3129644a40778cf906b605a2025c00322b6000c0bf820d00b6009c36a86bf0d7a1bd4369849d092a1aec555867f02be0ea2000c02718a6000c00b80e103fa000416685170b7e05fc10686d50d7e1b4c2f380c10096091c12082fd093a2044a429515073101264c18a6f0226292a00bc6d70092005c03281b50afe0142032c023002e314c001818500061be436b84c70369005e6298003002e061403f8003004e1be437a86d7286a131c197805d1982323c65d828b05c232f432f82db1469005e0248c5300061b5c24e8185002e04ac8d880f700a1005e01386f50d761be436a86d71982334417086a3002d01466298003004e1af436180f52e2a040a024cc530006009c37c86f500920144025849d092a211c145803d197632f46608cb719aa334466682e101a607a404540518092314c02580510df201246298003004e1b5435f86bd0dea1b4c24e84950936061435d8847155614bc33f84031b76363c6978f6907be2d12028c00300a21274629805d00a2012400180270df21bd424a81850d76211c0998065198232dc66a8cd1199a0b842eb83750d4607043928aea80cb1b5436986d703323da4031cbd712d22b1a02ec0030dae05e409540518092314c025c003030a0c32024cc530006009c37c86f50dae17f4072849d030a0eac145943504aa28ac16a8011065e5244275962300c225dc6608cc905c232ec65e8c8f0c2a0922011c06f0005001600186d52da9000e02480230006001401386f515925af428480510d69012636180490762001401186bd00ba000c0138ea70afe0e0c0324049800601242d1806a809301240118003000a009c37a86bb0d6a154417c810e8093012c35f86bd00ba191c3698675009231f46378083191101260118063092e0122031c005004e2b2400182030d860014011804b0d7e1af402e86470cea018c4eb83af00ea009c3698551021e0b5c2bf838300e636146c78d53010718ac1eb4075805600bc0148cc9284a3292039c0cf000a008c2c8846b0d3658fc397879b061e0f7494a8c5280c70014013828280bb018c0028023009215342a880030a1216fc01386f50b221ad417e8051018207f4081805c80cb1b543698b29024a2c6a031c005004601242a880030a1209f406080030d865714341405185fe3caa011c023009601fc03a80230daa10f40258c7d00a2009c6398003000a1a6c37a86bb0d6a134c2a58c810e3613e463c807318ea067463440238046012e2bd80028047008c03f86d5087a0372011c07f01ba130c00180270da6008c6c280490bc6137c2cb8ca902a2031c29640238daa) (ReplayFast.packedGroup 6 0x20c1c88b07001f146c037807f00ea01b42b788330fa220b43ce81c10986000c15d842928fa1204244806b04c6097c29684af0112003c086834a8113434426f8f028107002c03780030c262c341bb84af11f901e603c800300f601dc03686e50b76025c01f80a505a61c24039822710ae17a41af8b0a80f7000c356806a80ef01b41c5806d038236b2037c59100ed018603783910286061c2ca8f9d0c6e31fc43a926280334e0c11785bb012e0064030407780ea0d1c036800300f2025c03b833b00f60c54a2189530542020ca1c8dbf07a21e7c0e384a700d5020e2dd8197033606ea03dd36700d501de00180790b7601ac591842104b212bc03b829a80f301d41a381b500ea4f243d54077854e25b203ac01d15ae007454d8003071201aa039c00300da0cf42b7883307aa070434d800300a2025c2dd86e50e12254c05a82d3060247a435486790a36087442093ff0eea077c0ed8045086901a6034806a808f169c0354003808e000c0cf8613003a07040f3404780060f1c03b400380ee01d403981bf0ade0704309841300065064211806b008e240c4c18a79194e2972023c06b008e090c0088ed522ee0ff4ad38825042e25dc65c407580e606fc2b788370f7a20d440181c106b6184c20980030742011c4f6897f14b6228453a83e307ce157c99c82dd03ea01e2039c07300d602140e0800300224dac62040038006104c5374003803a000c20988e88007000c01ac5b500d5000e163800304620fb4035819b094a072c03a40038c260e8401a806b033608ec25281cb004a000cb8640358c2201aa010c58d006a0524010839108a60a0419d957f23820604b7b402180d6000c010807b00223e2c2d9973c804300d4202807b0006008418e8011012a0b52010c239006a17e41c681490006020c010856511e20f2c2c8807f088606040bb83250356173c9b192d71195020e01a80250ac608a411c838d0b225c2c03f80c108c64d8c0c08773135101ee00e803500f6020c2df931500d5020e1068003006a0704a428ac70b4a081c20989e880f7000c00840358006021400e8acf00060214b7f4003806a1644001403580f6020c01a853300d500d61168035010708c458a407b841a08c4117807b0ade20dc3de8835100607042ee948509ea020c4a68b4d07ce0f8c06b82dd03ea06943fe85c2810707042c880a300fd01ee59b8bd7038252142b788351006177441b87bd06b60f8c1f382dd03ea248403cc40d028101de2098a5480eb5c340124073aace01aa038c19b0b6a0aa40f183b32aca2004432400180021a52034c00128990196000933e80c30004220405d800217ba02bc0012829014e00094aa80a3000489f404f8002505a026c0012ae9012e0008418809300043c3403f80021bea01ec0010da100e634c82a90aea1c6c4ad40359dfa10c2002c0050006015401a81eb1ab20004ab48056806b000c9908bef00060eec00e843915ad002e2d9806a800b4c84001c01d000a000c036800b00fe197404280570dda20b401a8abd22721d2201ac79d296626b48c58aae8007002c002807f006a000c085800500da01fc32e86e9105a1e741a5835c800706fc042823100ae00e49c18003007a10b2001c001010a06fc02b87370cba000c5834039837e0214118806d084e00e201ec65d0d4d00e632e86e9105a01aca2b8a9523ee299201ac07f000a002c59b865d00da009e3538b30800b002c03f801d004e00145018a9327ae2b92013c05716361bac41687eb17c215ac5dc86111801002e013800b033e102c4e8400b804e04c40cf800b0f4a4f52005c039006a067c03f96791872197c0058c0104d62c6a01cc19f00fe0044b3c8bb917c230e432f829c806b00d4013819f2dfd00d618e895300fe009c01a81af033e0f7460b894d17721bac41687eb00720544b3c8c390cbe1c8201ccbb900fe27443588be0806f0004ab4403580020ef40354027826200da011c6dd0de5007e00087368037195403f40038c9217c4001400b873e1c1c0e9800b15ee503a00bc42900fd005632482a908364dec5a0400586b602140028b4c800f183c00f82af0682072caeb8f64800b00441ad8085002a014c1ad808500ae00143128a7f000e022458d40078dca30e41cc83090dd237c49d6882d0a3619e43c78053095e19cc03d881e800b0d6c0428057000a001c51d8011002e29fc00d8c390cbe0c2400e807f159e08442c889d080375a5c2578c00802f00441ad8085002b015c20d8b1a800f0d6c0428c2e800b00141ad874f068e02143d2400586b600740428ace8007015c15483b308365ad40d680108003000401386f50d6a001400380150002000c24a934702de1be436a86f50da636ac33f803d0dc500560018495093611ac0008017002a37b200bc001000612549a3849b093a05bc01386d50da619fc145803d02761d1c65d925f199100560018ddb1b9a3534145826d1ac5001e00280010006016c37c86d50dea1b4c36b816f286a160c9a38b691bb601dcad6816d05c2077c0da4005800a000400180270dea005435a8017006a162400a8001268e000c00280270dea1ad400b80350046126c003820d01c207f412380391bda33e46c78de31bb637346d5804d05be035c279902307d6478c00d8dba80731b4c001805b0daa1b5c33f964300d20ea4019c03f02bd001e2358001268e)))) (q (q (ReplayFast.packedGroup 6 0x2cdc10a85d50b26007c00e8243025606d465c4013803e21b40094039a946000201bc0cf001d00ce00b8570804f258ca5c4025802e1a1a010c07f26d21f3a00fd463000100660828ac6802b022c1d84013803a090c167812b1e4d00460658598801f044c0194005800210f404f8554800300f4002800100a9001615d8004801702e406b80bb0d9602b2002c0050079001e2aa84c32c8e03ac05f8331057614b2001c083014201aa000c0012cc60062000c07500325ad400c800f06764d5415494c526f61a64005807301e2007c0039199002a0004009803b012a010c0438efd00721bfc05a86cb0ce6011c285969d000609140ae8da91b3634746d2877f1b4100060788019001e001c00f833b26aa0aa4a62937b0d32002c008810701fe000457786c52c5600840478efd095219cc285802500de08fc12280611d560172012c2890c9100864a287e500dd004619d9355055253149bd813903da2bbc2628000800f0cec9aa82a9298a03e412e8041004a04e40038aef0dc2004200fc019001e0cec9aa8091055203c400f800710b22dfa00fc0f106764d54154937b0d320dbc00889450d9604e402180871dfa00e405a8673008e142c28a969d093e117a007c0f100160064039801d002a106c00f8021279a0122005c52900310016002800f009e002c0138547068e00840268fa1084601b400c4027809e002c1488073006e003a005c04f001e009c005805300e600de0248021006e0d1c026948880a7006403c92c7072e108c1cf80708017013c013800b00c9009e0078347009a003c1a587a30ed201540108057003e014c013807d208a01ec00c8049031202e405d4057803e014c1a587a30ed2002c024807d004d013e02b804e80db002c05c84e480af015c007808500da006434d834701c24c84039408580ae003c02a8021296a01cc13091c280af003c1a3804d81be008201bc26100a9000e01a8bd70006015c7d0400f803a0052002c08b006a00fc007804d006e072c00280890d9e02141d883b5004a0bdc3184089806a17940354037801e00dc04d80bc806f003c0268037006a00fc078808900d6536c2f681db2e1a028c1da80ed109e02c4052809c814739748c180a50f422122044c0f10d9e0ed40eb9170809b00d405180d4801f00d401f80f10742013400780b5017a02ec28b8384809b59441da83b30d9a4a82007c03501e20e8400281cb01120764b86884f004a0ed40078085017619b42be804c811300d40448709015e02f40fe9270815f022401a80c101ce03a405780f1074203cc11192be81e7088c1d940c1818225ec0fd963900d502261128940800b022400280ba81e3022c07885b901aa03c401b898b003103c600c803501160aa41f7803f076602d403a81110e1103b61da83b304124e2a05ec08b006a02f2070c0e10029038e86c80d321c5038602a834d009d037e00a8115003d03764ca80c3059d036603d804681af002c05c80bc81ab01ec035407f891201fa069c47100fd034623a807e819f11ec03f40cb88fe01fa064c47700fd031e23c807e818b14ac03f40c38cb601fa035c5a900d502f62d5806a817716b403540b9895e01aa05ac4b500d502ae0d0806a814b12ac03540a38b8e01aa050c5c900d5026e2e2806a8123068c035408b833601aa044c56700d502162b4806a810716c4035407b8ac201aa022c045024d01e604f802080eb01d45e240778a4601fa03ac2a90031000e00196d880e7000c61d4071800603c2037c003015501b60018c4280af000c19c405580062a32029c00316b1013e0018c4a8093000c5e6403d80062ca2013c003184d00860018bf4803f000c52240198006312200ac00315b9003e8f0806a801b025c4a98e9d1f160c8414b4005896e01aa001c00d007a0eec25080030c160062001c00d0dca000c2508137000a007c02a83910572163438440038092009c9e4810b00060082006c03d0776005401e800d0c0201549638433001d0036024800d00321d3c08a8b2307422902024cbef264200f200ac0050079003600a803d0032013c024800d00d6015421d8438809300f4027806b0c020a44a5a804900a9013e304803c802b29bc01e829117e624840278015166e00141ad81c10ade20cc41b83d50f7a54748978e2129ce0bac06a404f80aa00f2024c3db0a3900f60018be127920064089803d0006042c013802180420124a2b8b1a8093000c600403d80062742013c01d00061c4200fd32104a1006600e8ad7003a2af400c86ea800b1fdc0024019905a000c38980b6802b16dc02b4011807a3fb4afd95b12bf60aa4029400f809e01aa000c0490001000e001800f087d000e00780850006202400a8b070856524c0078085037e007c587400f83820044353806d004e15bc41b87bd001e2c0400c833b0cfa000a036c011001e026c5e34027802207043538027001e000c1e28afe804f00442b7882d0382003c1e394b31601006600881c1001e009a008c00f00222c1c00c833b00d62054027401980060056038806a80230044007c00f00de01fc036856f105a070433b400f80f601dc03680030dca01e40a880152886029400c82a7072201cc08c811f160a003c07e401580f2000c03b806f00fe01b40e0861300ea0cec1c482a926aa005442c844d034e12a42f98391119e19cc927850b12a101d603c815100da) (ReplayFast.packedGroup 6 0x349e78086801b00341a587a310062fcc0208bd72672013c062400d8a8a0d2a004c219006e4ce2000c001030600240208082801300040358068800f00f4000c0410001001601d8a2480030004002800d05020a52000c005000e00040b7817b03020034050828108a6009cb1b905701c25d0a000c04f286a0034000873b0011001e0278005017a52d400d95ad01ca03542ae850b0026007c00380a4803f00743d28f268027001405e801b0a3603942ae80130aaa17cc02d80c317de005c0104013800a02f4009401b800a011c6d294b5017a0074009812b018a2b1c5eb806300a601c2003c00d01320a040338f71142900160028c77008e013ca1a800d003a000437b8007105e0022003c095008e013c00e812b003e004c00d8f51008e06a2002c00d0072003404c8005009e001c96b804b0676007402392b10b06016c06094d2800f00142c18047009e00746d280cf000e3ed40148095060652840aa809d00aa3d1a014c00d0072013c8e98da50af600a42dd80d88053011c027801d0256004c06e8f46800f013c6d280cb000a15ec2c18047001a026494b80bf0166027422c80ad0606001c00e90ed208e3efc7a881b50bae00ac0d78714800f003404c80ad00b6011c00e80450fce021414c400580b6013c0028b35001a02640568029005e00b40278555000e137c776400780b6013c0784005809e00c406980d1019236940038d9b00ca013c00284d309ba11642bf80d8800f013c01880d11b4a0194064805b008e003404c801d015a1554261804d00be1c9c394874b0e6a01247df80070296137c1bd8edd1e4e02040d781b4800f0034027803101a603240688da500ca02640568555009a017c393874b00923efc2bf87bf0d6e20ac03e80e321aa07a401f8235000e42e203ec00d009e00c406480d11b4a019404c80ad0aaa013402f87270e9601247df857f009e155426e84d301b1013602d8a0d019a137c0a5404980b6011c027800d06b60074b729229027a052c79380ef2bcd00c6006835b006215fc7db804d00ca40fc066922902ae491a018c031001a45e402d804f0092210c0028b348093027c02d804f1672210c2aa4031a1be013c026804900ca40fc023804f003a3e9421e84df1e9200c47804065808e0034256809a809b016c0278b348093433c14f90e0807f130c0698eff2dc2239c86840278dee076200fc083003a0e9c00f400d801a52d4006804f004e011c3118c3f167a0a14058880e806700d401f401f81ce3c9a006c091006601fc020804f001602540068c39018a01945f0400d8082013c04a804d003e01f404680330016024410c815100fe0124006945f0b3629ba024c01d025606d4024400d803e010400e85bb001a025c07980df09da5bec7d2915b050a035c1474091809e024c0488095812a02b2049c04713a10246023802593be00944dc408d80364b2a03fc04f00fa00cc020801d159e01fc023898e80ff1a2c005801d02a230c455e8adb002e031430b880b267101f6027807d003e011c4ea407d803e00746178ad500de2fa2019c01f003a02540278047010e02b4019807d00e601d4037c0172a6d00ce0438047003a01fc03d806d00de044c0194071814a012200fc04f008202f400f804d8aaa01346d2401f803e024403880bd0082007405c851b01d6011c04980b1011a467c7d2800901760a62049c047012201c405e801d0126203c61f8fa5053209fc05d4093808e146c0488071017a41cca1a8093053202141778c1a81d7024403886f7012e3a74ac084110d3a3e4402380d68173007c05e8041012201c437b801d1b4a02e402380f28173010405e8da50d6e007c04880710dee007407580470172131c14c40eb81d6021200fc041017a011c00e81b5003d004e00e8047002503ce05c800d86b2003200fc01d010604ac7a8801f1e4d03c686b90cf019239f206ec0c500c50136026800a804700ec50e401f803e0372003c01f000d0006011800081db092c00040e987fe0002073c01f04e9027e04f800081c3007c5c740df803e441a06bc01f03b9035600f83528183007c2cf40bd82c6000205dc01f07f502e600f88c28013007c00440b5803e194a057c01f083502b68cb8000814b007c4ca40a3803e4be2050d3870001027600f95728137007c8fa40998dba000204ac6db0001024636c8000811f1bf40004089803e2d22043c01f166d021600f83308107007c121407f803e267203ec01f153901ee00f8a9e80f3007c5054075803e265a039c01f168d01c6379800080df007c5ab406d803e2d32035c6f10001019647a933880c300ec50d405d900e177202bc03b13e501569588468809f163c000404d818a55da01fc4470001002e000800b0dfa027c60b803f0d16307436c801d2a42271c5eb8017009900fe000800b013e305c5eb8017003a2b1c37e85df14f2193c01f804d138e0e8c51790d6809b2f5c56380191f41002e00e804d17ae01540278423175e16eca008b151842022c005404f80022f5c5639537009d01560008bd7009a2b1c6128c17002e030ca9b861d1842271c1308a790746366c21e9545162901365638a33007604540268c1700a7005c7d0404d822a3e84211804c809f164c4e3404da58e3082024c001003e162c17240478b260002021c0c5013100ee01d8bd70083162c000403d8726000201dc01f0002)) (q (ReplayFast.packedGroup 4 0x104002800b01d20004006801700263f1c5168047242200444b74013801a3f1c0068a2d008e028c908812b1e61002e02780030016021c00b800d1f8e021c00b801301d200cc03c4013810e002400680472a6e01d2005c003001201cc074808880130024001803300090026004804f0d16003400b85df0006011c005804113060c847e3897512a603b2005c009009e01bc0064009809e002400380928013001c5f0800d000e044c036804100163e8406d87ff00110036027807b0006023c04f8047131e0104563800d157a02dc00b8051155e01dc99c82210ffd003603d8047131e01045638219009e015c041812b001a3cc4008829f018e0172008c2190ae61fcc3f58010801b011c0da4007813e000e0238003000e4c844ed4007800627440278024800700740018007022605440da800d0772004c583400d8006001c089808700822fcc02780430031001e0038151000606d41dc80131535001e0278041158e001c56d8ac7018a016403d4003803a00340018ad6802700d400a808b06860004a9e4007843201ea001c01d001a2a6c009801d000e00340a8801b06220c7c05a80af2d6a1b3c36683431fda54e45a080ab0006156c669804f014d006e3248013802600740068abd008200345638a4b00f60c24a84933b0f6d004e00e8adb001b) (q (ReplayFast.packedGroup 1 0x104514800100160034030941b12d604ac052800f1e620a7c0084009800a0184054800c800b000c00480050046005c0238009004600341d38fa0800b) (ReplayFast.packedGroup 0 0x13c00e8007000600cc0238009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33863 : (runProg 6 (evenMask 217) (s33863,get4 s33863 0) p33863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h69 h82 h84 h94 h106 h107 h108 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33863 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7348,(R u1 Z5 1)⟩,⟨(R u71 Z745 71),Z4954,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1655 u94 94),(R (R (R Z5827 u45 45) u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z269,(R Z4083 u106 106),(R Z7546 u82 82),Z269⟩,⟨(R u84 Z952 84),Z5305,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1839 u44 44),Z6006,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2852,(R Z6842 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4511 u63 63) u127 127),Z7797,(R u65 Z427 65)⟩,⟨Z1182,(R (R (R Z5541 u29 29) u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6246,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),(R Z6994 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 Z590 108),Z4782,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1392,Z5693,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2223 107) 108),(R u61 Z6499 61),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3503,Z7193,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R (R Z7401 u28 28) u82 82),(R u65 Z32 65)⟩,⟨Z783,(R Z5018 u106 106),Z783,Z783⟩,⟨Z1706,(R (R (R Z5849 u53 53) u63 63) u127 127),Z1706,Z1706⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z6756,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4237 u53 53),Z7617,(R Z298 u69 69)⟩,⟨Z1051,Z5352,Z1051,Z1051⟩,⟨(R Z1893 u45 45),(R Z6062 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2888,Z6864,Z2888,Z2888⟩⟩,⟨⟨Z478,(R (R (R Z4585 u63 63) u106 106) u127 127),(R Z7830 u116 116),Z478⟩,⟨(R u84 Z1221 84),(R (R Z5581 u29 29) u53 53),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2036,Z6318,Z2036,Z2036⟩,⟨Z3335,(R Z7051 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z641,Z4842,Z641,Z641⟩,⟨(R u84 Z1438 84),(R Z5714 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,(R u61 (R Z6547 u28 28) 61),Z2334,Z2334⟩,⟨Z3568,(R Z7225 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R Z7447 u28 28),(R u65 Z66 65)⟩,⟨Z806,(R (R (R Z5053 u53 53) u63 63) u127 127),Z806,Z806⟩,⟨Z1761,(R (R Z5867 u63 63) u127 127),Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z6784,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4311 u63 63) u127 127),Z7705,(R u71 (R Z333 u69 69) 71)⟩,⟨Z1082,(R Z5394 u45 45),Z1082,Z1082⟩,⟨(R Z1923 u69 69),Z6126,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2952 121),Z6908,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4670 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1279 121),(R Z5634 u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,(R (R u61 Z6367 61) u82 82),Z2067,Z2067⟩,⟨Z3386,Z7113,Z3386,Z3386⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4884,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5746 u63 63) u127 127),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2423 u43 43) u45 45),Z6606,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3642,(R Z7256 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,(R Z4019 u45 45),(R Z7472 u116 116),Z163⟩,⟨Z882,(R (R Z5257 u63 63) u127 127),Z882,Z882⟩,⟨(R u107 Z1799 107),(R u61 Z5959 61),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2689 u20 20),Z6807,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4417 u29 29) u63 63) u127 127),(R (R Z7752 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5448,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1965,Z6182,Z1965,Z1965⟩,⟨(R u121 Z3059 121),Z6938,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z573,(R (R Z4727 u63 63) u127 127),Z573,Z573⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5659 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R u61 Z6431 61),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3445,Z7157,Z3445,Z3445⟩⟩,⟨⟨Z705,(R (R Z4903 u63 63) u127 127),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z6666 u116 116),Z2482,Z2482⟩,⟨Z3677,(R Z7285 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7360 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4986,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),(R (R Z5833 u45 45) u53 53),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6730,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z4098,(R Z7551 u82 82),Z286⟩,⟨(R u84 Z1002 84),Z5310,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1844 u44 44),(R Z6022 u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2858,(R Z6847 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z436,Z4530,Z7802,Z436⟩,⟨Z1197,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1197,Z1197⟩,⟨(R u71 Z2012 71),Z6262,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3315 u127 127),Z7002,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z599,(R Z4795 u53 53),Z599,Z599⟩,⟨Z1423,(R (R Z5697 u63 63) u127 127),Z1423,Z1423⟩,⟨(R u108 (R u107 Z2273 107) 108),(R u61 Z6511 61),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3521,Z7197,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7406 u82 82),(R u1 Z36 1)⟩,⟨Z790,Z5036,Z790,Z790⟩,⟨Z1726,(R Z5853 u53 53),Z1726,Z1726⟩,⟨Z2620,(R Z6762 u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z4254,(R Z7645 u28 28),(R u7 Z316 7)⟩,⟨Z1058,Z5361,Z1058,Z1058⟩,⟨Z1900,Z6074,Z1900,Z1900⟩,⟨(R (R Z2904 u54 54) u64 64),Z6869,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4627 u45 45),(R Z7846 u116 116),(R Z488 u106 106)⟩,⟨(R u84 Z1225 84),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2045,Z6330,Z2045,Z2045⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩,⟨⟨(R Z649 u69 69),(R Z4855 u53 53),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1485,(R (R (R Z5731 u45 45) u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2344 u125 125),(R u61 (R Z6559 u28 28) 61),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3575,Z7231,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,(R Z3935 u106 106),Z7454,Z88⟩,⟨Z810,Z5206,Z810,Z810⟩,⟨Z1765,(R (R (R Z5871 u53 53) u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z6788,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R Z7716 u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5403,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6915 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4683,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5639 u53 53),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2071,(R (R u61 Z6383 61) u82 82),Z2071,Z2071⟩,⟨Z3415,(R Z7130 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z683,Z4889,Z683,Z683⟩,⟨Z1582,Z5750,Z1582,Z1582⟩,⟨Z2431,Z6618,Z2431,Z2431⟩,⟨Z3649,Z7266,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4038,Z7478,(R u84 Z183 84)⟩,⟨Z917,(R Z5270 u106 106),Z917,Z917⟩,⟨Z1814,Z5970,Z1814,Z1814⟩,⟨Z2758,Z6811,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4466 u63 63) u127 127),(R (R Z7761 u28 28) u116 116),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z5488,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1974 u118 118),(R Z6194 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6944 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z577,Z4744,Z577,Z577⟩,⟨Z1370,(R Z5666 u106 106),Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R u61 Z6447 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3456,(R Z7172 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),Z4930,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1637,Z1637⟩,⟨Z2488,(R u61 Z6687 61),Z2488,Z2488⟩,⟨Z3696,(R Z7293 u82 82),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7378,(R u65 Z19 65)⟩,⟨Z770,Z4996,Z770,Z770⟩,⟨(R u65 Z1692 65),(R (R (R Z5837 u45 45) u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z6740,Z2556,Z2556⟩⟩,⟨⟨Z290,Z4111,(R Z7590 u28 28),Z290⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5320,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u108 Z1849 108),Z6034,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2873 u127 127),(R Z6854 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z453,(R (R Z4551 u63 63) u127 127),(R Z7817 u116 116),Z453⟩,⟨(R u84 Z1209 84),(R Z5567 u29 29),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),(R u61 Z6291 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7017,Z3321,Z3321⟩⟩,⟨⟨Z626,(R (R Z4822 u29 29) u53 53),Z626,Z626⟩,⟨(R u84 Z1428 84),(R Z5702 u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R u61 Z6527 61) u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3530,(R Z7203 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7418,(R u1 Z40 1)⟩,⟨Z797,Z5040,Z797,Z797⟩,⟨Z1741,(R Z5857 u53 53),Z1741,Z1741⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z6769 u28 28),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4274 u106 106),Z7668,(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),(R (R Z5374 u45 45) u106 106),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1908,(R (R u61 Z6095 61) u116 116),Z1908,Z1908⟩,⟨Z2924,(R Z6881 u116 116),Z2924,Z2924⟩⟩,⟨⟨(R Z492 u106 106),(R Z4643 u45 45),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1232,(R (R Z5607 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2053,(R (R u61 Z6343 61) u116 116),Z2053,Z2053⟩,⟨Z3359,(R Z7080 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z653,(R Z4863 u106 106),Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z5738,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),(R u61 (R Z6567 u28 28) 61),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3611,Z7242,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3975,Z7460,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5227 u29 29) u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R u61 Z5911 61),Z1788,Z1788⟩,⟨Z2669,(R Z6794 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z341 7),(R Z4374 u29 29),(R Z7742 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5409,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6150,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6922 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z546,Z4702,Z546,Z546⟩,⟨Z1317,(R Z5648 u53 53),Z1317,Z1317⟩,⟨Z2075,(R (R u61 Z6399 61) u82 82),Z2075,Z2075⟩,⟨Z3427,(R (R Z7135 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z691,(R (R Z4893 u63 63) u127 127),Z691,Z691⟩,⟨Z1591,(R (R (R (R Z5767 u45 45) u63 63) u106 106) u127 127),Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z6626,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3656,Z7272,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z189,Z4058,(R Z7505 u82 82),Z189⟩,⟨(R Z940 u20 20),(R (R Z5288 u45 45) u53 53),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1822,Z5982,Z1822,Z1822⟩,⟨(R (R Z2767 u118 118) u125 125),Z6818,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4482 u45 45),Z7769,(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5506,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6210,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u108 Z3116 108),Z6964,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z582 108),Z4748,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1375,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1375,Z1375⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6466,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3472,Z7181,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4936 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,(R Z5786 u106 106),Z1641,Z1641⟩,⟨(R u108 Z2493 108),Z6716,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3713,Z7300,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R Z7390 u116 116),(R u65 Z25 65)⟩,⟨Z777,(R (R Z5011 u63 63) u127 127),Z777,Z777⟩,⟨(R u65 Z1700 65),Z5844,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z6746 u116 116),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4199 u29 29),Z7605,(R Z294 u69 69)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z5333 u29 29),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1857,(R Z6046 u82 82),Z1857,Z1857⟩,⟨(R Z2877 u127 127),Z6860,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z467,(R Z4570 u106 106),Z7822,Z467⟩,⟨(R u84 Z1215 84),(R Z5575 u29 29),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2024,(R u61 Z6307 61),Z2024,Z2024⟩,⟨Z3326,(R Z7039 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z632,(R Z4834 u53 53),Z632,Z632⟩,⟨Z1433,(R (R Z5706 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2323,(R Z6538 u28 28),Z2323,Z2323⟩,⟨Z3547,(R Z7209 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7442 u116 116),(R u1 Z45 1)⟩,⟨Z801,Z5044,Z801,Z801⟩,⟨Z1754,(R (R Z5861 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2656,(R Z6777 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z329 71),Z4294,(R Z7689 u28 28),(R u71 Z329 71)⟩,⟨(R Z1075 u69 69),(R Z5379 u106 106),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1919 u69 69),(R u61 Z6111 61),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2928 u118 118),Z6904,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z514,Z4650,Z514,Z514⟩,⟨(R u121 Z1271 121),(R (R Z5628 u45 45) u53 53),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,(R Z6358 u82 82),Z2059,Z2059⟩,⟨Z3378,(R Z7105 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4867 u63 63) u106 106) u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1553,(R (R Z5742 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6590,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3616,(R Z7251 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R Z7466 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),(R u61 Z5935 61),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2677,(R Z6798 u82 82),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u29 29),(R Z7747 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,Z6166,Z1955,Z1955⟩,⟨(R u121 Z3046 121),Z6927,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,(R Z4714 u53 53),Z557,Z557⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5652 u63 63) u127 127),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2079,(R u61 Z6419 61),Z2079,Z2079⟩,⟨Z3437,Z7152,Z3437,Z3437⟩⟩,⟨⟨(R Z701 u94 94),(R Z4899 u53 53),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1604 u127 127),(R Z5774 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6642,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3668,Z7278,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4074,(R (R Z7526 u28 28) u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5297 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,Z5994,Z1830,Z1830⟩,⟨Z2825,Z6832,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4494,Z7777,(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5531 u29 29) u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z6226 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R Z6980 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z586,Z4771,Z586,Z586⟩,⟨Z1388,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2219 107) 108),(R u61 Z6491 61),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3495,Z7189,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z736 71),(R Z4948 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,(R Z5823 u45 45),Z1651,Z1651⟩,⟨(R u108 Z2499 108),Z6720,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3754,(R Z7333 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7355 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4960,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u94 94),(R Z5829 u45 45),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2541 121),Z6726,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,(R Z4090 u45 45),(R Z7547 u82 82),Z270⟩,⟨Z958,(R (R Z5306 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1840 u44 44),Z6010,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2854,(R Z6843 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),(R Z4514 u106 106),Z7798,(R u65 Z428 65)⟩,⟨Z1184,(R (R (R Z5547 u29 29) u53 53) u106 106),Z1184,Z1184⟩,⟨(R u7 Z1997 7),Z6250,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3304 126),(R Z6995 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4783 u63 63) u127 127),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1393,(R Z5694 u53 53),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6502,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3505,Z7194,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R Z7402 u82 82),(R u65 Z33 65)⟩,⟨Z785,(R Z5019 u106 106),Z785,Z785⟩,⟨Z1712,Z5850,Z1712,Z1712⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),Z6757,(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u53 53),(R Z7625 u116 116),(R u7 Z306 7)⟩,⟨Z1053,Z5357,Z1053,Z1053⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 (R Z6063 u28 28) 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2897,Z6866,Z2897,Z2897⟩⟩,⟨⟨Z480,(R (R (R Z4586 u63 63) u106 106) u127 127),Z7831,Z480⟩,⟨Z1222,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),Z1222,Z1222⟩,⟨Z2041,(R u61 Z6319 61),Z2041,Z2041⟩,⟨Z3337,(R Z7068 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z644,Z4846,Z644,Z644⟩,⟨(R u84 Z1440 84),(R Z5715 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,(R Z6550 u28 28),Z2336,Z2336⟩,⟨Z3569,Z7226,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R Z7448 u28 28),(R u65 Z68 65)⟩,⟨Z807,(R (R Z5055 u63 63) u127 127),Z807,Z807⟩,⟨(R Z1762 u106 106),(R (R Z5868 u63 63) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2661 u116 116),Z6785,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z334,Z4322,(R Z7710 u116 116),Z334⟩,⟨Z1088,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1088,Z1088⟩,⟨Z1924,(R Z6130 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z6910,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z522,(R (R Z4671 u63 63) u127 127),Z522,Z522⟩,⟨(R u121 Z1280 121),Z5635,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,(R Z6370 u82 82),Z2068,Z2068⟩,⟨Z3388,(R Z7118 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4885 u53 53),Z679,Z679⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5747 u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R u61 Z6607 61),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,⟨Z3644,Z7259,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4022,Z7473,(R Z164 u20 20)⟩,⟨Z884,(R Z5258 u106 106),Z884,Z884⟩,⟨(R u107 Z1802 107),Z5962,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2691 u20 20),(R Z6808 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4419 u29 29) u63 63) u127 127),(R Z7753 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z6186,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6939,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z574,(R (R Z4730 u63 63) u127 127),Z574,Z574⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5660,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6442 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3447,(R Z7161 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z4921,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5779 u53 53) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R Z6682 u116 116),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3689,Z7286,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7361 u28 28),(R u1 Z15 1)⟩,⟨Z754,(R Z4987 u53 53),Z754,Z754⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6733,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z4099,(R (R Z7559 u82 82) u116 116),Z287⟩,⟨(R u84 Z1004 84),(R (R Z5311 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1845,(R (R u61 Z6023 61) u116 116),Z1845,Z1845⟩,⟨Z2863,Z6848,Z2863,Z2863⟩⟩,⟨⟨Z440,Z4531,Z7809,Z440⟩,⟨(R Z1203 u20 20),(R (R Z5563 u29 29) u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2013 71),Z6266,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7009,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u29 29),Z4796,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),Z5699,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6514,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3522,Z7199,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7409 u82 82) u116 116),(R u1 Z37 1)⟩,⟨Z794,Z5037,Z794,Z794⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,⟨Z2623,Z6764,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),(R Z4259 u29 29),(R (R Z7650 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1060,(R (R Z5362 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1902,Z6082,Z1902,Z1902⟩,⟨Z2912,(R Z6872 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z489 u106 106),(R Z4630 u45 45),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u84 Z1226 84),(R Z5594 u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2047,(R u61 Z6331 61),Z2047,Z2047⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩,⟨⟨(R Z650 u69 69),Z4856,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1487,(R Z5734 u53 53),Z1487,Z1487⟩,⟨(R Z2345 u125 125),(R (R Z6562 u28 28) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3579,Z7233,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,Z7455,(R u7 (R u1 Z89 1) 7)⟩,⟨Z811,(R (R Z5207 u63 63) u127 127),Z811,Z811⟩,⟨Z1768,(R (R Z5872 u63 63) u127 127),Z1768,Z1768⟩,⟨Z2665,Z6790,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z4358,Z7717,(R u7 Z338 7)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨Z1937,(R u61 Z6139 61),Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6916,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4686,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5641,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2072,(R Z6390 u82 82),Z2072,Z2072⟩,⟨Z3422,(R Z7131 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z685,(R Z4890 u53 53),Z685,Z685⟩,⟨Z1584,(R (R Z5751 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u107 Z2432 107),(R u61 Z6619 61),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3651,Z7267,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4042,Z7480,(R u84 Z184 84)⟩,⟨Z928,(R (R Z5273 u53 53) u106 106),Z928,Z928⟩,⟨Z1818,(R u61 Z5971 61),Z1818,Z1818⟩,⟨Z2761,Z6812,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4467 u63 63) u127 127),(R Z7762 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z5491,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u118 118),Z6198,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6945,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z578,Z4745,Z578,Z578⟩,⟨Z1372,(R (R Z5668 u53 53) u106 106),Z1372,Z1372⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6450,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3469,Z7173,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R (R Z5783 u53 53) u106 106),Z1638,Z1638⟩,⟨Z2489,(R Z6702 u116 116),Z2489,Z2489⟩,⟨Z3708,(R Z7297 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7381 u116 116),(R u65 Z21 65)⟩,⟨Z771,Z4999,Z771,Z771⟩,⟨(R u65 Z1694 65),(R Z5839 u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6741,Z2560,Z2560⟩⟩,⟨⟨Z291,Z4114,(R Z7592 u28 28),Z291⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5321,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1851,Z6038,Z1851,Z1851⟩,⟨Z2874,Z6856,Z2874,Z2874⟩⟩,⟨⟨Z456,(R (R Z4559 u45 45) u106 106),Z7818,Z456⟩,⟨Z1210,(R (R Z5568 u29 29) u53 53),Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R Z6294 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R Z7020 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z628,(R (R (R Z4825 u29 29) u63 63) u127 127),Z628,Z628⟩,⟨(R u84 Z1429 84),(R Z5703 u53 53),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6530,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3533,(R Z7204 u82 82),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7421 u116 116),(R u1 Z41 1)⟩,⟨Z798,(R (R Z5041 u63 63) u127 127),Z798,Z798⟩,⟨Z1744,(R Z5858 u53 53),Z1744,Z1744⟩,⟨Z2651,Z6770,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),(R Z4275 u106 106),(R Z7671 u116 116),(R u71 Z322 71)⟩,⟨(R Z1072 u69 69),(R Z5376 u106 106),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1909,Z6098,Z1909,Z1909⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z6883 u116 116),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z493,(R (R (R Z4645 u45 45) u63 63) u127 127),Z493,Z493⟩,⟨(R u121 Z1265 121),(R Z5611 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,Z6346,Z2055,Z2055⟩,⟨Z3372,(R Z7083 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z654,(R (R Z4864 u53 53) u106 106),Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5739 u53 53),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6570,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3612,Z7243,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,Z7461,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),(R (R Z5231 u29 29) u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),(R u61 (R Z5915 u28 28) 61),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2671,(R Z6795 u82 82),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),(R Z4379 u29 29),(R Z7743 u28 28),(R u7 Z342 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5410,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z1951,(R u61 Z6151 61),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6924,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,(R (R Z4706 u63 63) u127 127),Z547,Z547⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5649 u53 53) u63 63) u127 127),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2076,Z6406,Z2076,Z2076⟩,⟨Z3428,(R Z7136 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z693,Z4895,Z693,Z693⟩,⟨(R Z1601 u127 127),(R (R Z5770 u53 53) u106 106),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2451 u127 127),Z6630,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3658,Z7273,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4059,(R (R Z7510 u82 82) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u20 20),(R (R (R Z5291 u45 45) u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1824,Z5986,Z1824,Z1824⟩,⟨(R (R Z2769 u118 118) u125 125),Z6822,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4483 u45 45),Z7771,(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5511 u29 29) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6214,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3119 u116 116),(R Z6972 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z583,Z4749,Z583,Z583⟩,⟨Z1378,(R Z5682 u45 45),Z1378,Z1378⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6474,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3488,Z7182,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z4942 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1642,Z1642⟩,⟨Z2495,(R Z6717 u82 82),Z2495,Z2495⟩,⟨Z3715,Z7301,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z7391,(R u65 Z26 65)⟩,⟨Z778,(R Z5015 u106 106),Z778,Z778⟩,⟨(R u65 Z1701 65),Z5845,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6749,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R Z295 u69 69),Z4211,(R Z7610 u116 116),(R Z295 u69 69)⟩,⟨Z1023,(R (R (R Z5339 u29 29) u63 63) u127 127),Z1023,Z1023⟩,⟨(R u108 Z1859 108),(R (R u61 Z6047 61) u82 82),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2878,(R Z6861 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z469,(R (R Z4575 u53 53) u106 106),Z7824,Z469⟩,⟨Z1217,(R (R (R Z5576 u29 29) u63 63) u127 127),Z1217,Z1217⟩,⟨Z2030,(R Z6310 u28 28),Z2030,Z2030⟩,⟨Z3327,Z7042,Z3327,Z3327⟩⟩,⟨⟨Z635,Z4835,Z635,Z635⟩,⟨(R u84 Z1434 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2325,(R u61 (R Z6539 u28 28) 61),Z2325,Z2325⟩,⟨Z3550,(R Z7210 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7444 u28 28),(R u65 Z62 65)⟩,⟨Z803,(R (R Z5046 u63 63) u127 127),Z803,Z803⟩,⟨Z1757,(R (R Z5862 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2657,(R Z6779 u82 82),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z330 71),Z4303,(R Z7690 u28 28),(R u71 Z330 71)⟩,⟨Z1076,(R Z5380 u106 106),Z1076,Z1076⟩,⟨(R Z1920 u69 69),(R Z6114 u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2930 u116 116) u118 118),Z6905,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨(R Z515 u43 43),Z4651,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1274 121),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,(R (R Z6362 u28 28) u82 82),Z2061,Z2061⟩,⟨Z3382,Z7107,Z3382,Z3382⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4877 u45 45),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1558,(R Z5743 u53 53),Z1558,Z1558⟩,⟨(R u126 Z2394 126),(R Z6594 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3618,(R Z7252 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z4007,Z7468,Z141⟩,⟨(R u65 Z856 65),(R Z5243 u53 53),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R (R u61 Z5947 61) u116 116),Z1794,Z1794⟩,⟨Z2678,(R Z6799 u82 82),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z362 71),(R Z4402 u29 29),(R Z7748 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6932 u82 82),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4718 u53 53) u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1341,(R Z5653 u106 106),Z1341,Z1341⟩,⟨Z2080,Z6422,Z2080,Z2080⟩,⟨Z3439,Z7153,Z3439,Z3439⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4900 u53 53) u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1605 u127 127),(R (R Z5775 u53 53) u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6646 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3670,Z7280,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z4075,(R (R (R Z7529 u28 28) u82 82) u116 116),Z247⟩,⟨(R u84 Z947 84),Z5300,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z5998,Z1831,Z1831⟩,⟨Z2832,(R Z6837 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z421 65),Z4506,(R Z7780 u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5532 u29 29) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),Z6230,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z6985,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4774 u106 106),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1389,Z5687,Z1389,Z1389⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3498,Z7190,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4949,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R (R Z5824 u45 45) u53 53),Z1652,Z1652⟩,⟨Z2500,(R Z6721 u28 28),Z2500,Z2500⟩,⟨Z3756,Z7338,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7356 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R (R (R Z4978 u29 29) u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u94 94),(R (R (R Z5831 u45 45) u63 63) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2542 121),Z6728,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z284,(R Z4091 u45 45),(R Z7549 u82 82),Z284⟩,⟨Z969,(R Z5308 u53 53),Z969,Z969⟩,⟨(R Z1842 u44 44),(R u61 Z6011 61),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2855,(R Z6845 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4515 u106 106),Z7800,(R u65 Z430 65)⟩,⟨Z1191,(R (R Z5548 u29 29) u106 106),Z1191,Z1191⟩,⟨(R u71 Z2007 71),(R u61 Z6251 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3305 126),(R Z6996 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u108 Z592 108),Z4793,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1421,Z5695,Z1421,Z1421⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6506,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3517,Z7195,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R Z7404 u82 82),(R (R u65 Z34 65) u69 69)⟩,⟨Z787,(R (R (R Z5020 u63 63) u106 106) u127 127),Z787,Z787⟩,⟨Z1723,(R (R Z5851 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2613,Z6759,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z4246,Z7636,(R u7 Z314 7)⟩,⟨Z1054,Z5358,Z1054,Z1054⟩,⟨Z1898,Z6070,Z1898,Z1898⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6867 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z483,(R (R (R Z4587 u63 63) u106 106) u127 127),(R Z7832 u116 116),Z483⟩,⟨Z1223,(R Z5584 u29 29),Z1223,Z1223⟩,⟨Z2042,Z6322,Z2042,Z2042⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4848 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1443,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1443,Z1443⟩,⟨Z2339,(R u61 (R Z6551 u28 28) 61),Z2339,Z2339⟩,⟨Z3570,Z7227,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨Z808,(R (R Z5056 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1763 u106 106),(R Z5869 u53 53),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2662 u116 116),Z6786,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4330 u106 106),Z7712,(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5397,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R u61 (R Z6131 u28 28) 61),Z1925,Z1925⟩,⟨(R u121 Z2955 121),Z6911,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4674,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1282,(R (R Z5637 u63 63) u127 127),Z1282,Z1282⟩,⟨Z2069,(R Z6374 u82 82),Z2069,Z2069⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩,⟨⟨Z680,Z4886,Z680,Z680⟩,⟨Z1580,(R Z5748 u53 53),Z1580,Z1580⟩,⟨(R u107 Z2428 107),Z6610,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3645,Z7260,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4026,Z7474,(R Z166 u20 20)⟩,⟨(R Z887 u20 20),(R (R Z5267 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),(R u61 Z5963 61),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2692 u20 20),Z6809,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z367 71),Z4422,(R Z7754 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5467 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1971 u118 118),Z6190,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3071,Z6940,Z3071,Z3071⟩⟩,⟨⟨Z575,(R (R Z4731 u63 63) u127 127),Z575,Z575⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5661,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R u61 Z6443 61) u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3452,(R Z7165 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z710 7),Z4924,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5780 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2486 108),(R (R u61 Z6683 61) u116 116),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3690,(R Z7290 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7370,(R u1 Z17 1)⟩,⟨Z758,Z4988,Z758,Z758⟩,⟨(R u1 Z1672 1),(R Z5835 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6735,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z288,Z4102,Z7571,Z288⟩,⟨(R u84 Z1013 84),(R (R Z5312 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1846 108),Z6026,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2864,Z6849,Z2864,Z2864⟩⟩,⟨⟨Z450,(R Z4537 u53 53),(R Z7810 u116 116),Z450⟩,⟨(R Z1205 u20 20),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),Z6270,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7014 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z621 u45 45),Z4797,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1426,Z5700,Z1426,Z1426⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6522,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3524,(R Z7200 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,Z7415,(R u1 Z38 1)⟩,⟨Z795,(R Z5038 u53 53),Z795,Z795⟩,⟨Z1731,Z5855,Z1731,Z1731⟩,⟨Z2632,(R Z6765 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z4266,Z7653,(R u71 Z319 71)⟩,⟨Z1064,Z5370,Z1064,Z1064⟩,⟨Z1903,Z6090,Z1903,Z1903⟩,⟨Z2913,Z6875,Z2913,Z2913⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4635 u45 45) u53 53),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1227 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2048,Z6338,Z2048,Z2048⟩,⟨Z3355,Z7077,Z3355,Z3355⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4858 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1490,Z5736,Z1490,Z1490⟩,⟨(R Z2346 u125 125),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3606,(R Z7238 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3955,Z7456,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z814 1),Z5210,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R u61 Z5875 61),Z1771,Z1771⟩,⟨Z2667,(R Z6791 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R (R Z7739 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5406,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R Z1946 u46 46),Z6142,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2962 121),Z6917,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4689 u63 63) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5642 u63 63) u127 127),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2073,(R (R Z6394 u82 82) u116 116),Z2073,Z2073⟩,⟨Z3424,(R Z7132 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z687,Z4891,Z687,Z687⟩,⟨Z1585,(R (R Z5752 u63 63) u127 127),Z1585,Z1585⟩,⟨(R u107 Z2434 107),(R Z6622 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3652,Z7269,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4046 u63 63) u127 127),(R Z7481 u116 116),(R u84 Z186 84)⟩,⟨Z935,(R Z5275 u106 106),Z935,Z935⟩,⟨Z1819,(R Z5974 u82 82),Z1819,Z1819⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4470,(R (R Z7766 u28 28) u116 116),Z386⟩,⟨(R u71 Z1158 71),Z5496,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1976 u118 118),Z6202,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6949 u28 28) u82 82),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4746,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1373,(R Z5669 u106 106),Z1373,Z1373⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R u61 Z6451 61),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3470,(R Z7178 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,(R (R Z5784 u53 53) u106 106),Z1639,Z1639⟩,⟨Z2490,(R Z6710 u116 116),Z2490,Z2490⟩,⟨Z3710,Z7298,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7382,(R u65 Z22 65)⟩,⟨Z774,(R (R Z5001 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6743,Z2576,Z2576⟩⟩,⟨⟨Z292,(R (R Z4119 u63 63) u127 127),(R (R Z7595 u28 28) u116 116),Z292⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z5329 u29 29),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u108 Z1853 108),Z6042,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2875 u127 127),Z6857,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z459,(R Z4566 u106 106),Z7820,Z459⟩,⟨Z1212,(R (R (R Z5571 u29 29) u63 63) u127 127),Z1212,Z1212⟩,⟨(R u71 Z2022 71),Z6298,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7021,Z3323,Z3323⟩⟩,⟨⟨Z629,Z4832,Z629,Z629⟩,⟨(R u84 Z1431 84),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2286 108),(R u61 Z6531 61),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3545,(R (R Z7205 u28 28) u82 82),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7427,(R u1 Z43 1)⟩,⟨Z799,Z5042,Z799,Z799⟩,⟨Z1750,(R (R (R Z5859 u53 53) u63 63) u127 127),Z1750,Z1750⟩,⟨Z2652,Z6772,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),(R Z4283 u45 45),Z7672,(R u71 Z327 71)⟩,⟨(R Z1073 u69 69),(R Z5377 u106 106),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1911,Z6102,Z1911,Z1911⟩,⟨(R (R Z2926 u116 116) u118 118),Z6902,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z496,(R (R (R Z4646 u45 45) u63 63) u127 127),Z496,Z496⟩,⟨(R u121 Z1268 121),(R (R Z5613 u53 53) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2057,(R Z6350 u82 82),Z2057,Z2057⟩,⟨Z3373,(R Z7084 u82 82),Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4865 u106 106),Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),Z5740,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6574,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,(R Z7249 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,Z7463,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),(R (R (R Z5234 u29 29) u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),(R u61 Z5919 61),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2672,(R (R Z6796 u28 28) u82 82),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4383 u29 29) u106 106),(R Z7745 u28 28),(R u7 Z343 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5411 u63 63) u127 127),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z1952,Z6158,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6925,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,(R (R Z4707 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1337 u94 94),Z5650,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2077,(R u61 Z6407 61),Z2077,Z2077⟩,⟨Z3430,Z7145,Z3430,Z3430⟩⟩,⟨⟨Z696,(R (R Z4897 u63 63) u127 127),Z696,Z696⟩,⟨(R Z1602 u127 127),(R Z5772 u106 106),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,Z6634,Z2454,Z2454⟩,⟨Z3661,Z7275,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R (R Z7520 u82 82) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),(R Z5294 u53 53),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R Z5990 u28 28),Z1825,Z1825⟩,⟨(R (R Z2770 u118 118) u125 125),Z6824,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4486,(R Z7774 u116 116),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R (R (R Z5520 u29 29) u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R u61 Z6215 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),Z6975,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z584,(R (R Z4750 u63 63) u127 127),Z584,Z584⟩,⟨Z1381,(R Z5684 u45 45),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2216 107) 108),(R u61 Z6475 61),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3489,Z7183,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),Z4946,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1649,Z1649⟩,⟨(R u108 Z2497 108),Z6718,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3750,Z7302,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R Z7398 u82 82),(R u65 Z27 65)⟩,⟨Z779,(R Z5016 u106 106),Z779,Z779⟩,⟨(R u65 Z1703 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6750 u82 82),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4215 u106 106),Z7613,(R Z296 u69 69)⟩,⟨(R Z1044 u29 29),Z5347,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1862 108),Z6054,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2884,Z6862,Z2884,Z2884⟩⟩,⟨⟨Z472,(R Z4579 u106 106),(R Z7825 u116 116),Z472⟩,⟨(R u84 Z1219 84),(R (R Z5577 u29 29) u53 53),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2032,(R u61 (R Z6311 u28 28) 61),Z2032,Z2032⟩,⟨Z3328,(R Z7043 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z637,(R (R Z4837 u63 63) u127 127),Z637,Z637⟩,⟨(R u84 Z1435 84),(R Z5712 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2330,(R Z6542 u28 28),Z2330,Z2330⟩,⟨Z3564,Z7220,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7445 u28 28),(R u65 Z63 65)⟩,⟨Z804,(R (R Z5050 u63 63) u127 127),Z804,Z804⟩,⟨(R Z1759 u106 106),(R (R (R Z5865 u53 53) u63 63) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2658,Z6780,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z4306,(R (R Z7695 u28 28) u116 116),(R u71 Z331 71)⟩,⟨Z1077,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1077,Z1077⟩,⟨(R Z1921 u69 69),Z6118,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2949 121),Z6906,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4654,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1276 121),Z5632,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2062,(R (R u61 (R Z6363 u28 28) 61) u82 82),Z2062,Z2062⟩,⟨Z3384,(R Z7108 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4882 u45 45) u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1559,Z5744,Z1559,Z1559⟩,⟨(R Z2396 u106 106),Z6602,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,(R Z4010 u106 106),Z7469,Z159⟩,⟨(R Z859 u82 82),(R (R Z5246 u63 63) u127 127),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u107 Z1796 107),Z5954,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2680,(R Z6800 u82 82),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4407 u29 29) u53 53),(R Z7749 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1961,(R Z6178 u82 82),Z1961,Z1961⟩,⟨(R u121 Z3048 121),(R Z6936 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R Z4719 u53 53) u63 63) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1358,Z5656,Z1358,Z1358⟩,⟨Z2081,Z6426,Z2081,Z2081⟩,⟨Z3441,Z7155,Z3441,Z3441⟩⟩,⟨⟨(R Z703 u94 94),Z4901,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z5776 u106 106),Z1606,Z1606⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6650,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3672,(R Z7281 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z267,Z4079,(R Z7532 u82 82),Z267⟩,⟨(R u84 Z948 84),Z5301,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1834,Z6002,Z1834,Z1834⟩,⟨(R Z2848 u53 53),(R Z6840 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4509 u63 63) u127 127),Z7781,(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5534 u29 29) u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R u61 Z6231 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3301 126),(R Z6990 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4777,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨(R u108 (R u107 Z2221 107) 108),(R u61 (R Z6495 u28 28) 61),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3500,Z7191,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z4950,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1653 u94 94),(R Z5825 u45 45),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2504,Z6723,Z2504,Z2504⟩,⟨Z3757,(R Z7343 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R Z7357 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4985,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,(R (R Z5832 u45 45) u53 53),Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z6729 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z285,Z4095,(R (R Z7550 u82 82) u116 116),Z285⟩,⟨(R u84 Z1001 84),(R (R (R Z5309 u53 53) u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1843 u44 44),Z6018,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2857,(R (R Z6846 u28 28) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R Z4523 u45 45),(R Z7801 u116 116),(R u65 Z431 65)⟩,⟨Z1196,(R (R (R (R Z5550 u29 29) u63 63) u106 106) u127 127),Z1196,Z1196⟩,⟨(R u71 Z2010 71),(R Z6254 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3306 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,Z4794,Z593,Z593⟩,⟨(R u84 Z1422 84),Z5696,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2241 107),(R u61 Z6507 61),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3519,Z7196,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7405 u82 82),Z35⟩,⟨Z788,(R (R (R Z5035 u45 45) u63 63) u127 127),Z788,Z788⟩,⟨Z1724,(R (R Z5852 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2619,Z6761,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4251 u63 63) u127 127),(R Z7641 u116 116),(R u7 Z315 7)⟩,⟨Z1056,Z5360,Z1056,Z1056⟩,⟨Z1899,(R u61 Z6071 61),Z1899,Z1899⟩,⟨(R (R Z2900 u54 54) u64 64),Z6868,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z487,(R Z4623 u45 45),Z7834,Z487⟩,⟨Z1224,(R (R (R Z5585 u29 29) u63 63) u127 127),Z1224,Z1224⟩,⟨Z2044,(R u61 Z6323 61),Z2044,Z2044⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z647 u69 69),Z4852,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1484,(R (R Z5728 u45 45) u53 53),Z1484,Z1484⟩,⟨(R Z2342 u125 125),(R Z6558 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3572,(R Z7228 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3931,(R (R Z7451 u28 28) u116 116),(R Z87 u82 82)⟩,⟨Z809,(R Z5198 u106 106),Z809,Z809⟩,⟨(R Z1764 u106 106),(R (R (R Z5870 u53 53) u63 63) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2663 u116 116),Z6787,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4346,Z7713,(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5402 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,Z6134,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z6912,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4679 u53 53),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1288,Z5638,Z1288,Z1288⟩,⟨Z2070,(R Z6382 u82 82),Z2070,Z2070⟩,⟨Z3413,(R Z7129 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z682,(R (R Z4888 u63 63) u127 127),Z682,Z682⟩,⟨Z1581,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1581,Z1581⟩,⟨Z2429,(R u61 Z6611 61),Z2429,Z2429⟩,⟨Z3647,Z7265,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4030,(R Z7477 u116 116),(R u84 Z181 84)⟩,⟨(R Z888 u20 20),(R (R Z5269 u45 45) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1808 107),Z5966,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2757,Z6810,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),Z4450,(R (R Z7757 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),(R u61 Z6191 61),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),Z6941,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4734,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1368,(R (R Z5662 u63 63) u127 127),Z1368,Z1368⟩,⟨(R u121 Z2126 121),Z6446,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3454,(R Z7170 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),(R Z4927 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5781 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),Z6686,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3691,(R Z7292 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7377,(R u1 Z18 1)⟩,⟨Z765,(R (R Z4990 u63 63) u127 127),Z765,Z765⟩,⟨(R u65 Z1689 65),(R (R (R Z5836 u45 45) u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z6738 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z289,(R Z4107 u53 53),Z7581,Z289⟩,⟨(R u84 (R Z1017 u82 82) 84),Z5315,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1848,(R u61 Z6031 61),Z1848,Z1848⟩,⟨(R Z2872 u127 127),Z6851,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z452,(R Z4539 u53 53),(R Z7815 u116 116),Z452⟩,⟨(R Z1207 u20 20),(R Z5566 u29 29),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6286 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,Z7016,Z3319,Z3319⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4798 u63 63) u127 127),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1427,(R (R Z5701 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6526 u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3528,Z7201,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,Z7416,(R u1 Z39 1)⟩,⟨Z796,Z5039,Z796,Z796⟩,⟨Z1739,(R (R Z5856 u63 63) u127 127),Z1739,Z1739⟩,⟨(R (R Z2634 u49 49) u59 59),Z6766,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u71 Z320 71),Z4267,Z7667,(R u71 Z320 71)⟩,⟨Z1067,(R (R Z5372 u63 63) u127 127),Z1067,Z1067⟩,⟨Z1905,(R Z6094 u116 116),Z1905,Z1905⟩,⟨Z2914,(R Z6876 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R Z491 u106 106),(R Z4639 u45 45),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1228,(R Z5604 u53 53),Z1228,Z1228⟩,⟨Z2052,(R Z6342 u116 116),Z2052,Z2052⟩,⟨Z3357,Z7079,Z3357,Z3357⟩⟩,⟨⟨Z652,(R Z4862 u106 106),Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5737 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6566 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,Z7241,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3974,(R Z7459 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z817 1),Z5215,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u43 43),(R (R u61 Z5899 61) u82 82),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2668,(R Z6793 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4365 u63 63) u127 127),(R Z7741 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5407 u63 63) u127 127),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z6143 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,(R (R Z4691 u63 63) u127 127),Z540,Z540⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5646 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,(R Z6398 u82 82),Z2074,Z2074⟩,⟨Z3425,(R Z7134 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z689,Z4892,Z689,Z689⟩,⟨Z1590,(R (R (R Z5764 u45 45) u53 53) u106 106),Z1590,Z1590⟩,⟨(R u107 Z2438 107),(R (R u61 Z6623 61) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3653,(R Z7270 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4055,Z7482,(R u84 Z187 84)⟩,⟨(R Z938 u20 20),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6816 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z387,(R Z4474 u106 106),(R (R Z7768 u28 28) u116 116),Z387⟩,⟨(R u71 Z1161 71),(R (R (R Z5505 u53 53) u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨Z3104,(R (R Z6957 u82 82) u116 116),Z3104,Z3104⟩⟩,⟨⟨(R u108 Z581 108),(R Z4747 u53 53),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1374,(R Z5670 u106 106),Z1374,Z1374⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6462,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3471,Z7179,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R (R (R (R Z5785 u53 53) u63 63) u106 106) u127 127),Z1640,Z1640⟩,⟨(R u108 Z2491 108),Z6715,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3712,Z7299,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,Z7383,(R u65 Z23 65)⟩,⟨Z776,(R Z5008 u53 53),Z776,Z776⟩,⟨(R u65 Z1698 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),Z6745,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨Z293,Z4191,(R Z7596 u28 28),Z293⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5332 u29 29) u45 45),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z1855 108),(R u61 Z6043 61),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2876 u127 127),Z6858,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z462,(R Z4567 u106 106),(R Z7821 u116 116),Z462⟩,⟨(R u84 Z1213 84),(R (R Z5573 u29 29) u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),Z6306,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R Z7025 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z631,Z4833,Z631,Z631⟩,⟨Z1432,Z5705,Z1432,Z1432⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z6534 u28 28),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3546,(R Z7208 u82 82),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7437,(R u1 Z44 1)⟩,⟨Z800,(R Z5043 u53 53),Z800,Z800⟩,⟨Z1751,Z5860,Z1751,Z1751⟩,⟨Z2655,Z6774,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4291,(R Z7676 u116 116),(R u71 Z328 71)⟩,⟨(R Z1074 u69 69),(R (R Z5378 u53 53) u106 106),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1914,Z6110,Z1914,Z1914⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6903 u82 82),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z499,(R (R (R Z4647 u45 45) u63 63) u127 127),Z499,Z499⟩,⟨(R u121 Z1270 121),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R Z6354 u82 82),Z2058,Z2058⟩,⟨Z3375,(R (R Z7093 u82 82) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z663,(R Z4866 u106 106),Z663,Z663⟩,⟨(R Z1499 u125 125),Z5741,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6582,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3615,(R Z7250 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,Z7465,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),(R Z5237 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,(R u61 Z5923 61),Z1792,Z1792⟩,⟨Z2674,(R Z6797 u82 82),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4391 u29 29) u45 45),(R (R Z7746 u28 28) u116 116),(R u7 Z344 7)⟩,⟨Z1129,(R (R (R Z5414 u53 53) u63 63) u127 127),Z1129,Z1129⟩,⟨Z1954,(R Z6162 u116 116),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6926,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,(R Z4711 u53 53),Z551,Z551⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5651 u63 63) u127 127),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2078,Z6418,Z2078,Z2078⟩,⟨Z3433,(R Z7150 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R Z699 u94 94),(R Z4898 u53 53),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1603 u127 127),(R (R (R Z5773 u63 63) u106 106) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2463,(R u61 Z6635 61),Z2463,Z2463⟩,⟨Z3663,(R Z7276 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4067 u29 29),(R (R Z7524 u28 28) u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5296,Z943,Z943⟩,⟨Z1828,(R u61 (R Z5991 u28 28) 61),Z1828,Z1828⟩,⟨(R Z2771 u125 125),Z6831,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,Z7776,(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5530 u29 29),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6222,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),Z6976,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4768,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1384,(R Z5685 u45 45),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6486 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3491,(R Z7188 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),Z4947,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1650,(R (R (R Z5822 u45 45) u63 63) u127 127),Z1650,Z1650⟩,⟨(R u108 Z2498 108),Z6719,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3753,(R (R Z7310 u28 28) u82 82),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7400 u82 82),(R u65 Z31 65)⟩,⟨Z780,(R (R Z5017 u53 53) u106 106),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z5848 u53 53),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6754 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4223 u45 45),(R Z7616 u116 116),(R Z297 u69 69)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5351 u63 63) u127 127),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z1867 u116 116),Z6058,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2885,Z6863,Z2885,Z2885⟩⟩,⟨⟨Z477,(R Z4582 u106 106),Z7826,Z477⟩,⟨(R u84 Z1220 84),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2035,Z6314,Z2035,Z2035⟩,⟨Z3333,Z7048,Z3333,Z3333⟩⟩,⟨⟨Z638,Z4838,Z638,Z638⟩,⟨(R u84 Z1437 84),(R (R Z5713 u53 53) u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2332,(R Z6546 u28 28),Z2332,Z2332⟩,⟨Z3566,Z7222,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R Z7446 u28 28),(R u65 Z65 65)⟩,⟨Z805,(R Z5052 u53 53),Z805,Z805⟩,⟨(R Z1760 u106 106),Z5866,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,(R Z6783 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4310 u63 63) u127 127),Z7698,(R u71 Z332 71)⟩,⟨Z1079,(R (R Z5393 u45 45) u53 53),Z1079,Z1079⟩,⟨(R Z1922 u69 69),Z6122,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2951 121),(R Z6907 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4666,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1277 121),Z5633,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2064,(R Z6366 u82 82),Z2064,Z2064⟩,⟨Z3385,Z7111,Z3385,Z3385⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4883,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),Z5745,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2401,(R u61 Z6603 61),Z2401,Z2401⟩,⟨Z3620,(R (R Z7255 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4011 u106 106),Z7471,(R Z162 u20 20)⟩,⟨Z873,Z5253,Z873,Z873⟩,⟨Z1797,Z5958,Z1797,Z1797⟩,⟨Z2683,(R (R Z6804 u82 82) u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z364 71),(R Z4411 u29 29),(R Z7751 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5430 u29 29) u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1963,(R (R u61 Z6179 61) u82 82),Z1963,Z1963⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6937,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4721,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1362 u25 25) u28 28),Z5658,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2082,Z6430,Z2082,Z2082⟩,⟨Z3443,(R Z7156 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4902 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,(R Z5777 u106 106),Z1614,Z1614⟩,⟨(R u108 Z2481 108),Z6654,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3675,Z7284,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z268,(R Z4082 u106 106),(R (R Z7544 u82 82) u116 116),Z268⟩,⟨(R u84 Z950 84),(R (R Z5302 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1837,(R u61 Z6003 61),Z1837,Z1837⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z6841 u28 28),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4510 u63 63) u127 127),(R Z7789 u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R (R Z5538 u29 29) u53 53),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R (R u61 Z6239 61) u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),(R Z6993 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z589,(R Z4780 u53 53),Z589,Z589⟩,⟨Z1391,(R (R Z5692 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6498,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3501,(R Z7192 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4951 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1654 u94 94),(R Z5826 u45 45),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3759,Z7346,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33863 ok33863)
