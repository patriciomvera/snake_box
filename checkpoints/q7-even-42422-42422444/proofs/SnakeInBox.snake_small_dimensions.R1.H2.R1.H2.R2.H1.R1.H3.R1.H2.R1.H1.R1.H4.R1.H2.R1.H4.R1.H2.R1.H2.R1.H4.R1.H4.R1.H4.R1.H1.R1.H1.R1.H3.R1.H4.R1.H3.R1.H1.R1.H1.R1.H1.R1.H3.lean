import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31119 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119852807700491) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 900814490588217388) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595131529) (lf 123159932829786) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126035161941164210) (lf 792710506137124876) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11610988677) (lf 7379508360984463310872) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 117659824472116) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1130485979774369812) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 108862389141536) (lf 3244301) (lf 3244301))) (node (node (lf 963870386017198226) (lf 8855473066865280729112) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 30239992635415) (lf 1026920777712959542) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288977) (lf 138004279885860) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 15570812990) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 8412679153700431380508) (lf 1564833) (lf 1564833)) (node (lf 14161600707) (lf 8855419045659984740416) (lf 14161600707) (lf 14161600707)) (node (lf 16175145189) (lf 138003608223832) (lf 16175145189) (lf 16175145189)) (lf 3342703))) (node (node (node (lf 1597587) (lf 13422362635) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 8486529189186280128556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14631395522) (lf 9150666047623862812768) (lf 14631395522) (lf 14631395522)) (node (lf 25233924214) (lf 720657310145576980) (lf 25233924214) (lf 25233924214))) (node (node (lf 5436219409) (lf 8855256894083166552088) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215052822) (lf 16845553686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227927) (lf 1044928583044513828) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929301) (lf 810733698726395932) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629418) (lf 105560230330426) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 122059750096976) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 8486529180390187106332) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495621) (lf 136352327729216) (lf 13490495621) (lf 13490495621)) (node (lf 1941733) (lf 7305586267904576503816) (lf 1941733) (lf 1941733)) (lf 3539321))) (node (node (node (lf 11074084997) (lf 1117024657037197323) (lf 11074084997) (lf 11074084997)) (node (lf 15637717129) (lf 8412535051706494795828) (lf 15637717129) (lf 15637717129)) (node (lf 5302214727) (lf 1130480481410842632) (lf 5302214727) (lf 5302214727)) (node (lf 17249018097) (lf 108861718052886) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944596496403) (lf 7896107267041817853976) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607917) (lf 8412580088802280210486) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 1130507970409906202) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326241) (lf 111061815083046) (lf 3326241) (lf 3326241))) (node (node (lf 10404369013426299748362) (lf 8264961085922410414108) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1432179870104207406) (lf 1080983764853276730) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1062977070778040484) (lf 1130534360165761072) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178833) (lf 1044943977952362558) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453062808) (lf 8486313016404165951532) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 118210990497987) (lf 8855464086054305038408) (lf 118210990497987) (lf 118210990497987)) (node (lf 1966319) (lf 130851011411976) (lf 1966319) (lf 1966319)) (lf 85769020735495))) (node (node (node (lf 79791760533807327459983364) (lf 9150287705672744402968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1409195) (lf 8412580087702768582708) (lf 1409195) (lf 1409195)) (node (lf 16175079633) (lf 1130525561388253192) (lf 16175079633) (lf 16175079633)) (node (lf 3318163) (lf 7674611231267590848538) (lf 3318163) (lf 3318163))) (node (node (lf 12147925125) (lf 117657945423896) (lf 12147925125) (lf 12147925125)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 1130512368859136032) (lf 745501) (lf 745501)) (node (lf 3457325) (lf 130853293113386) (lf 3457325) (lf 3457325))) (node (node (lf 88521223397525) (lf 1116978477548388380) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231151776) (lf 7896107289032050409536) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 131407143297191) (lf 1130534361105285182) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 1071984267951456326) (lf 3342687) (lf 3342687))) (node (node (lf 8338730055520019054755) (lf 981879282807029804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 9150593984532266614870) (lf 48933703852101) (lf 48933703852101)) (node (lf 974947) (lf 127552476348424) (lf 974947) (lf 974947)) (lf 963869282075574279)))) (node (node (node (node (lf 286727) (lf 136347495383051) (lf 286727) (lf 286727)) (node (lf 15369347237) (lf 8486466138791496826924) (lf 15369347237) (lf 15369347237)) (node (lf 8560226109437932765320) (lf 1080983764853407834) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121147447) (lf 114358605185036) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 8412526029114077249560) (lf 385041) (lf 385041)) (node (lf 8707709976289488486564) (lf 119858847760436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14094467220) (lf 1130496974890811412) (lf 14094467220) (lf 14094467220)) (node (lf 3162383) (lf 15570567200) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 136349643374616) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 8855473083357955145782) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490641) (lf 16845684774) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211583) (lf 13154058308) (lf 3211583) (lf 3211583))) (node (node (lf 1826971) (lf 117658213859356) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 1008911876761583680) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 1130534363252768862) (lf 16712081641) (lf 16712081641)) (lf 3457393))) (node (node (node (lf 872488965) (lf 14630469639) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 1035922479409578028) (lf 12282290339) (lf 12282290339)) (node (lf 15906513093) (lf 8855473108646722584676) (lf 15906513093) (lf 15906513093)) (node (lf 140754200477928) (lf 9932832788) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 3422724115) (lf 1026904284635545624) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688749) (lf 981884780365168694) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 1130514567211335702) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3408153) (lf 104464611000356) (lf 3408153) (lf 3408153))) (node (node (lf 720660063086346376) (lf 8043591149838238384156) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953559213) (lf 981894675969933370) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 1130517867088445482) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 1900632) (lf 3342661) (lf 3342661))) (node (node (lf 10625756967207516176400) (lf 1035913683316555804) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1613957) (lf 8486466154184659615816) (lf 1613957) (lf 1613957)) (node (lf 62129856929895) (lf 720650713075810312) (lf 62129856929895) (lf 62129856929895)) (lf 3383707))) (node (node (node (lf 13221601413) (lf 6641530511643681980440) (lf 13221601413) (lf 13221601413)) (node (lf 127554490237064) (lf 900818886352912436) (lf 127554490237064) (lf 127554490237064)) (node (lf 7449731143) (lf 1130491476527284232) (lf 7449731143) (lf 7449731143)) (node (lf 17248952513) (lf 122055857782806) (lf 17248952513) (lf 17248952513))) (node (node (lf 29138736029701) (lf 8486403077401597247512) (lf 29138736029701) (lf 29138736029701)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 1130517866014703642) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 15570616358) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 8855256896282189807644) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1080987063388209210) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 16846028880) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8781587032269226901566) (lf 3342673) (lf 3342673))) (node (node (lf 3422855203) (lf 819749694074175532) (lf 3422855203) (lf 3422855203)) (node (lf 117661167575234) (lf 126457259802696) (lf 117661167575234) (lf 117661167575234)) (node (lf 62129856716849) (lf 855758701897170952) (lf 62129856716849) (lf 62129856716849)) (lf 819749693805658119))) (node (node (node (lf 13490004101) (lf 7084324427007554584600) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 7896107282434980642868) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1130488178260787212) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 111061009776666) (lf 3482023) (lf 3482023))) (node (node (lf 47832447000599) (lf 119856968712216) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 8265123229802647207990) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 1130525562998865952) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 104465416306736) (lf 3244337) (lf 3244337))) (node (node (lf 103914386186381) (lf 8043645193033766928412) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1130517868967493702) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457381) (lf 1044957173300052048) (lf 3457381) (lf 3457381))) (node (node (lf 55528894275619) (lf 1080958476085575724) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101460473106039095364) (lf 8855464093750886432854) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987)) (lf 12080021515)))) (node (node (node (node (lf 286739) (lf 105560230330375) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 981879283881033772) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 8486529217773582450784) (lf 1663051) (lf 1663051)) (node (lf 16712130791) (lf 7453340366678639755276) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 819738698957897752) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 8486529193584326639668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721043) (lf 1130525562193559572) (lf 52232775721043) (lf 52232775721043)) (node (lf 3293455) (lf 1044939577892519968) (lf 3293455) (lf 3293455))) (node (node (lf 18143619751945) (lf 7379472334386467536924) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 131953610063926) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709957996704) (lf 1130514568285077542) (lf 123709957996704) (lf 123709957996704)) (node (lf 3350935) (lf 13288276038) (lf 3350935) (lf 3350935))) (node (node (lf 999903581619568790) (lf 9150566931048665137180) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1459205866317692932) (lf 8486529200181396406336) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076604459) (lf 5534689829625983565832) (lf 61030076604459) (lf 61030076604459)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 125351439925259) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375714) (lf 131952938975276) (lf 126456052375714) (lf 126456052375714)) (node (lf 114362766885004) (lf 131956697071716) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056411) (lf 693636811892932630) (lf 2056411) (lf 2056411))) (node (node (lf 5570256915) (lf 8043645190834743672856) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672337) (lf 100062672142390) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348809) (lf 138004279771158) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 11006574628) (lf 3244315) (lf 3244315))) (node (node (lf 87971199090824) (lf 8855247889082935050268) (lf 87971199090824) (lf 87971199090824)) (node (lf 12684992669) (lf 1008923970718318650) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1130534359763107882) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 15973810286) (lf 3260743) (lf 3260743))) (node (node (lf 15100813469) (lf 10469851164) (lf 15100813469) (lf 15100813469)) (node (lf 47833655337027) (lf 8265123239698251857992) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856897071) (lf 6494019600652427411464) (lf 62129856897071) (lf 62129856897071)) (lf 1026904284635267083))) (node (node (node (lf 7231862348606289805445) (lf 7379400274593406222360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 1026919677798334516) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192777) (lf 1130500272620437512) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 109961363914776) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 8412616117599299239990) (lf 3959873587) (lf 3959873587)) (node (lf 6107521051) (lf 1130534358689366042) (lf 6107521051) (lf 6107521051)) (node (lf 3326247) (lf 96768432144426) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 900805692213379100) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 1080989262411497530) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 16846274670) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227993) (lf 1071984267414585406) (lf 3227993) (lf 3227993))) (node (node (lf 11476967587) (lf 8264961094718503436332) (lf 11476967587) (lf 11476967587)) (node (lf 126458200121538) (lf 136352864600136) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507192074449) (lf 7674728314962298044424) (lf 132507192074449) (lf 132507192074449)) (lf 1026915279751708683))) (node (node (node (lf 221195) (lf 8412490000317058220056) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 8855337974269622157364) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1761491) (lf 1130496974353940492) (lf 1761491) (lf 1761491)) (node (lf 3178761) (lf 7453340374375221149722) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238889312262) (lf 8855446045267516456984) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 119858981978166) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025195735) (lf 1130496975964553252) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424565) (lf 15570698288) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 864776897476165660) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 8486466149786613104704) (lf 5033746499) (lf 5033746499)) (node (lf 132506789404901) (lf 1130517869235929162) (lf 132506789404901) (lf 132506789404901)) (lf 3457383)) (node (node (lf 55528894275589) (lf 8043645201829859950636) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614661) (lf 126458199326806) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 738667310608580620) (lf 2023635) (lf 2023635)) (lf 1026920777309929483)))) (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8486511174787770613804) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 125359358771296) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781943) (lf 675621313871790100) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 8264961083723387158552) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 126455917625396) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 1130493676490096662) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 1044957170078826528) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421454868) (lf 774704904928591900) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1107986125593821334) (lf 981890277923356730) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859683) (lf 138004279902246) (lf 1859683) (lf 1859683)) (node (lf 3473729) (lf 114362765934666) (lf 3473729) (lf 3473729))) (node (node (lf 53328528777241) (lf 1008892085552283676) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543875) (lf 1035933474525855808) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 7453151213295266594824) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 15301640203) (lf 4630683653) (lf 4630683653)) (node (lf 11879637129) (lf 7379517383576880857140) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 738672808166719510) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 864774698452910104) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 7379562420672666271798) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106505241) (lf 1130494776270176282) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178785) (lf 96768163708966) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 7084369465202851627036) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244527) (lf 1008926169741606970) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603336999258325028) (lf 1130514568956166192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 1044942878440718398) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893785) (lf 810742494819418156) (lf 106113677893785) (lf 106113677893785)) (node (lf 98530627489893313900199942) (lf 1008916274808094792) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 114358336749576) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 819740897712504839))) (node (node (node (lf 581639) (lf 8412417942723020161048) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 7379562419573154644020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771728) (lf 1130512367248523272) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3252619) (lf 91269800181786) (lf 3252619) (lf 3252619))) (node (node (lf 10268876933) (lf 8486466127796380549144) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331868826) (lf 1130500274231050272) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309867) (lf 111062083518506) (lf 3309867) (lf 3309867))) (node (node (lf 2214830101) (lf 1026906483658801180) (lf 2214830101) (lf 2214830101)) (node (lf 106115557105825) (lf 131948912394298) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805324288199) (lf 1130517868430622782) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162463) (lf 999907975236354118) (lf 3162463) (lf 3162463))) (node (node (lf 12013854883) (lf 8855256905078282829868) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 119861129461846) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445818464107210014928) (lf 936823495189987336) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 11543085067))) (node (node (node (lf 80999653353768227677749252) (lf 94568200896536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8265105214304626065460) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 1130512367516958732) (lf 14698602707) (lf 14698602707)) (node (lf 3293449) (lf 127553684307994) (lf 3293449) (lf 3293449))) (node (node (lf 14429659287) (lf 1026904285038542872) (lf 14429659287) (lf 14429659287)) (node (lf 99517749035156) (lf 8855446061760190873654) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 1130511269615927332) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 108864402407486) (lf 3359031) (lf 3359031))) (node (node (lf 846763051944411276) (lf 7896107269240841109532) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 8265123235300205346880) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 1130534361910591562) (lf 136904835915977) (lf 136904835915977)) (lf 3457387)) (node (node (lf 11611185315) (lf 8855301941074556616748) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 136353804124246) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056371) (lf 93467883945996) (lf 2056371) (lf 2056371)) (lf 105557411708939))))) (node (node (node (node (node (lf 286725) (lf 125351036928011) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 109962706092076) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 9150612001129799385178) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023543) (lf 1044931879968833548) (lf 2023543) (lf 2023543))) (node (node (lf 11611119757) (lf 7896017195049270280216) (lf 11611119757) (lf 11611119757)) (node (lf 130304007577741) (lf 8265123228703135580212) (lf 130304007577741) (lf 130304007577741)) (node (lf 14161584277) (lf 1130491477332590612) (lf 14161584277) (lf 14161584277)) (node (lf 3260685) (lf 114359947362336) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8855464076158700388406) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288929) (lf 1130534359360454692) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 130854635290686) (lf 3440955) (lf 3440955))) (node (node (lf 1826977) (lf 8486466129995403804700) (lf 1826977) (lf 1826977)) (node (lf 15235342531) (lf 9150566950839874437184) (lf 15235342531) (lf 15235342531)) (node (lf 136904835899593) (lf 16846225496) (lf 136904835899593) (lf 136904835899593)) (lf 3375473))) (node (node (node (lf 1597603) (lf 1008923970718318603) (lf 1597603) (lf 1597603)) (node (lf 10847144912192639614982) (lf 1026915280154820652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027415749) (lf 131956428636256) (lf 14027415749) (lf 14027415749)) (node (lf 206716307161176) (lf 91269397528596) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 864791188308705334) (lf 7449468967) (lf 7449468967)) (node (lf 122609976533143) (lf 1130507970141470742) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 96768029491236) (lf 3277079) (lf 3277079))) (node (node (lf 84122774184073) (lf 7084360458003596869660) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 1080969471201902650) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459523) (lf 1130511270018580522) (lf 7181459523) (lf 7181459523)) (node (lf 3227973) (lf 15570960464) (lf 3227973) (lf 3227973))) (node (node (lf 10625612834976674545680) (lf 1026906484061798428) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15369576645) (lf 8043744296414825070664) (lf 15369576645) (lf 15369576645)) (node (lf 15906676909) (lf 675614716802023432) (lf 15906676909) (lf 15906676909)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 16107044875) (lf 13221568645) (lf 13221568645)) (node (lf 15637815433) (lf 8486322028001467220020) (lf 15637815433) (lf 15637815433)) (node (lf 6375989323) (lf 1130484879457419272) (lf 6375989323) (lf 6375989323)) (node (lf 17249018081) (lf 111060741341206) (lf 17249018081) (lf 17249018081))) (node (node (lf 29138736029715) (lf 8043681219631762702360) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174817457) (lf 8486367065097252634678) (lf 16174817457) (lf 16174817457)) (node (lf 66526426767385) (lf 1130511268944838682) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178789) (lf 114360350015526) (lf 3178789) (lf 3178789))) (node (node (lf 14698127515) (lf 8412535038512355262492) (lf 14698127515) (lf 14698127515)) (node (lf 1432179320012849198) (lf 14630469690) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1044961022799544484) (lf 16845881406) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211601) (lf 8781541996272953114686) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 8855247897879028072492) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 9150611991234194735176) (lf 127007083520195) (lf 127007083520195)) (node (lf 16108085478) (lf 7231979435594699227144) (lf 16108085478) (lf 16108085478)) (lf 85769020735499))) (node (node (node (lf 9740205138888510980100) (lf 85772107743256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11544125602) (lf 8486367063997741006900) (lf 11544125602) (lf 11544125602)) (node (lf 132506252353737) (lf 138004279656456) (lf 132506252353737) (lf 132506252353737)) (node (lf 3326211) (lf 765696604954247194) (lf 3326211) (lf 3326211))) (node (node (lf 6641530511650192507012) (lf 8265123213309972791320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 819754100241744018) (lf 963870382929657910) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794653) (lf 1130514567882424352) (lf 794653) (lf 794653)) (node (lf 3522861) (lf 7674701312056231444522) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397517) (lf 10469457948) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595480224) (lf 8265042170506912530496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805189808295) (lf 1130525565414785092) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375461) (lf 127556905533514) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 1026915279751823404) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 123159664394326) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 5682272791614206427148) (lf 974899) (lf 974899)) (lf 1026919677798285323)))) (node (node (node (node (lf 548871) (lf 475147) (lf 548871) (lf 548871)) (node (lf 12148056197) (lf 963864885371519020) (lf 12148056197) (lf 12148056197)) (node (lf 1044945627757707400) (lf 14630600794) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798679) (lf 9395961868) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 8486313005409049673752) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 8412724202890844700724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14094467220) (lf 1130500273425743892) (lf 14094467220) (lf 14094467220)) (node (lf 3211535) (lf 7674701306558673305632) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 6641602571436743295004) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 126456051843126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025113761) (lf 1130507971215212582) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 15570862148) (lf 3244351) (lf 3244351))) (node (node (lf 1564823) (lf 8412697168098940895260) (lf 1564823) (lf 1564823)) (node (lf 55530236715075) (lf 8855446067257749012544) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175145161) (lf 138004683096174) (lf 16175145161) (lf 16175145161)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 14630469643) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 14027366541) (lf 126459138850916) (lf 14027366541) (lf 14027366541)) (node (lf 17181909238) (lf 15570468884) (lf 17181909238) (lf 17181909238))) (node (node (lf 5570207763) (lf 1035911484024504344) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 1008906378532044854) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 1130517865746268182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490073) (lf 108862657576996) (lf 3490073) (lf 3490073))) (node (node (lf 87971199107220) (lf 8264952078723155656732) (lf 87971199107220) (lf 87971199107220)) (node (lf 12953559197) (lf 1026930672914726970) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 138000118513706) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 15972810840) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972785569808) (lf 8855473069064303984668) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15369543813) (lf 963880278534307912) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 6272631650169745866760) (lf 62129856929871) (lf 62129856929871)) (lf 774702701744422923))) (node (node (node (lf 11074183301) (lf 6715317487938654404632) (lf 11074183301) (lf 11074183301)) (node (lf 127555161342088) (lf 963869282075623476) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449862223) (lf 1130493675550572552) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 15570485270) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182728842672787832836) (lf 900803495471939608) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3959857203) (lf 7896107283534492270646) (lf 3959857203) (lf 3959857203)) (node (lf 6376087635) (lf 137999044771866) (lf 6376087635) (lf 6376087635)) (node (lf 3227943) (lf 130853024677926) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 9150404801462079504412) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 15033172026) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 2056280) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277139) (lf 999903577189843006) (lf 3277139) (lf 3277139))) (node (node (lf 2886000675) (lf 7084369473998944649260) (lf 2886000675) (lf 2886000675)) (node (lf 126457260597442) (lf 1117002666804592712) (lf 126457260597442) (lf 126457260597442)) (node (lf 202317723713616) (lf 8191210127429340741640) (lf 202317723713616) (lf 202317723713616)) (lf 819749693805658123))) (node (node (node (lf 13490135177) (lf 7379472332187444281368) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 8265042163909842763828) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 1130491476795719692) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 114359544709146) (lf 3514795) (lf 3514795))) (node (node (lf 10256632912558071889926) (lf 8412724187497681911832) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 169328347856916) (lf 8412697182392592056374) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913153249393756520526) (lf 138004279853088) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309873) (lf 108863462883376) (lf 3309873) (lf 3309873))) (node (node (lf 88521223348365) (lf 8265006121918684200988) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8043744292016778559552) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1130525565549002822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539301) (lf 127558247759960) (lf 3539301) (lf 3539301))) (node (node (lf 29140078338053) (lf 11543199788) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101424440460528091144) (lf 125358687682646) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1666396739890462770) (lf 7010456379322219577356) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 864791188308672523)))) (node (node (node (node (lf 548883) (lf 105560230330379) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 8855419034664868462636) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 1026943867457142880) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130775) (lf 8191210129628363997196) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 7084369463003828371480) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 8855464075059188760628) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1130534358286712852) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 891800693055733792) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233365) (lf 7895981168451274506268) (lf 48930482233365) (lf 48930482233365)) (node (lf 855784546461073558) (lf 136351656640566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 140752589668512) (lf 1130517866820010022) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375425) (lf 122059079008326) (lf 3375425) (lf 3375425))) (node (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 1026926275271098432) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098570) (lf 5682263782215928414216) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1080989262411497483) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 136350985551916) (lf 11879637157) (lf 11879637157)) (node (lf 129756332376204) (lf 136354743648356) (lf 129756332376204) (lf 129756332376204)) (node (lf 2105595) (lf 87970996813846) (lf 2105595) (lf 2105595))) (node (node (lf 10134659219) (lf 8265006119719660945432) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 1080963973643714614) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 1130534358420930582) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 15570599972) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 9150395794262824747036) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 1026938369496236090) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 55531981545509) (lf 16845766704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 7305793463174249873470) (lf 3293511) (lf 3293511))) (node (node (lf 12953329817) (lf 131951865233436) (lf 12953329817) (lf 12953329817)) (node (lf 56630151028807) (lf 9150566955237920948296) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076833871) (lf 104462731952136) (lf 61030076833871) (lf 61030076833871)) (lf 1080947480969019403))) (node (node (node (lf 73735) (lf 7895909108658213191704) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1035926877187293236) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843385361) (lf 16845438984) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195139) (lf 891795195497594902) (lf 3195139) (lf 3195139))) (node (node (lf 12147925139) (lf 8043744270026546003992) (lf 12147925139) (lf 12147925139)) (node (lf 3691405347) (lf 8486403093894271664182) (lf 3691405347) (lf 3691405347)) (node (lf 52232909840411) (lf 1130493677161185312) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 792726998811541546) (lf 3162411) (lf 3162411))) (node (node (lf 1946378261) (lf 963856087936090140) (lf 1946378261) (lf 1946378261)) (node (lf 175926222913568) (lf 15301640250) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608643271) (lf 1130511271360757822) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277145) (lf 936856480538820676) (lf 3277145) (lf 3277145))) (node (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 8265123247394833252438) (lf 1646665) (lf 1646665)) (node (lf 132507192074417) (lf 882780299661443080) (lf 132507192074417) (lf 132507192074417)) (lf 94565113888779))) (node (node (node (lf 352267) (lf 8486276976612030644248) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 9150485879449511854132) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1794259) (lf 1130500272888872972) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 8191210137324945391642) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238822162438) (lf 9150593950447406153752) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103915996881045) (lf 8412724203990356328502) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101321435) (lf 1130500274499485732) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 130853695766576) (lf 3473717) (lf 3473717))) (node (node (lf 720662262378037388) (lf 8855301932278463594524) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5570650179) (lf 963875880487796800) (lf 5570650179) (lf 5570650179)) (node (lf 128108608659657) (lf 138002265997386) (lf 128108608659657) (lf 128108608659657)) (lf 3359083)) (node (node (lf 10773132750418740527108) (lf 8265006130714777223212) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128106595147973) (lf 1117010363385987158) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023603) (lf 1044925282898968588) (lf 2023603) (lf 2023603)) (lf 100062672109579)))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 1008900881645305900) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175328519692063694858) (lf 126458870415456) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577650871) (lf 7305604288900155785236) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 8412535036313332006936) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 12080463924) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 1130494776001740822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 91270471270436) (lf 3277077) (lf 3277077))) (node (node (lf 10330573011789929414664) (lf 8855211860285916020764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220062870) (lf 1008911876090232890) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6913040483) (lf 1130534359494672422) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 13556711498) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293661) (lf 8855446047466539712540) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 126456722931776) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 666607517547266056) (lf 16175177957) (lf 16175177957)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 15435874315) (lf 4630814725) (lf 4630814725)) (node (lf 15637815463) (lf 7896026217641687826484) (lf 15637815463) (lf 15637815463)) (node (lf 5436465223) (lf 16107044970) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 91269531746326) (lf 2105533) (lf 2105533))) (node (node (lf 14161207443) (lf 8855301930079440338968) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 7896071254737473241142) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882073) (lf 1130496975293464602) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211553) (lf 104464745218086) (lf 3211553) (lf 3211553))) (node (node (lf 10404224881745549475850) (lf 7379517370382741323804) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 35738356211759) (lf 1026940568519524410) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 1130517867491098672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244363) (lf 7674737351848366751806) (lf 3244363) (lf 3244363))) (node (node (lf 123705863938201) (lf 7379508371979579588652) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217785703672605851654) (lf 9150593976835685220424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108085478) (lf 9127526408) (lf 16108085478) (lf 16108085478)) (lf 819740897712504843))) (node (node (node (lf 1122313) (lf 8486204919017992585240) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 7896071253637961613364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 1130514566271811592) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260675) (lf 7305658335394219212826) (lf 3260675) (lf 3260675))) (node (node (lf 12147957909) (lf 963853890255241240) (lf 12147957909) (lf 12147957909)) (node (lf 12148170915) (lf 8043744286519220420662) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331803290) (lf 16845635616) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375405) (lf 11409227818) (lf 3375405) (lf 3375405))) (node (node (lf 2214830093) (lf 1035913683047759900) (lf 2214830093) (lf 2214830093)) (node (lf 141300197630113) (lf 868410) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143526567) (lf 138001460691006) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 127556637098054) (lf 3211615) (lf 3211615))) (node (node (lf 15235080355) (lf 100067101294636) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 8412724221582542372950) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445818464107210014896) (lf 8191291192222633558024) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 819754091852234759))) (node (node (node (lf 9887580933094851559428) (lf 6715425574329711493144) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292621) (lf 8412679166894570913844) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1130514566540247052) (lf 14430134467) (lf 14430134467)) (node (lf 3326217) (lf 91270202834976) (lf 3326217) (lf 3326217))) (node (node (lf 118209782161559) (lf 8855464059666025971736) (lf 118209782161559) (lf 118209782161559)) (node (lf 846776247694688404) (lf 9150593966940080570422) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332690018385) (lf 1130512369127571492) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 111063425695806) (lf 3408183) (lf 3408183))) (node (node (lf 846764701413179532) (lf 8265042150715703230492) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161584323) (lf 8412697187890150195264) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 1130525566220091472) (lf 16712016103) (lf 16712016103)) (lf 3539307)) (node (node (lf 12148056227) (lf 105564659515436) (lf 12148056227) (lf 12148056227)) (node (lf 128106595147913) (lf 8412724223781565628506) (lf 128106595147913) (lf 128106595147913)) (node (lf 1859795) (lf 765688908372852748) (lf 1859795) (lf 1859795)) (lf 109955995090955))))) (node (node (node (node (node (lf 548869) (lf 7114014731) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 8265105209906579554348) (lf 12148121765) (lf 12148121765)) (node (lf 1044949476249747652) (lf 125358956118106) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121147495) (lf 104463000387596) (lf 8121147495) (lf 8121147495))) (node (node (lf 94568470126724) (lf 8043591147639215128600) (lf 94568470126724) (lf 94568470126724)) (node (lf 103915460010125) (lf 8412697181293080428596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1720516) (lf 1130493676355878932) (lf 1720516) (lf 1720516)) (node (lf 3293453) (lf 10738139168) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 10201415704) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 125356540198966) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223393) (lf 1130496976098770982) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 108864805060676) (lf 3473723) (lf 3473723))) (node (node (lf 1269911) (lf 963856089278496796) (lf 1269911) (lf 1269911)) (node (lf 14161633475) (lf 119859653066816) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 138004682096728) (lf 16712016101) (lf 16712016101)) (lf 3408241))) (node (node (node (lf 106663500726404) (lf 1026938369496236043) (lf 106663500726404) (lf 106663500726404)) (node (lf 10847144912193109417990) (lf 8855464070661142249516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027415693) (lf 136354475212896) (lf 14027415693) (lf 14027415693)) (node (lf 25233924184) (lf 108861583835156) (lf 25233924184) (lf 25233924184))) (node (node (lf 1543675923) (lf 963853888912834584) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 900819985864540214) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568553951430) (lf 1130511268676403222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293463) (lf 792723700276658212) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929289) (lf 7379508363183486566428) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414162721943142426) (lf 12885426234) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 1130512369530224682) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 130855843250256) (lf 3260741) (lf 3260741))) (node (node (lf 10625756950164750401552) (lf 8855464061865049227292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13490495621) (lf 8265105225299742343240) (lf 13490495621) (lf 13490495621)) (node (lf 1941677) (lf 1044917586049024008) (lf 1941677) (lf 1941677)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 16643981323) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 8855256909476329340980) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 17249018049) (lf 114359276273686) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465171) (lf 8265042148516679974936) (lf 29139004465171) (lf 29139004465171)) (node (lf 131954281685164) (lf 864791191127326774) (lf 131954281685164) (lf 131954281685164)) (node (lf 12691792317210438467608) (lf 1130512368456482842) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195173) (lf 11140792358) (lf 3195173) (lf 3195173))) (node (node (lf 120407060603027) (lf 8486322014807327686684) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575607) (lf 1026943867054456890) (lf 12953575607) (lf 12953575607)) (node (lf 1062975421309026468) (lf 16845946950) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244369) (lf 936853182003937342) (lf 3244369) (lf 3244369))) (node (node (lf 2617548835) (lf 9150395803058917769260) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 125357748158536) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958118) (lf 7305766411889671651336) (lf 1958118) (lf 1958118)) (lf 10469212171))) (node (node (node (lf 9740205143287027277830) (lf 6641602569237720039448) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400994) (lf 8855301945472603127860) (lf 1400994) (lf 1400994)) (node (lf 131956429430984) (lf 1130534357481406472) (lf 131956429430984) (lf 131956429430984)) (node (lf 3350935) (lf 8191120065332397817882) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 8412697165899917639704) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 191321466421276) (lf 1130517866417356832) (lf 191321466421276) (lf 191321466421276)) (node (lf 3178801) (lf 8781541985277836836906) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231053472) (lf 8412616123096857378880) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076870068535266394310) (lf 1130534361507938372) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391845) (lf 999913472794493008) (lf 3391845) (lf 3391845))) (node (node (lf 29140078338083) (lf 1035922479140782124) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 8486529212276024311894) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 82472767504396) (lf 811091) (lf 811091)) (lf 1116991671687872523)))) (node (node (node (node (lf 155659) (lf 963875879145439243) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 9150548925446248644652) (lf 15369412773) (lf 15369412773)) (node (lf 1044949476249747592) (lf 131956025983066) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798647) (lf 15570403340) (lf 7986798647) (lf 7986798647))) (node (node (lf 9961593105863934033926) (lf 8855247886883911794712) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 8707709976289488486540) (lf 8855446060660679245876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1605780) (lf 1130507970007253012) (lf 1605780) (lf 1605780)) (node (lf 3244303) (lf 855771896036704288) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233367) (lf 6715389547731715719196) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 12214681654) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345375905) (lf 1130511269750145062) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277119) (lf 111063962566726) (lf 3277119) (lf 3277119))) (node (node (lf 1826967) (lf 8486484144393913319452) (lf 1826967) (lf 1826967)) (node (lf 55530236715013) (lf 9150593972437638709312) (lf 55530236715013) (lf 55530236715013)) (node (lf 16712016073) (lf 6493884492663606050824) (lf 16712016073) (lf 16712016073)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 11543593004) (lf 15503646887) (lf 15503646887)) (node (lf 15906513037) (lf 1080989262411546724) (lf 15906513037) (lf 15906513037)) (node (lf 16712122600) (lf 891794095985967124) (lf 16712122600) (lf 16712122600))) (node (node (lf 1812127763) (lf 83569997725720) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 1026920777309962294) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568553853078) (lf 137998776336406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162395) (lf 111061680865316) (lf 3162395) (lf 3162395))) (node (node (lf 84122707067016) (lf 8412526031313100505116) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 13422362682) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 15571075166) (lf 3211591) (lf 3211591))) (node (node (lf 10805813401) (lf 126454307012636) (lf 10805813401) (lf 10805813401)) (node (lf 15369543813) (lf 9150548940839411433544) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929839) (lf 6493992579054663139336) (lf 62129856929839) (lf 62129856929839)) (lf 83566776221707))) (node (node (node (lf 13221666949) (lf 702645108646051864) (lf 13221666949) (lf 13221666949)) (node (lf 127555161325704) (lf 981883680853540916) (lf 127555161325704) (lf 127555161325704)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 1157561459784024256) (lf 7305766419586253045782) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10182836931262867980292) (lf 8855337958876459368472) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 8043681236124437119030) (lf 3557187619) (lf 3557187619)) (node (lf 6376087627) (lf 1130525562596212762) (lf 6376087627) (lf 6376087627)) (node (lf 3260711) (lf 1044939578295173158) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 100066027552796) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047604256) (lf 1035953265466703930) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 16846143582) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359063) (lf 127556100227134) (lf 3359063) (lf 3359063))) (node (node (lf 3422871587) (lf 7379517379178834346028) (lf 3422871587) (lf 3422871587)) (node (lf 1035945575462789314) (lf 13422641224) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 202317723713584) (lf 1044939576281907208) (lf 202317723713584) (lf 202317723713584)) (lf 94561892663307))) (node (node (node (lf 109961364447364) (lf 7895981166252251250712) (lf 109961364447364) (lf 109961364447364)) (node (lf 24741897609229) (lf 8412616116499787612212) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 1130493675819008012) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 10335485978) (lf 3547567) (lf 3547567))) (node (node (lf 10256777027746147745798) (lf 8486511163792654336024) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1387137825643986964) (lf 8486484158687564480566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312652513886286) (lf 1130534359092019232) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3375413) (lf 114361021104176) (lf 3375413) (lf 3375413))) (node (node (lf 103914654638229) (lf 8412580074508629049372) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 8265105220901695832128) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266164902) (lf 138004280164422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359079) (lf 130857453863000) (lf 3359079) (lf 3359079))) (node (node (lf 55528894341157) (lf 7379562415175108132908) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460469257547055112) (lf 1035945569153761366) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439)) (lf 963870381587218443)))) (node (node (node (node (lf 548899) (lf 1080969471201902599) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 119858310889516) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 8855464099248444571744) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130743) (lf 891789697939456012) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 7379517368183718068248) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1130488178931875862) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178773) (lf 1044949473497317408) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 8412490002516081475612) (lf 48929945329673) (lf 48929945329673)) (node (lf 1107989974220161190) (lf 900825483422728250) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214564843680) (lf 137999850078246) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3408193) (lf 15570878534) (lf 3408193) (lf 3408193))) (node (node (lf 18143888220177) (lf 8412724189696705167388) (lf 18143888220177) (lf 18143888220177)) (node (lf 13490495683) (lf 8855464081656258527296) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098538) (lf 81372987424776) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 1117018059967332363) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 819754092120686644) (lf 11208532105) (lf 11208532105)) (node (lf 129755929673868) (lf 15435907174) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056429) (lf 720658409657204758) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 8412580072309605793816) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 1116992771199549494) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348761) (lf 1130491477735243802) (lf 53332287348761) (lf 53332287348761)) (node (lf 3391773) (lf 130852890460196) (lf 3391773) (lf 3391773))) (node (node (lf 50029725442067) (lf 98966515908636) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 117654858416186) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 1130507971886301232) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 7674728344649111994430) (lf 3342663) (lf 3342663))) (node (node (lf 15100813465) (lf 136349911810076) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 119860189937736) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833839) (lf 107761266884616) (lf 61030076833839) (lf 61030076833839)) (lf 10200743947))) (node (node (node (lf 188423) (lf 8043483061248158040088) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1080962874132086836) (lf 58827831894059) (lf 58827831894059)) (node (lf 12396644407632502259728) (lf 1130507969201946632) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3219847) (lf 1044943975268007958) (lf 3219847) (lf 3219847))) (node (node (lf 99516339658901) (lf 8265105198911463276568) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 900819988146356278) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 1130494776672829472) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 1044931881982099498) (lf 3195179) (lf 3195179))) (node (node (lf 1946378253) (lf 981870486714007580) (lf 1946378253) (lf 1946378253)) (node (lf 106115691421857) (lf 126450951569466) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777095) (lf 1130512370872401982) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342681) (lf 8191291226307494019142) (lf 3342681) (lf 3342681))) (node (node (lf 15235063971) (lf 8486322023603420708908) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8412697199984778100822) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507191877809) (lf 8191246156226359771144) (lf 132507191877809) (lf 132507191877809)) (lf 1116987273641295883))) (node (node (node (lf 614411) (lf 774702705905336344) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 109963242962996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728707) (lf 16845471756) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 891797394520850458) (lf 3227913) (lf 3227913))) (node (node (lf 100615582834835) (lf 123155503644696) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241173668) (lf 8486511180285328752694) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101321431) (lf 16845668388) (lf 15101321431) (lf 15101321431)) (node (lf 3506485) (lf 127555160703024) (lf 3506485) (lf 3506485))) (node (node (lf 846764701413228692) (lf 9150449837458353291292) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 6644392003) (lf 8855401031261475225664) (lf 6644392003) (lf 6644392003)) (node (lf 15638257893) (lf 1130525565817438282) (lf 15638257893) (lf 15638257893)) (lf 3391851)) (node (node (lf 10773348923200854310916) (lf 8486367059599694495788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 110514274869385) (lf 14362165334) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056419) (lf 91268860657676) (lf 2056419) (lf 2056419)) (lf 1080963973643681803)))) (node (node (node (node (lf 1597573) (lf 1008916274136809483) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1117015860944126048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2039929) (lf 693635712381304852) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 8486322012608304431128) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 9150666023434607001652) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 1130496975025029142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 93469494558756) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421454856) (lf 94568469331996) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9076653868811560468630) (lf 1026926274868150330) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 1130500274902138922) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 15570911306) (lf 3547567) (lf 3547567))) (node (node (lf 35736342700049) (lf 9150593952646429409308) (lf 35736342700049) (lf 35736342700049)) (node (lf 1646789) (lf 12885770304) (lf 1646789) (lf 1646789)) (node (lf 1974509) (lf 8191020976244990836744) (lf 1974509) (lf 1974509)) (lf 3473785))) (node (node (node (lf 9463472261) (lf 136347495776267) (lf 9463472261) (lf 9463472261)) (node (lf 15637733513) (lf 8043600170231632674868) (lf 15637733513) (lf 15637733513)) (node (lf 6376005711) (lf 16643981418) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 96767089967126) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 9150449835259330035736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 8043645207327418089526) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 1130500273828397082) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 107763280150566) (lf 3244321) (lf 3244321))) (node (node (lf 10404368996933625331722) (lf 7896026204447548293148) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11732417495893935570990) (lf 1035947767908483130) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 195719848296484) (lf 1130525564072607792) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260747) (lf 891817185730150462) (lf 3260747) (lf 3260747))) (node (node (lf 123708011454621) (lf 7896017206044386557996) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217821735768226848774) (lf 123158724870216) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16108085478) (lf 122054918258696) (lf 16108085478) (lf 16108085478)) (lf 85765799510027))) (node (node (node (lf 40133852209157) (lf 702645111867277336) (lf 40133852209157) (lf 40133852209157)) (node (lf 11544125602) (lf 8043645206227906461748) (lf 11544125602) (lf 11544125602)) (node (lf 15101206729) (lf 1130517864806744072) (lf 15101206729) (lf 15101206729)) (node (lf 3285391) (lf 747682206444732442) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 8855401009271242670104) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 8265105215404137693238) (lf 12148170899) (lf 12148170899)) (node (lf 1126020317460381850) (lf 1130507970812559392) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391789) (lf 122057199960106) (lf 3391789) (lf 3391789))) (node (node (lf 1946329101) (lf 85769020981276) (lf 1946329101) (lf 1946329101)) (node (lf 869299194305052832) (lf 16107044922) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 127008828350631) (lf 1130525565012131902) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 1071965570348023878) (lf 3277151) (lf 3277151))) (node (node (lf 12013887651) (lf 864785690750566444) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 1008923971389489238) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107209818288) (lf 1044949471886704648) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819754091852234763))) (node (node (node (lf 9887652990688889487364) (lf 810731499703140376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 8486466143189543338036) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 1130525561656688652) (lf 14430134419) (lf 14430134419)) (node (lf 3178765) (lf 7010528447911373914144) (lf 3178765) (lf 3178765))) (node (node (lf 118209782145171) (lf 125354526933016) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 123157516910646) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332690018337) (lf 1130514568150859812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 114361960628286) (lf 3522871) (lf 3522871))) (node (node (lf 1319067) (lf 109961632350236) (lf 1319067) (lf 1319067)) (node (lf 15235326147) (lf 8486484164185122619456) (lf 15235326147) (lf 15235326147)) (node (lf 15638257865) (lf 138004280246352) (lf 15638257865) (lf 15638257865)) (lf 3285391)) (node (node (lf 15369281699) (lf 7896107278036934131756) (lf 15369281699) (lf 15369281699)) (node (lf 128107132035269) (lf 1008926170412744794) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859763) (lf 1044928581433901068) (lf 1859763) (lf 1859763)) (lf 117653516009479))))) (node (node (node (node (node (lf 155655) (lf 131948912001035) (lf 155655) (lf 155655)) (node (lf 11611185285) (lf 8412679162496524402732) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 126458467762266) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121147479) (lf 108861046964236) (lf 8121147479) (lf 8121147479))) (node (node (lf 139271) (lf 8264952076524132401176) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 9150566944242804670516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1720468) (lf 1130494775867523092) (lf 1720468) (lf 1720468)) (node (lf 3326221) (lf 122056528871456) (lf 3326221) (lf 3326221))) (node (node (lf 13745439023113) (lf 131951596797976) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 1035927976967716918) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287299617) (lf 1130500274633703462) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162431) (lf 114362363281476) (lf 3162431) (lf 3162431))) (node (node (lf 1564827) (lf 9150548916650155622428) (lf 1564827) (lf 1564827)) (node (lf 15235375299) (lf 8412724209487914467392) (lf 15235375299) (lf 15235375299)) (node (lf 15638241481) (lf 138004280361054) (lf 15638241481) (lf 15638241481)) (lf 3441009))) (node (node (node (lf 1089541) (lf 14362001419) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 1035953265735155812) (lf 13624713357) (lf 13624713357)) (node (lf 140754200477928) (lf 114359142055956) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1812111379) (lf 981868287690752024) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 963870381587251254) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 1130512368188047382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326231) (lf 1044931881579446308) (lf 3326231) (lf 3326231))) (node (node (lf 88520954912905) (lf 7896017197248293535772) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559221) (lf 963880277192015930) (lf 12953559221) (lf 12953559221)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3293509) (lf 14898937944) (lf 3293509) (lf 3293509))) (node (node (lf 10625756967207516209168) (lf 125354795368476) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1876165) (lf 8412679177889687191624) (lf 1876165) (lf 1876165)) (node (lf 1957999) (lf 87970057289736) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 6346382606463792283672) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342116) (lf 100067638165556) (lf 127555161342116) (lf 127555161342116)) (node (lf 6375989319) (lf 1130488177992351752) (lf 6375989319) (lf 6375989319)) (node (lf 17248952545) (lf 10067050518) (lf 17248952545) (lf 17248952545))) (node (node (lf 29139004497941) (lf 8412616101106624823320) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 1130514567479771162) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162407) (lf 122056931524646) (lf 3162407) (lf 3162407))) (node (node (lf 119857237680274) (lf 819740901202378780) (lf 119857237680274) (lf 119857237680274)) (node (lf 12886466742) (lf 123152416636986) (lf 12886466742) (lf 12886466742)) (node (lf 1062977070777794724) (lf 16845979722) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3260753) (lf 8191291221909447508030) (lf 3260753) (lf 3260753))) (node (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 127008023044291) (lf 1035937872572366920) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974385) (lf 7674701293364533772296) (lf 1974385) (lf 1974385)) (lf 810742494416699403))) (node (node (node (lf 10268778629) (lf 6715389545532692463640) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 105565196386356) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 104463939911706) (lf 3449251) (lf 3449251))) (node (node (lf 47830433718291) (lf 8486484142194890063896) (lf 47830433718291) (lf 47830433718291)) (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 137999447425056) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 127554758049834) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186389) (lf 7896071240443822080028) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620096835744) (lf 900825485704495168) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9076870068535266394278) (lf 1130514570432561222) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424613) (lf 127557308186704) (lf 3424613) (lf 3424613))) (node (node (lf 55528357404707) (lf 94565114003500) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933703852041) (lf 1026938369899003990) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 6125012663782550487052) (lf 811059) (lf 811059)) (lf 12080021511)))) (node (node (node (node (lf 286731) (lf 1026926274868150283) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 117659287601196) (lf 15369281669) (lf 15369281669)) (node (lf 1044949476249731208) (lf 136354072559706) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986667575) (lf 130851279847436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 98966247473176) (lf 1140957193) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 123157382692916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 8191210140623480274976) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 7084324429206577840156) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642742935) (lf 9150666024534118629430) (lf 105015642742935) (lf 105015642742935)) (node (lf 140752589668560) (lf 1130512369261789222) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309887) (lf 114362497499206) (lf 3309887) (lf 3309887))) (node (node (lf 1827007) (lf 981870487788011548) (lf 1827007) (lf 1827007)) (node (lf 1459221259681833026) (lf 123158187999296) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9150666052579048063176) (lf 7010393326728413020168) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 9150666019036560490540) (lf 127005875298467) (lf 127005875298467)) (node (lf 129756332376260) (lf 15301689444) (lf 129756332376260) (lf 129756332376260)) (node (lf 17181909224) (lf 84672461881366) (lf 17181909224) (lf 17181909224))) (node (node (lf 5570224147) (lf 10201022488) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 1035927976698921014) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 1130525562327777302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 114360215797796) (lf 3195163) (lf 3195163))) (node (node (lf 87971199107208) (lf 8486313007608072929308) (lf 87971199107208) (lf 87971199107208)) (node (lf 12685058205) (lf 981902372551442490) (lf 12685058205) (lf 12685058205)) (node (lf 1035953273856082082) (lf 138004279935018) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 130856782774366) (lf 3227975) (lf 3227975))) (node (node (lf 12953329821) (lf 1080949679992946716) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 117661166649416) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 91268592222216) (lf 62129856897103) (lf 62129856897103)) (lf 864774695634010123))) (node (node (node (lf 13221798021) (lf 7084252369413516525592) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1008905279020417076) (lf 1400875) (lf 1400875)) (node (lf 62127843434569) (lf 1130496974085505032) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162371) (lf 855766398478565398) (lf 3162371) (lf 3162371))) (node (node (lf 10268876947) (lf 9150485864056349065240) (lf 10268876947) (lf 10268876947)) (node (lf 3557187603) (lf 8265042165009354391606) (lf 3557187603) (lf 3557187603)) (node (lf 6376087579) (lf 138004279803930) (lf 6376087579) (lf 6376087579)) (node (lf 3309863) (lf 1044957170481479718) (lf 3309863) (lf 3309863))) (node (node (lf 2214830107) (lf 864776894657544220) (lf 2214830107) (lf 2214830107)) (node (lf 175926223028272) (lf 125351439925306) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 2056424) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 1071961172301512766) (lf 3178841) (lf 3178841))) (node (node (lf 11208532131) (lf 7896026213243641315372) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129735) (lf 131954818023496) (lf 126458200129735) (lf 126458200129735)) (node (lf 202317723467824) (lf 8781505937789120135176) (lf 202317723467824) (lf 202317723467824)) (lf 864785690750451723))) (node (node (node (lf 106507) (lf 8264916047727113371672) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 8486403092794760036404) (lf 26941055082509) (lf 26941055082509)) (node (lf 12470404365078690807826) (lf 1130494775330652172) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3383707) (lf 15570518042) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546404981246148614) (lf 1008889886529028120) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347742228) (lf 8855419040162426601526) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576312102422495310) (lf 1130494776941264932) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3391797) (lf 11811881008) (lf 3391797) (lf 3391797))) (node (node (lf 103914654638221) (lf 8486367050803601473564) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570601027) (lf 8412679173491640680512) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 1130534361642156102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 1071984269562069086) (lf 3408231) (lf 3408231))) (node (node (lf 55528357404677) (lf 7896071249239915102252) (lf 55528357404677) (lf 55528357404677)) (node (lf 12101460473106039078920) (lf 8855473100950141190230) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023651) (lf 90169349013516) (lf 2023651) (lf 2023651)) (lf 1008906378532012039)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998268757737483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8412724198492798189612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175256455500754599946) (lf 9150612004428334268512) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 7896026202248525037592) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8855473082258443518004) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1130491477466808342) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 127554086961184) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233353) (lf 8486276978811053899804) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161174) (lf 963875879145439290) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752589553824) (lf 1130525563401519142) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440961) (lf 130855172161606) (lf 3440961) (lf 3440961))) (node (node (lf 35736342732825) (lf 8486511165991677591580) (lf 35736342732825) (lf 35736342732825)) (node (lf 1614019) (lf 125357211287616) (lf 1614019) (lf 1614019)) (node (lf 1630363545428901930) (lf 7305577260705321746440) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 15301640199) (lf 2483200005) (lf 2483200005)) (node (lf 15637733541) (lf 7084369478396991160372) (lf 15637733541) (lf 15637733541)) (node (lf 129756332327052) (lf 131956831289446) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056381) (lf 90170020102166) (lf 2056381) (lf 2056381))) (node (node (lf 12013707411) (lf 8486367048604578218008) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 12214288438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 1130493676758532122) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440925) (lf 93469628776486) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 819740897981153308) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 14362001466) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 1130512369932877872) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457353) (lf 882809986475393086) (lf 3457353) (lf 3457353))) (node (node (lf 15101075617) (lf 6715425585324827770924) (lf 15101075617) (lf 15101075617)) (node (lf 56630687948871) (lf 8412724213885960978504) (lf 56630687948871) (lf 56630687948871)) (node (lf 13503521126143398363182) (lf 108860778528776) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 774704900767711243))) (node (node (node (lf 319495) (lf 8264843990133075312664) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 12080070708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716465226540187664) (lf 1130511267736879112) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3227907) (lf 127553415872534) (lf 3227907) (lf 3227907))) (node (node (lf 10537345173) (lf 8412679151501408124952) (lf 10537345173) (lf 10537345173)) (node (lf 3959840787) (lf 8855337975369133785142) (lf 3959840787) (lf 3959840787)) (node (lf 1126021967331868874) (lf 1130496975696117792) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244331) (lf 104465013653546) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 1008892084880883740) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 15435874362) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 1130514569895690302) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178845) (lf 1044949476047454278) (lf 3178845) (lf 3178845))) (node (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 981902373625217110) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789224625) (lf 1044943974328483848) (lf 132506789224625) (lf 132506789224625)) (lf 11543085063))) (node (node (node (lf 1155085) (lf 9150359763266782461976) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 8043744285419708792884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728659) (lf 1130507969470382092) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 8781559990880253329434) (lf 3260681) (lf 3260681))) (node (node (lf 12282175639) (lf 8486529178191163850776) (lf 12282175639) (lf 12282175639)) (node (lf 103366241173652) (lf 1008906379203444790) (lf 103366241173652) (lf 103366241173652)) (node (lf 123160269373654) (lf 1130507971080994852) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522869) (lf 107764890763326) (lf 3522869) (lf 3522869))) (node (node (lf 846764701413228684) (lf 105563585773596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13356277955) (lf 117660629778496) (lf 13356277955) (lf 13356277955)) (node (lf 16175145191) (lf 138004280197194) (lf 16175145191) (lf 16175145191)) (lf 3441003)) (node (node (lf 10773348927598900822020) (lf 864785693569187884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035271) (lf 131955757547606) (lf 128107132035271) (lf 128107132035271)) (node (lf 2056403) (lf 7453232280287582666764) (lf 2056403) (lf 2056403)) (lf 12214255627)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 123156845821996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698504387) (lf 15033253984) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161176) (lf 87970862596116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 819738702179123224) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (node (lf 103367511405016791359471638) (lf 1130500273559961622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211543) (lf 765702102512386084) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421438472) (lf 6715425576528734748700) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 34638576050203) (lf 1035933474257109050) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 16845717546) (lf 6778806339) (lf 6778806339)) (node (lf 3178821) (lf 13959364688) (lf 3178821) (lf 3178821))) (node (node (lf 53328528744465) (lf 123155772080156) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369576645) (lf 131954281152576) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 82472499068936) (lf 16175177901) (lf 16175177901)) (lf 3506553))) (node (node (node (lf 10000343173) (lf 868363) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 8264961099116549947444) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 136355548954736) (lf 7449747535) (lf 7449747535)) (node (lf 140754267504828) (lf 104463671476246) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 8265006136212335362102) (lf 16174686381) (lf 16174686381)) (node (lf 53332287234073) (lf 16845586458) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277089) (lf 108862791794726) (lf 3277089) (lf 3277089))) (node (node (lf 10404369013426366930954) (lf 8043600157037493141532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1432179870104240174) (lf 119853881704506) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 1062977070778040516) (lf 138004279984176) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342667) (lf 8191246185913173721150) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454617) (lf 8412526040109193527340) (lf 123708011454617) (lf 123708011454617)) (node (lf 98531217821735768159698950) (lf 1026930673317609544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108085478) (lf 15570370568) (lf 16108085478) (lf 16108085478)) (lf 1026906483658555403))) (node (node (node (lf 9739988966106397196292) (lf 8855139800492854706200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11544125602) (lf 8265006135112823734324) (lf 11544125602) (lf 11544125602)) (node (lf 16174948553) (lf 137997836812296) (lf 16174948553) (lf 16174948553)) (node (lf 3293443) (lf 93468823470106) (lf 3293443) (lf 3293443))) (node (node (lf 12147990677) (lf 9150548914451132366872) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 8412679167994082541622) (lf 12282388643) (lf 12282388643)) (node (lf 794715) (lf 1130511269347491872) (lf 794715) (lf 794715)) (node (lf 3440941) (lf 15570649130) (lf 3440941) (lf 3440941))) (node (node (lf 10477894764999764770828) (lf 1080949679992553500) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1153027620231151792) (lf 16643981370) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805726941351) (lf 138004280098878) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 1044957172628963398) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 963864884029112364) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 8855446079352376918102) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445818463007429755056) (lf 999873890375893000) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 864790088797028363))) (node (node (node (lf 10537246853) (lf 7084360455804573614104) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 8855401024664405458996) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1130534357749841932) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 104464342564896) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 1035911484293300248) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 1130525563267301412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 12751405118) (lf 3359035) (lf 3359035))) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 13624729795) (lf 981890278997311552) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388489) (lf 1130534362313244752) (lf 132506789388489) (lf 132506789388489)) (lf 3309935)) (node (node (lf 99517413499043) (lf 8412616112101741101100) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 9150593986731289870426) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 96766418878476) (lf 1728691) (lf 1728691)) (lf 117653516009483))))))
set_option maxRecDepth 524288 in
private def p31119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc5ce86370c6605f41b050c3830a0cd42fc85ed062e2c32860c09f011942f631890bca17f18c4014802b18ee323485ec0b502ca051a85dc2cb06461bfc3d487950c4142e665d8591198d3e9e7d38c46a16f062c18c50b58bea17b42e285c10aee15aa859c293052a3412853c0551a5e0a4c80b8d87088e110c62c90b31acd427e2238443213d321664281051931422e853908b18e142ce3188fc5210a329c01490b18216017a857c6311a4e3f1469250ada10a42ae014807aa1531e4c36550a784de09ac67850a58d7a428e3c98674a14318c42228449213f34447e28d0ea13b0154046905101e5426e3d486fea133152c6b6509786f210da84ac06f04de01f2842c6311f8a4212849c09d01323122848c2e9211f3fec3105067810e062c0c09066a11b12545eb508b84d231b27dac03f1f693ff67fe8620a11334442a58d66a10f1e9433f5017a02e0ada842cd69084a31e2841c6311972331c2a58fc51989408e2f590230ec542061c48484a0ff011c042507d80e6015c0e5906904b21b243d286d4a09f413c365507b829a023403d90798d121e8c33e5077807a0212369c6370da601b4092812302e91b4e31b86c7807a00fc0bc4665888a11246b34661811a199434946518d8e1b3c32886610ce21ccc36950758d1a0232369c6d300c541ce04683bb0d1a41c63c9872ea0df1b3c3af8732a0db015c02c8d0ea0d7070c13250698396088220dc59109a6106a833c6370c6617e42f6831906ce0d1a832c37109320efa81fc54b0775021e6a88087030218dc3198367068e0bfc187818f030e34cc0398ca1207e08f46a750359f8a35aa043c087206a098468f50638d4203aa830c44b030634b282fccc51f8a331a82ec05f000203aa15cc2b90119416e03c82b520b319fc82ac7a50dcd021e043903d1aa218dc319818f0316061c0c08367068e0bfc11a8ca120aa34ca82bd05101194156825903ea09b413404650538f261a82828c6a1209f1e4c346503f98a6015414c809919b632fc81f810b015a41363478fb101d50ae634882b90dd7198437546d3800a0eea004c2990c620ad480c86e50012015402c8651193a329c3698fc504b21644654504b80e201cc65d5049873214fa822d04519e9411e0b5900ea08b09a468f50438f461a72043c08719e941060a4814b010a01146424087810e34ca809c055005a025c0858a1180be195604690130ce1021e6a8903d1a3e071c0c081870316063c31b8635051209a45088087013a028432a8ce5084a338a508c29f00e6284437286510d1240fe6508d4d00aa112c0464a11853e0adc2e48ca11a92015432a84251a8d195614f80730c6211142c88a1104b21b5432a868b011a027465a84d319d133e667c8c4b07b233ea81ec1d704c940ee2a483bea03b4064806901ca0731e8c36350378f4a1aba81ac6370c6a0a34819c2910e7b074413246b38f461caa32cc43b00b20234344868d0ca219643a0872f08aa13a41dc465d8f4a1a2a005c13d0d5e1acc32a865d0d161cf4046800b082d40c6359877d0e7940be35c81a4a05702b402a902aa05b1944338805ea0571a24345868d0ca2195432c86b90d5e1a840d2813d09d203b2814c21f204f1a8c3be86cca04b03ac02f869d0f4619c2811c7a90f1d408633086ce8eeb1e9c3ba501f8d9e02343308690a03b060c6c4501b8396087a80cc2b5202f023480ac6e520271e8c34450118c62028415a86e50ca21a24046843908761e22649c149029605346498c7f201f0114042500d8c62111c22187899ade3f146bc46698cd21e22805c3a70a7d40262fb86fd87461212336c66d0df93f5e7eb86fe83b707640ed8600a00f15e4313500581f60c62801c389086d3f467e886fea0030b2c7ffc6231ffb0bac7fdc7970ddf1e9c377474d88e63fd2333c7990cce1c5c1a7466f8e9a19bc3ca86229ff30b6417b4ff788e6121a7fac39d09093fce05f82ea9fe302fc2434fef8c2a1aaa7f6c6411fd716243144fe98b1a18b27f3c1d500491c4e33787129fc711c47f14fe583420d427f1c0df090d3f86337871306a13f7e38986f98f521be27eec0d702e93f6e2388fd981ae121a7ebc7a90dd93f5616482ea9fa703a418446ab8c8a18aa335c66b0d553f463d487949f9f1ea43a64fcd9f96180235bc6b70de31e6c3784fcb803e0084297449d8c1e12d4074849c9f930acc0ce83529f8f190c3134fc586fe10827e1c32705e93f0605980e29f7f190c3174fbd8d8e1e8c37247078f461c1a7ddc3290c7d3ee61ed8dd69f6f0f2c30b83c89f6b049c0364fb38e623ec63be86a28ab30f2c2a9c5530ab218020eac1d303aa1802253c6170796129a7d7c6450c5d3eb6308862c8eb31e8c3ac4fab8a1611927d4c359058912b625685f1094d1426284863e9f4f316c2698c609f4b12a425386171f470fc47d0c37707953e7e1fc83ca9f3b0ffc0364f9b87f20f227ccc215040600927cbc3310c7d3e562fb8f93865618fa7c8c6210a6e3e3e3cb87658f4e1d927c6c5f71f17169431f4f898bfe17c411683189f0f17fc2f88185030e0c5a7c2c6070976188a7c1c5f11f03190c3154f7f8c12188a7bec47508ee00927bdc5ab0b5a02327bcc2af0b9d3dde168833706413dd60eb823096c73dd425984b716c53dd65b084bd16d93dce7b98acb097a2b727b9c4b3096e2b3a7b8c3b507d1) (ReplayFast.packedGroup 6 0x7c011814708420524688807521621e9433f807918de440c683834b052e4062858c68b0d76023419d81a2a14f022c84f901320d605f466a810b030e342c87d805300e60a74508509f805200ac63790bd190d404e318909e8acb159467cc44b088e403489685c48acb41ac0be818700a633e439587a30ce215940169013214e3372809c565005a33e439587a30ce240f4835817d00a6404c66b90a7812e42c2809ccf90e5e1e4c346817d00e6404a646c5911fc233b22b2ccf90e5e1e4c346903d02fa061c68f856500e6404c67b4565830e41ac81e8d1f19f21cc43be86a30e5e1e4c346872b0f4619c433e82ff0266430c0be8189030a016c3198635039e08c411982370aca351c03a85911aa217042b085c70bbe11348098cdd191a34d404b8251214d404e029829d19b6025c0464cfd86960aea2b2d06b0266430c0c4818500b618c42fa85ed0c6618d42fb8fc5084212bc2b280210b82051c2ef8cfd0292109424c8c7900de023c8554cfd8c6618d42ef90eb02fa061431b86310bea1084212842300420a3429f8147042e05ec06a8cad114a21b467dc2531a3d33e68359129202633e411b8d4e99f3014c02d863119fa3f142108cfb06d20de424c8cf90771404e8358053030e0bfc894903b207a404c68f503b8c62355c7e284211aaa008c1b48499207608c2809c07320d605f414e901319b544a681e8133218644a42c88d1ea2530bfc8358053225244ac2a490651aa244b62b08d44a25708c42e281cf1a0544a603a903d20d605f40c3912b0b8a01d481e80530a9241942b08d5519c244a4692512b9ac233b46989129853a404a891c0530c623f142108ca700460da41bc8231194a1524889c3d9077541ae0c28ca09ef732c4673c5570b89022e0be8189030e0614029808b19ce325c6518caf012e0a848878f7b2226023434687930d96406c10f906b19393dee0c2818719ce328c150817d192e025c04585f90bda086418e81332186014c31b863306c6327c1a587eb2229339e0be805b1ef6339c873c09721263362673c08b02fa06240c280530c62448c150912519ce042c6418ce9217a02d4635814700de052489386cf0ebe439a893d01b043e41ac66b512580a619e43af86cf043e004400190249ef7022c0be818900a6448c15091251ef633a408586790ebe1b3c80d821f20bb41ac696467980a619e4352905ca24b448c150808b02fa014c04b808f18d642f48818c8319ae041c052901b204e03aa7bdd1230542022c0298f7b0efa1a3c366821f044a003c2a4808d0b8a112c8064f7ba2460a840458185030e17e42f68219063a04cc861817d00a6449488d87f7224e0afc2e08b1119da16a47bd904fa09e0892893cab704c2276c1298cd6a24b022c0c281870bf217b410c831d223d448e0458185030e17e42f68219063a05f40c480530c6242fc66e8d5d012e042c02f86770efa446c578512199d6174c676511f8c622bc288ecce31f8a338288dc6bf0d46014c318810b01d603c405184e9028e05240d25119811a0d0434791178efa1c32640ccd704f2334a045c08b0266430c0be8187030a014c31b8633192e328c04b82a119020d8c886834b103644560c2817d192e061c651834b031232bc887901904ce098464e8253164932060c28189195e443c0c38ca3054205f464b809700a618c4889808d0d121e8c33e911518ce00a488b8ce7190202d40a3814900f5445e0c2911518ce00a40c48caf221e061c65182a102fa325c04b805322262842816d02d0d1144560c28189195e443c0c38ca3054205f464b809700a6444c04686890f4619c485e8c810056044402f511380e601bc64e9111a206319a887c6310886111c6548fc5194d022e0be818700a618c418190bf19ba025c085805f0ce219cc3d187a50d121a7433f8c8d01160a5414d8d351a420984881826504ce31dc00f80790292051a646c18702fa33740858097031235740298631221e323405280ed093235547e28d5700ea110c046510f830e05f466e8097031235740298631217a02d463b814700de05240468443087a111c8568d56a21b34d41818c9ea217414c358465d802e023432e8652a21333cc39e8d1ca20f441c668427983a209e2883c31f1a611c8e3c98722a20b074414647358e221cd2881c27b04c144068508d1b21ff174c2e05079a0f2023287ec68b011943ee04b817d19a943e605380a51972061464d50f79a3a0c7c69a50e3a1be0d4a63ac149029a0a0463a427984f2098a673c10721c532b66738caca19317d42f690c8a1eb014c047807900c243ce8518680a1e302b407550ef863e095a876c07304ad43ae31b86310032012c023814721d305f40bd50e78d221a14046843d0886111c8568ce28e031e9c38050e580a6025c0d180eb20a61af2871c111192d1b6636c907f8ebe1a12140c28120fd43860df8516a1bf1e6438b46618cc21d2286ec3d91985436e36c801721b31d7c32f4ce799ce325c08b8c4499cf043c0868c48995b32b4673810b18bd3f862ea85c08dff3f8437f47998f361e6286bc6910119435666081851945434e16582eaa1a3099469050cf862e432e1a490cb16b5433602b901b043e41ac65d50cb961a0cdc5ce47138e261bfa864c5c10acd430e8618b5aa18f3fec17450c3a186061c65f50c3a186350a862c2cb05d1430e65f83352186)) (q (ReplayFast.packedGroup 6 0x99413091030386099c63e821f011e00a403c907f0d9d321e18182a101ca014c02d81830d4732b487886a30efa1b348934c75999a060c65a469d860631d4045869d092a332a34ec4e701ca17b42fb869c98eb0cd4072808b09ce064488f85ed0bee2adc09b894d03622bf4274869d89522b9a2b2c631223e0cdc5a140658c622e12013c02700ca3424319856505fe0d1c31b819306ce063c08580970116014c65f8d4d015a31d467a86790ce21e8c34e80ed092a352a63ac08b197e01c4085809700a609e463a8d1f034640ac14d86bf011a1df421e8443088e1a0c8568d468cf3014c8124065804e042c04b808b00a6019433c902d190e330469a80ad21e2439434e8149029a1e8c8318c770ce20184140802d19ed321e03286790216025c15091248cf301940c980e501160644013810b012e014c65c8d0b015a43c433c90e50d4231bc0a4814b0f26321c385900f1fba341419ec29d063e0cf2032c0651a113f761338053220609fc6838cef052e00b415a805f1aa7428c3744679811632e403880270216025c029814d0346094435f831f0efa3414341826104ce00a403c4251815a01c433c813a80cb0c0c6a140278216025c072808b00a60d2401382ff068e09441818cc100e23f7483190a1213e35648558029005a00bc63b8cf71aa60a04213910d1aae0a5421c865500c942ae0458cc1015a064c07281910216025c02986310c66018433887a30d3a03b424790a78a2e13da84fd063011633040568071032603940c8810b012e014c318905700c219c43d1864f0d3a005c0768369091e108427b8d5709f2427a82bc029005e415c63b509f81163304038809700a6018433886750f461e4c32786bd002e06941b6909f1aa542860e181cb21a1418e1e990a11ab2418c6a983e51ab542861f38d5aa0c7022c66080ad00e2042c04b805320c603b434e87a30cfa427c21590ab18ed427e0a6842b18ed418e2478d5b092e41ac6aa4fdd81160bfc1a38303198202b4085809700a6052483181a50d7a1e4c33a86a11fba03b41e9848f1ab6125c1f28d551aa641ae1bb83c8a0c718dc0c9808b02ee0bfc1a38303198202b407281910216014c31884f909ee123c076869d0f4619c47ee8d5b0a0e35641f290578856354a7eec10b1a2b025c358c05300c919e631886b10d5e1e4c3d286a10d7603b40d2848f09f213da128c349004e0bfc1a3810b0326022c31b8d0b066e22bc7ee808b1972064c3198963029a066c6378b4b1a2a145c215845d1a1a0f9459640278216025c072808b00a609442b28cb900e243c434e86a30f461df4338868f0cf202340138cef204b00b402f4027812e014c02f8027005231bc14080851a0e09fc85948238052415a33cc6310bf217d42f690a12026346c68b85c5031e0c74685911f0696432c2098d071a2244047e2856a8acb042c04b808b205a159465e8679196e09e44118cba8cf3042c04b808b00a60714892867905461d7c66886cf20c5159681685650216025c02990f10d3a1e8c338902518e600a402f502d8216025c14a9124a04b014c08590f10d461df4366869d0f4619c404b9025224a017c1518003005a40b4831c2230a92171282bc14d00f140b669882791a054096085809710470a6c892425184a218dc0c9808b02ee1596029810b0aca43c434e87a30ce21a8c3be86cd0216025c029912500be0a5414d82a3000600b48848223220615242e28d308acb042c04b808b224a0a5414d8cbd220632ea128c6370326022c0bb81490216025c07280530c6232e403880ad21e21a7435186a10f461df43c986710d1e1ac409d813d04a234447e28425084e343c6898d0d07ba00bc030425180e217e42f684d31a2e063c18e8d0b21960ce4209808c811718c42fc85ed030a061c0c4817d011641ac2b28251063a43ec6858d1719aa427c8538d0504c20994133801f0046051c21081491a2201d4411834b223e341c88d91030efa31bc34180789047042c84f90fb0346439435f90f90efa321c34190bd00f231ba128d06b02fa06240c2903d225219fc67c82508cff18c42f686330bee01cc037807519ae31c469390af1f8a109424c84af0a2a34a427f882284a344a481e856520d605f40c48187030a014c1288d2119ae025c0859025011a1a3433f87930002418a812d03d19ae17b431985f7054a0a5c6988d1d0b8a17042ea85610a2a34a42578d2509fe12645f1467fa0d605f481e8cd70216025c8164251a0d605f4128810b19b5094633f856520d6061c0298251000242fc075829d20ad094633f856520d6014c3188251028e028c812467f82fa016c04b9093011e19fc66c425182fa016c12890e7030e09448958053142144ae14e82931a690946894906b0266430c0be8189030e061402985ed0c6617dc128867f205a023414e829f04aa33746b085c50b8217542b085151ab212bc6aa84ff09322cc2816c0532059323663590bd190519fe09990c302fa025c04d8ce518d610946468ce284a3052409990c300a6023c33f8251142119fe04791290aca41ac0c3805300f243d4340867f07a61e4c3d286a10d1603c4046848f09320a7414f8d551ac215841e75129831235322b2c1890aca3532875c441088a35ac6c490b18ac217122b2d06b011605f40c380530c62159487d8d0b19aa042c809909f214e3414130826504ce) (ReplayFast.packedGroup 6 0x1b543578631063e072c12b8267192604ec09f80130002134c6bc8fc5084235bc1bc907b1aca31fc1ec84250cb235fa182cab70602062c1ba808b0c62107468b8d5d199a0c14696831f099e111422484efa06a35d2267c3051a5a072c0458ccd00e2014c318808d0d161a343d287930daa1cbc12d85911aea3f142108d6b06d20de42a591131ac50c160458ccd00e2014c31882650046070c0e8842119fe35d401684450e5602342a4854b0d1235ac3d18304883b2adc180817f0316014c31b86310c66112c4118363083a31e4038808d0d1a1e4c39784cf09de33546858d111922341a277c4ef0c6618dc0c5817f06c618c40e181c5214209948848cd71a4e32461a584d3170913be225805300e20234347877d0eba1a343c986cb0c6618dc0c5817f06c61cac10f854b05fe13bc6528c9119c6134c2b244ef8a92112c6ab8d551a42134c132802307a2123c2774ca599220d2c6408564992301c42258631170a3244640c4d31a7131e631986370602062c0bf83630896022c65c8cc1196a32f465d834b04ca206c0e18c90883b18cc31b8301031605fc41183630896022c039841d1972330465a8cbd03960d2c648482388962adc04580530c62208c8618cb918f2412c65d90b9011a16447e284210d1a420c662836906f21e4c661872f222531e6045805304ca440c01181c318d201bc014808d0e561a242a4854b0f463314182c6710609208e2258ab7060205fc0298071011a1a24346868f0f461e4c3be86710e5e1b2c3ae841d099e208c66a8ce319ae320426982650cf213bc00f91270206123c17f81009047112c55b805300e2023434687930e5e1074267868f0efa1d7434487a30ce219f463c84d31a4e09848818267104631ea63ccab7060205fc27684fd1a56022c31b8631220609e40bb89930332053433c8c6c8e1718c469384d3180d133e029863108221084011836906f209946918d050e1642ba20ec44b156e014c038808d0d1a1e4c365872f0d161e9439c86af0d121e8c33e830102fe062c31885f50bda10747e284210ade0da42678379089a10946528cdf195a31e40a690ac99bf01c46868c6f005e053403d4cad80a6152c8344ca580a633546708cdf0e17152c88944cf8c620c040c5817f0896014c038808d0d161e943578739083a10841b48fc50d1a1e4c39784cf19aa339467083dd207d133e1ba830102fe18cc28a86310316112c0298071011a1a2c3d286af0e721a3c3be870d083a3f1434487a30e8219f4267831f067e2d5c5a5819b09fe42b42a58d12899f35646aa84ff07ba115220ec07108961c2c2678d5709a6164420e44cf8c620c7c2678b428e1718c43858cdc990f164459f4ab7860205fc0c58375011618c404b8099011e026c65a8cdd19d233b466c8c6b19ca440c2128cd70e17338c18f859109a62cfa180c375004e022c0298c95193632bc0388301221e1c2c64e826500462adc65982a3190e1cac04c808f2222327a643c5ed0bee15242a58ca709520f4255bc027011632541ba8caf0e16327464d8261221e0c0403880530b8a17042a4871f0e560a5415f8c9e8e57407c110470b804e0dd4657910f19360c040458c9500e2014c14d870b196617142e0854904421b3c3af8691011a1c7e04c809b193e1754655470b804e326c1ba8caf221e022c64a86310e1632a426985911815107620e8013029e04f2385c0530c623f142108ca706d20de42a58ca5005e0f641dd86a38e561e8c38f839086eb009c0c68ca08603070c0e582651939009e2fc85ed01ca34241808375066a0c7401383031f7a0a840298cad038a1c2c10f469d8c621114224911c804f009c684830106ea0c0c07285f90bda0cd418e8fbd0542014c04c869d0d46321c55b8d88990f0c0c6438fbc956f01c41508fdd1a5a0c7c55b4fdd8c620994130802304ce108480c84451ae91a8e02982a10606026434e8fbd00e2022c3518ab71fba112c88c4fdda03a441c13382608d3b17142e085490b8e1a741124fbd8542022c866870b8d961e4c3858340995b2adc18f91091a3e09e467a437586ea350a648c2a300a6026404686890d1a1e8c3c986e50d960aec11085a917391cce14a85c50b8215242e382210d3b3ef415d4375804e060466d437384ca335a180c02701161a741a683011982060465a434d8306063c66e430181ca009c34e8c91069234247ee902506020a5414d82a3195a4432180d0a100e2014c31883011ab2026c21e808d0d121a2c34687a30f4a1e4c33887390d9608842a485c51ac2152c6aa8fc51aae134c20b8369000a0c161e583d300c50c0681283050602428405680e500a60dcc11086cf0ebe1ccc1ba8d5708860d321bac6311f8a10846aa83690932111c1df43738bda17dc2a485c51ac2152c6af8d5507ee12a41e7434d80e2014c348865f011a026482b834d002e1c541b983750f231e9c3c885eaa04b42840299025043e1b3c3af86a521e2043c6ad5025852a0a6c1518d35195b34846568d609fbb34240138181068e0bfc351829505360a8c66c8cd719da32b613082bf0b811a8e02980e500b61a8a648cd5d030233a234ecd09004e039404586370bf217b431a833505420c0c18e911f0d3a31d46438191195a34f404c9125020e324455b831f026e34b44a6826504c205ac0e88290995b0c0c55b80710542014c18f81371a5a))) (q (q (ReplayFast.packedGroup 6 0x42bc2698d2c8d3b16446ab46798c6218d4042801d009219d6210842e8ccb023434487a30ce2018a277c053021603b2004c0270012112e11d8d4e877f17dc27385ed075e12bc3188b43166e134c24c8ca886d3009c81e808b067f430c85c8cd084a31e8c3a08456827f428c3a24009801234ca079c499166d00260458027207a412c02986310c6618d400485c50b82339c2a485610b8e177c22680f3052e04fc0bf818304a2023434687930e5e0cfc6c38cb120ca12646bb83bf06d2108219fc08b004e40f4825829700a6023434587a50d5e33146b58d25194e0c7c0568141202e134c13590851acd09466b684471b0d04fe004802719ce04fc67540f38012009c673813f19d600240138ce70302357a004c13f0116009c81e904b00a6021c1ba825101e6009c81e8087027e022c31b86331aa20cfc0048cb519ae0d8c1a6c31f16490cfe222844a8013022c013903d2096021c1ba8053011a1a3c3be870d01e60cfc0bf8d511a3e022c013903d20960c7c8618253001103ce013903d010e0dd409f808b2096014c318834d01e63344676910702fe060c6598d89015a4034046868b0d1a1e943c986af0e5e05042698d791f8a10846b7836906f212641dc83d91ac903ce029808b004e04fc043903d06ea0d3482586310cca03cc2c8844b011a1a343c9872f0cea32d463a8cc702fe3f142108c95198a0da41bc849921ba0ee2225c6310d3a112c2774675863e18c45a1813f0116009c81e904b00a60234345868d0d1e1e943c9877d0d5e1cbc386834305fe336c0bf8675015a138409d4675804e448c65440f3a09618c42f685f719ae32ec830817f0306023464e8d2d0d161a3434780ad0f4a1e4c3be86af0d421d7433a8d27215e3f1424c84af01e60cdc59b4675815a134c09e84e309d9199682586312186432c17f866519ae41840bf8183193a34b4056909d0932302c26990ae8ccb0c7c5ad44ef8892060c277441b89a22cfa1a6d03d209609461a68cdd198235846908d5d02fe19e4651808d015a1a2c3d28739083619e4046868d0f261cbc3188d5720763f1417f8d550932427209fc027027e17040438251027e009c2e080870c6618dc0c983630cca19d481e83750116412c02986310c6a2adc4118cd11a62441c1808b1916420a3480c9011082635fc2128d789047022c013903d2096014c4114ab78116009c81e904b00a63584411d0190b562e7233ac2af173a0abc5928027207a33ea332c6330c6e064c013813f0b82021c1b18b9f04a30d2c6a1413f8326009c81e86370c6618d409f8823010e176c1b1837504a208dc14446598cca35bc2208d7884a319642e3808b004e40f48258675156e09440c6802918da09ac6488cc11946418c0a690f499230d2c4fd4c6d8c6e064c045807702ee009c81e8cbb1a4205341a589768ceb014c016805f0cea1e4c37482b719fa09a46904251804e40f40458053156e06346488c9919ee32dc636904119e20c7c1284c91846e009a55bc23719fd2776344808c8cb319640c68d4c9047009c6738d4e8e6710946ab465982163282180c34b063e277209fc02719f2171c0458027207a412c02986330c6a04fc04385db06ea40f411b8300827f022c013903d2096014c09f8375011a1a243d186e519fa350a1bad12b052e3482180c08d202e1a243d186e519fa34841348cf6827f009c0c58193207a18dc3198367068e0bfc09f82931a3d04fe0458027207a412c029808d0d1a1e4c3508f7b021643c465f40278116014c1ba8301031605fc09f85c10b8e19640138cb919aa342c68b901300e2025c04686890f461b943998cfd1a0d1cce013813f21fe3462013c659027e17142a4830102fe0dd40458053004e208c6668ce900e2025c6488c931a7a0d2c39981c303962ada649c5c10b8a18c42fa85ed21fe17542b58d7b1f8a10e46ba4c91811a1a343c986cb0e5641a482e4ab784ca34b2411c659027e17142a4830102fe022c0298631104632d404b8ab718f2099401181c308421cac03a8cc698f3412c65d81cb0e552ade3188443088e417a411c659027e17142a485c1060205fc029863100e2208c1b98ab70e56110c223911c956f026404d8cd90baa33921b9c1c303960dca411c09700e2009c32c813f0b8a15242e0805310460714395843d18f243fc2ea8d7c9047025c03880270cb204fc2e085c7060205fc1ba8053104631e455b8c7f811a0d2c80a82ba98f31714221844718f20d2c39981c3039609948574c799a7e155469b4ab7811604fc63f8071060205fc2d385c118f219640298661156d31fe65e90ff199d31e68908cd8956f04fc2e085c70b8a0c040bf8375104634fc2aa85d11a6e34ec27f83dd08b5208e2e085c50c6217d42f6863321fe17542b58d010a2a35f47e2827909fe35dc69784d3063e2ce2013c659027e17142a4830102fe062c1ba802700a6435466e90a11aba01c404b872b0cf318c422184471aae3f146aa4659827e1704180818b0cb20a8414a829b1a42133c69a4659827e1704180818b1a160a7414b8d051a0e133e15f8260827f0c040c5813f060b0c1415182a51a150c1668d82a11ac104fe55b830102fe062c1ba808b00a60c1468d8cd119da35846c4900d00e2023434487a30ce204fc698826503a2340c33c81171b0910761618362827f022c668807100a64034046868b0f4a) (ReplayFast.packedGroup 6 0x159c7cf44af801218c46268c451f4e32ba12bc4af063e32cc12b44af9a0a32741818d0a84af18c45588aa90b221d0209dd0ff1aee170426785f90bda12bc18e85c50a9217047f0836900e2337c2b281831a3615bc18f82571936344c66a8055015a10e404f808d0d161e94357813b0292196615f867884af060c12b83031941095e0e580570b8a15247f086310c6a2ac45548227085e104c36786cb06ee01243af87930d221b5c046825719fe099c1fa867900da3f6c1e4456f830601c46948cd71a0a327421c809f00ae0c0c65845658bf217b4257831d1fc20da400486350bee064468d856500ca3e9c21783f506ee12a41e445658b823f840d782c10cf112be2e084cf031a3f840bf8369075e01c466f8565095e196468b81cb0add19660bf86370c66134c1b080648adf015c0c6817f0b8a15247f08c9319d234046bd44af8c6614543188d2919ae1c3465e8d2c86d30da41dfc00919f50da62f68ab70bea15bc2fc83bf1a2235e48448c87156e35e484485ed0bea15bc31b863102fe0da4603831f026e349c4d6910302ed0efe55b83050bda17d42b7865920da01c431b85f919220c741df81831aa212bc127827922060984132817704ce070c39787891a1e326c66a8c6f19de0dc4056814d0066024400b875d00f11e261818ca7192e319c2a580910e551cbe004872f189a090c68c472f8f121cbc12190988f1318c45578aed026e2512397c00918b23104624854b029a2512257c5ed0bea15bc385878904861cbc68c43bf8bf217b4648831d156e340c65684af04860efc1304c918bda18dc2fc863302fe063418a836119f20192643c31d19511cbe181872f063e32723c4cce7063e321a385c009189e0c7c64844af8e1634b21dfc3bf0f1234821dfc5ed0bea15bc68c85f70bda12bc31884d115da2b6c84c83bf1add32b62f685f50ade00243188c4d18ca31647d38cac9a430af4032475d8eba1a0268dc6350865343683c807c99671a743c4c4d30f120c0c68b472f8606329c6598ce10e5d32460048c4d188a32446324d0b8c621c345784ce78c6217d42f68d250ade339c2688aec9a070c7c6518cc31b11340604f872a99870c7c2698cc299ff0024624809f18b91c2e2fa85ed1a4a15bc673870a99bf337c14e829b1a15337e66f8d2099f731541218d5e99f3134c6a64cf7a19216f234dc77d0d3533c62c88d5099d70d2c0d14ce199c232ca1bad12b06ea3472672c5ed0bea0ebc2b78ce719c933862c88c9c995333846544ce79a62152c6824ce59a0a3274670c3031615337e1508d0484a30234128868899bb1acc3384ccf8f1a1c7438d83528e5b40dc3964ccd8c6e18cc2b2835f00c915962fc85ed062901962b28064998b0d2c03245578c6618d42ab4cab811a32ac3454cc38c622d0a34ec6310d3932f627f8c009963413c0464caf86062bc239cc7a50e7131be682910318dd32b62a58c0699571e9439c8416994b023482880ec994716445ad4c918606321e2c88ab0956f17d42f68ab68aaf155c2e04c7787c61152636c3350c6e18cc69b818319c20d8c5ebc34b1641115e2e484568aaf17142ab85de956f17042e285d30ad5009e55b8d671a4a10e40138d68956f0ebc220843b1a4e009c6b84733852e0a84683472f8a962d5238fc02900f90da66bc85f50bda15bc8448b5684b7014c1ee83ba81e709ac180408b84ca008c044c6310841009e2fa85ed207a17042e285d10ad5002604580090132023c04d8027197a31a466484251fc20da2013c0090136023c04c80270c622adc0c0818301124214079825b0e3e1cbc6ae8d751b120c7c643472f81e618c45a1871f004e002404c809b0112096c079808f210a2adc0c1818102fe18c42f685f7063e328c6b08d570b2212a48468d5a8e3f009c0798ab7030605fc81e8631193a34b438f8bd9092a34aa38fcab7030605fc2f685f70951096e2e090b11a6e17546b440f38012023c04d8089210a2adc0c1818102fe009c81e85ed0bee1cbc3868c91063e03cc6ba84a91ae6125459b40f381122adc0c1802700120264047809b01e61d0481e870d03021cbc18f817f192217e42f684d30b22360408788ad0366433c59040f38b8242c46408d6881132adc0c1818102fe002404d808f004e40f4318871f011203cc12d869d863e2d0a1dfcd89093232ca12dc5f70bda0ebc25786311aba328c6b08d5918ee1264212869d17ad03ce2fb85ed075e12bc3188c9d1a5a12645ec40898bee2adc0c185ed02fe0ebc25781810012026c0478099004e40f46368c910e660c7c079825b09a6022469e40f381e631f42128d7a84b70efc6ba4089804e40f4004808f01362adc0c18c6d03021ccc18f817f192202b438f80890116412c1b884d31b12164412d823319fd1cce6ae8d5918ee134c3994c918f12319c2128caa98db34b46388d2909a61094693471f8bee2adc0c185ed02fe0ebc25781810012026c04c8027207a18c42e0871f18da324465685d521ee329469e4cad8c6235646bd831f194b12645974c91801202642e08ab70306023c6488c818baa31cc69e842519013246004802719ce026c6be4c6d9a3a17546944ab78012025c66d425b80a600b40e390db04b5208e81e8d1e8d271a4c0464789995e134c65447419b12134c3a0475d8f26195a3a0c6310f111cbe3188d551aba3f142698d568e1b)) (q (ReplayFast.packedGroup 6 0x1ab2013cd4700ca05f401340659a86009c07981cb00ea04cc2fc85ed030a0c5c86186330c6e0d7c0328413011a40f411a837502760dd46998cdb00aa02741a59045203104ee03a8185192e327c1d7834b0699023601381330bf217b40c28317218618cc079863706be019420981cb00ea06441138733027609040c482571a6609e466d873d013a0d2c80c808d15461a34129879319121a8418042798bf217b40138185062e03cc31a85f7217a0da4219843504f212a485a83771f35095e0c28c97193e027488a413b8c6618dc1b18185032217e42f6831d067e01d409990c30e6601942098415075e04ec66c8cd519a60c0c1b991270d9e1d7c348865f011a024c64680a504ad04ee3998185032204ec85e83bf013a0d2c04690190d12099c3d1826120ee1ae40a4841a827719e41b4813b0696422c80c413b98e633cc68e826d0275133e10f84cd802e4364367441b83460414642826919110efe0c88d07191633cc88681c520520c021d7c185192e327c64c809d06964064133826904c2327219fc0750266430c0c280090c6e18cc62a8c51188a05f414b805506c6424c624833f069609841339019082633121a6d03d00b2204465390b119c10cfe03a8185001231448498c45189201541a5833f18860294082818918c2110c04686890d1a1e8c3c986b90d4206a407580ed05fe13a4032433f8012313c62886370c6218d485e8c41051a09ac4f88189099a3182180c0a5020a03aa079c00901e608e46294257806e005a079c02702fa03ca113c2271941072e0048c5281e7002467d80270c6603cc0e5826122060afc0c48d1b060201ac28984648397009c0c285f90bda0c74079824304ae08fc0e582798bda17d42b38133218606142fb8189060201ac25483cf04f10c062fb84af090909e66a38cf119ca349212bc02701e63f8411f824319ee0afc13081cb8c6e18cc1b08027030a17e42f6831d19be351c2fa85f903c201940c281910266430c31a80750826105468f8ca1044e10cc21790bd007a34240e5901b0d9e1d7c348865f04ae040c0368393004a028c00b8279190600dc6694279a182352212bc6910d4a023407580a51906027c6474227860634220c8c05500ae326a079c133218606140048c4d18b631246228057054201d418180f318ca11142c88c4f04c209e4881826718963104048813b80663432079c07500ae00247f08c5d19fe10e4046868d0f261b2c07982270386072c1328c4e81e700242a485bd0ba6318a013ccbf1a86009c09d903d0c6e18d4079819104ae08d41448d4703060c7c3188d331a9a134c4f0826919e9095e013813b207a060c1df4191904604ea079c44b0275009e6a186330c6e106c1b1813b207a009c69c8ce31a4e0d2c1a640278276106c319863706c60cfc01380f3032217dc12b842b0909095e18f903d046a328c31b8635051a3504676908b0601064681e823d1a5d03ce013813b083618cc31b8363067e40f431a80f3032208d414482571a3618dc31a9077085e05d415cc3f501ae01b212bc6370c6a0a2468d863520ee10bc1ce86310bda18cc2fb86d30956429a079c25719860c7c69e8ce906960eba013c13b083618cc31b8363067e40f41ba904b0c6a42c426785c10b8a171c0798027063e08b411a80650512159432c8557057219e466c809318d519e604e809118e5155e22f85568cb311042098c6c8acb01646a245578c6217b42fb90770da6118433c42b9811a1a243d1867d057233646798c73029a00cc13680788573422c80b41918c6a00f40218434804f347466b80271a4a027402c8c7e81e717042e385c5216218cc31b8363207a0dd482580f300ee0644116806509a632046748d6b21d60d2c04e80590572099c83b845f0da5133e09d841b0aad0cfe81e800918a20cfc2ab85c10ba2318a20dc13b0012159409d8009099e196409d8239083519e625584f6883740f4004863118ca313c2c8831f0835196609d85c10ba608e42b7c00918c5159611c8c54899f08e462d413b827632fa257c0431f3904ee6a1813b1a8d0efe0048c4f1f4e1a721d7c63116322c8426985911b1104ee09d84d11999088602b822086d318dc31a903304c10cfe0048c65189e31242c8831f17ad0c16347808c81e718dc31a828d02ee0c1418f833f06d2134c67480f318f90da63188b1913c20d2c1358c6a867f18c466c8c731a7a05342698954860b18c468e8c7119ae34b40a6834b09a625a212bc6330a2a18c468e8cd71a5a34a41a584d309fe2de209dc5f90bda17dc09d8cc1198e32e403a80570542095c19f8cd104f2440c1308445196e31a413380331a1a024463a8cb509ce05fc18e8c95199612a4181849515cd095e65c82a100ae331c03a8fe10b8a33242a48439060a440c1328c690386095a182ccc71fc2332421c85c50a922adc65c8009188e17e42fa85f7075e025404f8c69196a00f4182817f06d10ebe150805718f104ee09d83be86d306b40b5806d047e02f41e181e100490c162e08fe10cb1095e04a872a8277351c09d830506d217d42f6825703060ebc13c910304ca008c25784cf00e200246268c651892312c6208057088a00cc048907a895f0ebc8818d1a875f17e42f68c91063a04ec38582431a5e0c7c6518d8a84af17e42f68c91063a04ec1b483af0bea095c88182650046346c25784cf8486) (ReplayFast.packedGroup 6 0x35ae4c084b3132935a60e28d67854608826b2c4550ea61d1201ec03d00d9358e00e80231ac33df42444d5d882e0e44391873a9ab7134c0a04d59854a0d0a6abc05521ad35561c386008ebf02b40a581050ebd35461d6804b0a89353e62e8624988b31142194d498822164a6a3c6471a8b118428b4d438f2e1d9429a4d4188e2186c300440b87a2102a69fc51d0a6934f630d84a89a7734ec36285370bc2179c3108ffb05d934ee379879d05da178c3104d3988e6142c0be84d8992b32541754d3785ba034c17d4d3586621694041828c8f0f1c343c34d338c2219143144d318a3a14dc64ccc990ed534be10282fc9a5709bc6fc4d2986e21972692c1bf0255348e0df83669a43166c31f4d1f8586177a68ec20d0a81346e3cb86ef21a5346629b8d178d8a1bca689c7970c41344616480c705d516de22285b70d22435a687c6f1218934366f18de7060637aa685c51d0a6d341e3078fd29a0b1b4c3824cfd99fa399a336c6090612188c33687a09a0711e426e4d0188ba145a65fc329197d33fe1d189dc99fb38140a68e7e99f703ec23884850f4a12aa0efc1dd03be18023d2c3770f4932960568ca499f338340188e2a99ef01040364cf58a7a33ce7c78620989f313c2ca4cf18cd21e72677cc5d1efd33b628d8521160133a623884aa988331041dc40f381e6005a673c37709093396341807a99a300cc6684ce386fa1a02670c02900f5337e2d0853e99b700e406543bf87ca0efc0304cd98bfe121a66bc6530ce5335638a8350994b01546524cd38a561864300430185260ad418090ec99a309bc03e9059056d333616c832f05ed332e30a862a99931bc438b4cc5810605ea661c51b0a6d33063578762997f0af41b34cbd840a0bd265cc0db05ed32de322863e996b11e426c4cb38bf614fa658c473090932be320878e995b14642cc4ca986fe0f2a653c485194717c43154ca18be2121264fc0830521326e320863e99331b841744c97873a123264ac5e70a69324e239848a992301bc0398c5a8aff15fc29f4c8f88e60e9c2454c8d8c360c5a645c6490586176a644c3a308e21222643c6470c7d321632384630a2d320e238848699030e9c2464c7f873e123263ec3270c7d31e60dd851098ef0e9c2a24c758e061bc48694c73837a0d82637c529004931b631e863b0bb131ae035840e98d3192416183668e871a2c3a14c678c9218fa632c3890a69318e06e848a98c314a4293802498bf11cc26b459780ea01cc2cb4c5da1be0d4262dc2af04e5316636a827498af0e9c2424c5585960c92629c1d104bd314603a80731895313e3cc8776989b0af41af4c4b8a3a1662624c075088a1bda623c63d085d311684b842087770eec66e80629887055c03c4c4199ba01825ebc5a508691dfe03c877f03492bb623c84f109ad2ade1bb84a3079127c6041817693c314bc3004283a08e0a0c1ac438387060e04300435b865e0bd209dc13b1df50d661ad83590c7d27762388484867b445c19e4823873a01b23d4c5ef0c511e9e16c82f48f4b0fcc1e547a3863601823cdc2bd20ed1e4e047802900bd1e3e2ce863e8f1711c47fa478986d60ee23c0c07b0eff421c35d477d827e11523bcd0a503491dce032813c8ee30c6c02f476d85960c823b4c2e90dde1c541a747678a0e06923b0c6f7205d1d7e076910b02791d7634d865a8eaf0ddc1e8475583aa085a3a9d0a300c51d462f586ec85170dac1dd4287851618f4143474b81723fd2142c047050a05be0b7808486fb1a64065437b86fa0dec3004749860e1be437647418c8218ba18dc673210e01ea189c3130be60c6a39fd06f0775002e03a800a8e7b01bc82d473780de3432395c0570e551cce30490ba8ca3016432844a7894e12a2397c37f0ab11ca603990ee8e43026c63b467f89ce19fa38fc29719f91c76221906484b710ec12d471b80de1c7a388c29b20f91c3e1f38fb880c7014c031405f80a6017a030c05300c1087e02b821e80fb01bc03e425980e6096209ec071027905060388140877701641dd407980de01e220cc07508310ee602c83b8877b01641de422380ae088a112c057044903b602a80ec81df015407740f180aa03c220bc075082d01ee037807a8e1b1e6c3b346dd8f4e1b7235ac7a70d69195e3c986568e171e4c3a846998f261a6237bc7a313b9193e3d1864e8dc71c7438d46e18e3a1bda36ac71d0dc51b4e3c587788d9f1e2c3b846cb8f161cda362c78b0ed117ae3d485ea8d7f1ea43b946af8f521db2356c7110f011a9638887608d431c443aa469d8e221d2234bc7110e511a463af877e88df1df4237468f8efa1d4a346c77d0d7d194e3d286528d171e9439046638f4a1b122f5c78f0bd513963ab84e488df1d2c23740178cc6005a32fc65f002d196e32d80168caf195c00b46538ca6005a327c64f002d1a2605680eb80aa03aa33cc6130c55136631884d889b718c426d44dd8c62137226bc63109ad19661bf83c88013002462f45bd801231722b2c00918b1155e0048c5688370024625441580123112209c11703490efe33987a50d2e032a1d7c2750de60dd63c586e086e7192c7dd4369865a0d962d2828886bb190c1a6c6130c4d0cfe194835e8603415436a42798c960ca47c542578b4a10ba113c75f0e1d06461b2863b06b904ee76083031c8503ce388873e811b117c21740658f46)))) (q (q (q (ReplayFast.packedGroup 6 0x6040ba4a0d90ee12d450648c1898212cc25e88c0974b3d1c25d84c317493d1e46284b711a93a2e7458f470a0e3a3a745c4fd09f63a2a746ce8d1e8a13fc7a551558c12181c55d5153884210d28a8c2af069d453e303860915b9444606b91109fe7186411685250aea159a2f4c4670bd23fca64dc59b1935439e30c90e6a29b119c242514b879215aa7f9cff3091545262388c569a6715ec69951478af63eb2204d077081145166a18a289ff718245864769855e07b43b44deb9ff60bba69dcf910f2e179c6f54c9983da34ec05f8c9922870e242464c9983da33d46718bfd8bc632624c7cbfd09c6263a5fecbfd09c226628a0c0d7091944fe4eb8d1110e944f65808d1111f12eae25984bd175544ee2718c1ea273138c49a4c17884e1232601c6190a5a18025ffcc0309be305a4c8c99117fe13844ce499189be138c4c8513780fe0ea421b4a83950a137c5454929925224ac2708a829253137c2718928a26b2bcc26f8aeaa2672dec26f8b86a26325a426f896aa25f3df4242511d896e2f6a378c6f10e1a0bb488e853aa25b0e24245512b871233ca894cf8f0c3d449e05f8fd4a24b11cc62b51238a5207f42a051218b3614942b8853ea23f185c300511d871202fc2454d199a320bba88dc92309c6297a6b9c09d1ae5446605f8ff6a22b013c889c04b0915347e3248d1e8ccf199c3104cf399e634fa878c2a721e144460dc817a931f137c4c74f9d85923e72887c24f189544361da84b70c461e74367854ca21718343a851098a3618147c85107859218342f550ab88c242aa637c5470a820eac63751038b4e42bc2ee510185860d7a87fcd1705dd43ee2c085dea1f3186418c50f783da431e8638f7e9fd719047f5504f8586413a87ac4610a2943c60c98352a1df11842ec50eb8336065c4434feb8c2a3faa873c22d062943963028620a1c7169c2ee50df837e144a86ec1ed21b70b241744d55870a355286ccd1705d943561538288870f0e1c29750d18a4a15c42a050cf84120a22863c2c9218d4336211848508ea11cc21050cb896e231a864d0d305d60b2455650c18336065c47550938652424a85fc6250f2e1bbc86982eb05922ac284fd09f0c453fee7fd8624a0ff41fc4b64bb7a17a2edc26188eaa17b12f426088c6a177066c42e4c638752318a65bc329196d42e60be8512a16b12f425b8bdca1670cdc6774c5582663152858c6430c7d11ee23d8024a15f0a9c1a950ada1c6188a855c6470a1d4286230864721413dee29086051ef51d4616487511fa9429e8638624a1430afc2ee4ee59dca0d4a84fc56d0f2d4266664835284a302841284fd798aa3f5c8625097876a153284ac6071501424e15e8290a11b15d42a0508b874210da844c6e105d53e7e7cf8f7ea10b16042a050838412151a83fc19911691ade35b82eea0fb16042a3507b83422122094c06b025141e63048a469acb026c6b2477f81221dfa39ec0930e79001604d80048827025c209506f8066425280fc09500f5310e0188c428e530a74394467f81ca19fa38fc09d0e3d1c7602c871c9bc700c480f4cc78c92378a65cc32719711c6e047871a997701c403a8cc700e6022c65d506d8c62051c0108421030e009a3dbc6430cf1035606a8ccc8ef701bc03987c30f6e1dec3df50698aee162c1e55065a0c6200a001c54b0005418e038807318a941860f6827498b31e64310477b98a207b462c877aa0bf16347d7505d8be2189a82dc0b3190541662e78cf10c4919462ff83188007000c3284fdf9e3a3cc42c88ede9eaf186c30c83cc9bbb2f242d48bcc8e1f3d5c6ee870f1bc13d5e7ef8f56a04f409c0785057838a0a8410f505588e61362828c52d0049413e32485dca09715541e5504583ae097a7d3c6471f4d41060e78230a07f198c364503b80920212351c3e1006a10ec1b5903b0d4635b281dc3e1006a025425a874387221d0c22a4401808610040364d438c0a146c6a18620a06b146c7bdcf7b0c41359e2a58d66a06702fc641502f89b21082816c159034940ae81082209bef01bc03a8df6a05312640764ee5a1be1892337c2af06a5126e303866f0935017e04b805e85370a8c14d8ee4a04b02fc246501f82ae024403d501d8712324a80dc5f1090d3dbe01880911edd40562fd848a8ef318e421b405f82161de402f50138f3a189222cc66108b140460e2821ea01b094c7bb4fe1a1e601f27efc3df07ba3d9a7eec1ed05de3f4e68b853c9f7b0f7478f4fbb87ce3c3a67dc61b19f51b9e33186e69f7309bc80b4fa78b3e18fa6d8c6091b5b423c7ea4dab84d609bc6d54d8d9b1a36b41368db09f3f1e5c3778fd49eaf3d5c1f38f5a9f3b187c7bdc5eb0f2915b637782ee8ad315b42f785689edf055c1dd4e19821638627afcd430c493b3e2d28083086d35ce0e28d729c870dc420b4e1f86720c826f5c6ef05d1379e28d85349a37346c3124ce383da14f21ddcce300f500566c58db68007005400183ba9bc70ca416083669b170f741f18f048ed30b243b44d878ea20ba26c2cd170a69360664c8cc29aa7354c15b4d7f9b7604346cf4d7d820a367a6bdcd7b0216044470b4d7b9c3e041c7194d799d9e3d7c2a58f6e998b0cc46624d778dde0baa6bac5250ad5001633b873107ba0ee400280609ae70a5439546518ca208826b8cfdf06a135be2fd85ff03c135b61b583d70771) (ReplayFast.packedGroup 6 0xa067458e8c84f70a0413d81e0a49705fc0ba4fc1807e3f02924c37f07a1491e9238b8f117e06644bb5247a48e267c0cb88f4a48f06840cd8862a11b1494846524580aa015c1855243850e490601e8244a47f414c32b846b1b5134ee059810097fb34ec2f08bfc9a7734ec3104d538132354c03147a983720cac63446298c2618b22f9c20d0be60bd431e863b0f5215022f9c5f30bfa18a431c8540a47b14ac1e3856a999b037c666475b8bfe17cc25444eb89d604f481b875a8f0f172c3c385349f5f16147d7523b868a064291cc3270f4d0cfe1618649067d48de2c48fae83d707ac8625019814210f480c52158a3a1b1436992150a6d48d63188c7c835b18ec06b8fdb035948ce2698e58a463152c78a44578142115a332c0530cc948be7df862f0c8211926b6c4471ad948b62208371077148ae1f88ab6882713f420943bf80560efa1abc35706aa18fa914c39d0bd1489e3039000a44b02fc649433986720d3a911c4732439488619b921e843b08742a7473f8892071439f521f85960c8a90ec39d0915429604b81a3214a0182678c5cd19e2188290dc2cb0bd5486637782cb0bd217aa90bc0bf1ff9335e66b8062860f0b4419b8306a42b460c0f1824f0511484e2d190150a8948460ef8264899b07142669056800b10ec002520f820a36a25ebc08317ad48361938c68878715f41e14d1f8b16347a63bc5a118ed41be049906e988702446214ed18b463b421bec10906f916de03a85b6a09b0154826473f8a961cfc6b34c4187c600bc03044ef821600141ee8fb109de004c0008c40994b01c46525099a132434a905c0c721a5482601f806c997b0cb465e5207876a3c42902c32d1f15480e196863ea4030cc47c550858b36421262ecc5d0c4147fe16591fd818e3ffa2ecc5c50bb134762928d1ca3f738a46dd81071c8d45a61d3859b0c8e11842ec91210b8914fe8b4859b0b02448c1d390490a7e17ec24580d1004947e607e91f7879612aa8fac63b0bbd47ce22191f189a6390a07ac0f50631452e30c822d229541262939048a3df094c3b651698b360eb48b451e58abe18028b0c32b037a05ea769c181030e05da768c52904021502752d1e5174105ce06b81bb0a2606240b94d7d85b2334a138c25304e132d62788cb4941b283450e4d7b9af6369c6be8d949d3f035c7fb4e9d876a2fe2700c269069d37ee1cd8d629a573b446958e9c8bb718ec2ed4df19be23b4c700826d1d4937c66f8826904de37ea6f8cdf104d63a7a240c337148d05160a284808acf159c8b051ed9d62382c1378eeea03f00d480f4e2182ee05ec8f680b5030e01340138e1986f200926d1cda31c4238646cd4da9814a03b26d1cda91b46044471a4da9820a041c6d451ed8046061c8f5c089004d47a618c91e783160c528ecd1d9146547965af83371625478e20f842ea3c3050c26c51df8c32475430051dd866e2d6a5d2c37705b923064608ba4a3b73bbc75882691db5476661e825316bd0b7616d82dd0049475616f91d4a3af063409751d585c20092773cee71e9a0c7c73c41ad835a13da8e9cd3705f60b6c01241ad828606b40ba51d19efa00940688486a39f020c21951cd8bfe0c528e5ceff1dde0d2c74251c9866e22ba8e3c8e909d223828e2c0b7017218028e1c2cb05922aaa240c48109b134660f68d188a77182429d51c188ce3fc233ac74d0ce9159e30b8566a37f3f4c17444a58956063425251bd958a22e40748b72a37718245884675873a11747fa848d08ea46ec31c8674a377145c0b5842108613ad61278eb4a373190c66551b78852145a75ac4110b313ab611483188b233a7475a85911d5946d61bb83cca36714742c951b1849633dc12351af81d2391a8d6d19b05e946ae1c48d42a30310b428a50978b52425a54eca2f03da2a7213bd18104ed401e3088643200d23ae47584bb17b546a625984c111ad2ff65fe8536a34f185c30090518a564142046c59d073a02328b7c52d22dd46961c4914ca20312ec47a5013a02614da68fc59d08be347a6c3c649220114ee0f68d8708ce07b416482e90de61b14840853aa3470abc7bc850506a546268c4848a875f0b241d751a188ea121a8cfcf7d233b0e5c245519b83f6082c01243c38c3208b429583c30ad5401630d9004a333117c8cbc59d086d404e36290129f1f3e3c31250178142172414c90169f3b18247ce51958c3e3e3e7c78d0aa32710446254d878592361a8c8c07f02f545c68b88c22a31f04cc0ba46ab8d5617c47ec518d882210c28c5c38913b946261c4853a875f07b41d75187871245028c2c3970909460e28e8594a3031b543b5517f859245f60f68d30999f333c2e74fe589be2972664cfe519920baa8bdc6ef0d5145e606f8c96a2ef0e748a04d559aaa1082352c6a5002d02ee05d8100a2eb10441c4842e809301240bc449d88d213a424e5173855e17323c1c6af0f0545c62d48c1a8aff166c2bf516f845615aa876c1c70cae1b5c87650d18b3643428b6c59b0a8d45ae0d08352a2d316041078546989f313c31043af875e0ba21d5c5a1003a01fc1d59152a2cf08641648609060d45960bf8fa4a2c73d9c74b84ff1ed545861e48568a2bf18243028b0aa2bb14a40fe8544a2b7034424551598a4216a42ca51578c12181c51d4cb3890a18e46594a79a2ae221c25d8a78a2af130425988829e8f)) (q (ReplayFast.packedGroup 6 0x178c8be8a15057e167c2efc4610bbd4a2e3028c070c122bc4116860717b2180c2618bb5078a15f42388d9319d203f41fe4d75878a35d2944c605180e18245788603250f0b6411691e89d430de42104e038c7a31126fec021003a038a6f9cea11c0637cc1348dfca50b18e431e835ea507117421b528198e648728fdce451c4e041c6dc4e1789be13844cf4da7873a10da6cad1fb1b2a385c08a8d9e9b2b043c0848d9498e717c42ff83168f0f192c1958c7285db146c3c340f181e2369a0a8c2cb03da3794129906102a20bb293fc2c923f949f63189202a4f716a42e551cf8b4615128cfd19f00493b562d291ce9d4f168c104908c98cf0cac633436386560d8a750cea11daa09b47534ea184de09ac75045d58baa0b1293cc3271ff10ef62a483bc9ea700bc1f18f52a4ef0f747a9428b88760f541454dd986ee376293ac303043d15762ae85630c0147962ad91e487ef0fdc1e45273812e045c030527186ee358a937c6a70d4213123c4c3d50f1149b62ea8464a4d708e40c842518b920942934c5c9056d499e14b86f69ea7026c0314dd987e6412a6e9cdd91ba60f747a94dd987aa0f646ec5265934e1384602526389c225da805c59f057e402a5abcb9b16ae0cdc5855261960a2e5c19b8b52a4bf27ec4ed833713d5472645191c9117d4976820824c9b4f3a146d3810f1c65496e7bf8b04a4b3146c2a8504d814a413214ec0730539495e00983b8a4ab06d42885253836a144a928ca3f13a207b45794b37966e2b9c19b8b76a3e3466c17c51ef88e2447a8e6c22d049534762d08d1c9fa33dfc7e88f76a38f078c846429d853a41328dbd09b23dd462673f810b1c7d45be30a862c9a5311046944c4d829a0692396c32918991c7638e872d1ab531be2d08c6e8bcb119c2f29188a02b0e9c80a8c76a11334fc679876b0bc6422259cc60712ad11fe23f8da292af44a469f495592ae2ce4271895492af138426f8956a263264c2718c0096f344c427184e116f145867fa839d08ea454a879c1b901ae3312100c529040231da86ac3a720473b3c8668bd6a0170cb410282889fa70b3c06282ea8e3743cc38d4f4f882246ca73bc219048932360c08c8c81df029407741cd838a07341744e5d8c12423c86d4e5b8bce0ba271bc6b30e9d337666e922c9c5f06f42894e1da04614d270dc1c5052a0882620c09b188131763048c5c9bd3471c47a4de58596094c1924c4f8a4216a46274de1866e3ddc1a7824f21a9375e28e8dd70c4113561c284d50841375e3cb879519e60e2490c4da588e6368e26e8da18312135a6cec5750a4a2c7e2d0900a8a8308242d1854093eb27d45cc8253163d1b9e029805500b236820f9c0990526071c0168269056a1b9c0f94d9b88e2186c07d84aa9b3318c431f4d97a3d60de40134d939906364602684849aff01f48c14457887e115a686c6c9210e41ba2a3c5a10a8d1a26230842e844b0a841124419890a17c48e643fd8c2e45bc91e80248007112400141ab813e1a4a098c22d048d00360168060800302440068689000203c66bf81170216391a000cd0d03260244006815b02621a241a484f903561af482986bb210e0ff420c80f1000131f600f80e28003192c05f8389074e01ec0008d9118fa04bc426884910b20b2c7e982ec9b23002420a8565092e03b2686c1930c9646da20cc1930c96144c03b818908310ff632581930a260ff427a906a99c302b407643fd869213e40ad809103561af485186890326192c28b800d07a60ff41f8829b09f20d240d586bd0e160f4c6d28de10646375a3a9d1c501c51a2632581930b2306342894419865605da098c091001a064c32581310832044c289818d1b451066048815b026200c427c83490f0206aa098c1930c9604c428b41a78d3a1152098c64b012200340ad807722c2064c09884190b2200a41a484f9034e1d4c35e45919906064c289818d1b3634346c8810d1b2e0fc442844198326192c20c8c8307a641ac048800d02b60d2427c81a70d76421c2c88ce11b2d16461a4809102b613e40068c83032604c42c881a70d761ce403b91610d12364c0c68d0c9b273674211844723e23662344c3490122056c27c86889a1b366c6c8810d092e214a344c1a70d76421c670459187a641ac6c98e1b07be387220cc1890a250c8e24b84c486030fc4835429b805201820e1c2d1064506a64e190d313d104d603980711bd101f60e38269060100360c9864b0a260624325819324a2040c00685170a260d2427c813b047e10ac03e812303521aec8438de51c6e38bc0a680f1806601ea03ec64b0a2600460c6812a801b192c0c985170a260ffc1a484f903521af435d86b920a642a403e868901e203ac247800d0022063c0c8823905860af40c4839708460f240e18223026a15242e1413583860154130813505360a8c15084971e9d070e72d84971cb904d610f86f7026a396a03ec64b24a2039428b812b019e035c289807d0277063c0c841358882112473b407d8e72039402a83ff008608e416182bd047e062483b83970846063c012813b09ea070c03a83c91a1a494c1b88441082e106413085c1210e1644019865300fa01ec09a826d1cbd494e75f83031df134360728d0d015a03b470584971c0d49462578516a49f1a5c343524d8c2a3fa2746c99710b606844b74e8b8c86145a3b3c09f0ecd) (ReplayFast.packedGroup 6 0x340e39a8331133e1cd418e833109be44c2677c99517f713845fd4ce788e2320c6cd8ce724e92a1e1a990ad0e2a178c6bb48558e6a0c74198832d12511d6e26f88548e6b40cc3ad873517060cdc16887b7063a0cc41968cef150e0bac376909b1c1e070a677c75b0e6a2e0c18e8331065a2c6430483370c421e5c38081c3126a04dc5444c8d84120afc8b68aed9da243ec2158aec9633182458c4b83863a0cc44a7475b8eb60cc418e8cee96330b447fe4a87950e1384499488590921384442447988f224d205ec0fd0179253e5a184e112c51d6e31d84f501fe144c3ad8c8c8e6b1cd41948331063a1edc64180bf09f22e0c4a784e116312e0e16592631706013c7fe4735865a0ca41988923063a1cd2677caf119ab13844a64cc983f2081c012475fa59e25da39ac4e114b911e62708a8886f311c47d28484863b18ec85c8329065a0cc4965831d0c364b543018379151e267c5a58b8f15fa470c19b8ffd02b231721bcc329066211e4194832d06621324965831d0c06186c96a837909c64b3c4b144818902295a1bcd13906f211e6271897686f3123c2718963129a0b2c3c5897d097a40049698cef0ebe19b218ed2cb06520cc419692d506f2491c23c8ff7017e37f439a80b3016e12ac6d08cd5133e24d44b18863059613046648fff066a4b3c302831d1359335696d84e31696434c377871506a21e2c19a833707960c7457e437986520cc496592d91a064b5464180bf06f233546d0c97709c62e3a66ac32d066236844cf893512c6253486992cf059618243778fff0a0633526d0c32d1b424b6e2718a8e9b43138c5a58afd21a60cdc37686ef21361c540e1814f06a10de623c848506f218dc3c58da0a5b306240c292d788f212a296ac9b509c63092969c4e3129a182431187970e02258c9108976a5a30cdc0e152cf866e2532966cefd1dd2172478152cb8c7619e22aeca8b125a066c530431d8c6e157418e4da188f24b146cd8da1180632a2964c08101c54b1e11d903d050d4b1693a8c82933342ec5c48999032e23ba42fc8f11176066c42f496590a225940d0897aa0fb082483e50b9996a13c485c52c3831205f428852c18c122b9a946c60f162549f63038bd8a4eb033c06c8024a1f7166c87d447f854249d220fc41f08fd496630292589c87110472150df8c96437a717c64b1c5d0e7e2d2839ea4ef1924946478988761e2292ec4f9009d40e62d2927c8e8316243a04fc182463f02344c59d0d110a6e047829a9adb124c6b6413580de04d26c9c4711b2517ce2c285f286fb02941be5017887e405a81ac60722193f9e302903499a3024c6684e218c6e3882601c2df18053ee692e824a9e37012c7f34c4d8122313239ac0e3009a32c2368c04b004a085c145c39b225d096e145825b1c150a2e0e28d67207219c401992771b763ca468682431ddd096e0e28d670da21cd42a5828b1e12096c2138f1a84b707142a58fb9054611241b8825b1dde02843954fb9838a359c36887350a9601bc03a8e0b1e36109478f828b084e3c2212dc54b1ad21b4439a825b1b76090c7944dd381263ee21a0c2a5068119462f886509ba300546e983df07b60f5c6e84015802a3c3a2fec5ef0bfa17d494452bf81ba034482850bba17606640d08970a17742ec45c52bd81b6320a2d8c2ab0b62173295dc5a71fe54ae615392b7889a173a95ac337255d41762c6905d1fe94ace1d391408eaf03a42b8440d881e1d5c206422f845e0782958c58d1f7d4abe1688d06a55b063c3c352ab872a12128c7c0bf231d14962928c76a1070f547d6439f873e161c84150918b0e4242954c22d06251846308862aa54f039c32e51af897646ba952c47122ca121287ac4751bfa4672867c64721e93eb628d854c8af315e47d64ef38b460ca415e90ce9dc318146a1838921ca1e5c90c87949b0307b46c04e0f981e04dc4da426b9dc2383c1358ef2a54730e461f85a9187946268c48db2a543185c2554aed84ca0a1a253c47309e232d45768379030a129a8b2c50f22ca144a88fc525223d45ee074917aa53f1614316529d85a21e42927c0350722493c03d4e5b83da1d943778e5b0a6d4a6e02a805302394a665e88bbd09662eba94bc1db05c513be21d84ee9f9737f42978fcb0036038a8dfc2cb237d42461cf85469b5718148484d8d80ee36ac6c6529580ee09ac695438387060f2271bc44709fa124c1dc8e3709894a4e19b8b68877f029c1df4d2980ea34a2948c25322b111ee05c847aa4d749ac18951f181b6341624385958bfe11d423b91f0864316546828320a51b0ca42cf8d989b433684681528b98c2084c8e7517b818e04648bd8fd4a5130e0c1e6523da48e070474251b789be2a22890c5ed04f109de13b8536990f167464350d1866e065c62e500588e211d48a54f898752122a7afc3272472012c7fc4317832e353a033c33102e9013e02786070c0a18243018bd915e2301c18b88e901f608b47c484ab200a0c4c1e391d500ce06040974317a5160c5c602860717b217848c58f5e8ae3189408c866b0f3d04b6025804102590c5e3048af10c0a3fcc603404f8c0e181430485e30c0630045ec8af1180e4a2454485c118164a3486885712242078c027822d1d4e07f491e8a15004a475407e82e9062e1bb419a91b716854a3e7808edf063e39ba946ca89180a181460385770c8e))) (q (q (ReplayFast.packedGroup 6 0x1bec5668bae8df712ec55288d08d5325f43248acd0df60cd44be8baf196a2ed43998ff711a202fc44a80e90d522c6408c4cb589c225f244ac6ef1a22225453a46fb92fa192437d8acda17213845da46fb965a25f437d8aa5837e351a37dcbaf05a2234468380e90df61c040e18133026e2ed482a818d1c8d22561938d8689e313c496b471780ce4bdc09e80670bca4c14377893b154a19245668733112a167491a45e580ce04f458a8ad9165a25f42f286ff89c62ef22f2cb6912fa2c641a886ff0e2a1c5c09b85e50dde1e645da8baf1fee3e1446880bf01b63f5453a4b198326351a2f2c133026e32d45da406780ce04f46a285e516322ef22f2cb2d178a2b645de8bcd0c12147431187970eca4a742f28a7521ee280c26f92771769179619580df255a17926a2c067027a19240de8d4480cf2c5409e806715b129267078fd880cf2cb45e28b6914922ef40338b1989824a647ed88d080cf3dfc85987970326068438088d10386035c099817500ce0cbc50190f714e92926596864702e6234452484bb175e3f8c6418a75017e2c62524c2d10c1219b485980e9020a2ebc7ff8fe314e9254619889f0827b04f45e8473388e6137632590df037e062428b90cd09b904f609e90390e662b64168860912fa29d47fe84e1017e3fdc5da4733954a292430482c91ffa44644a8413da0721ccc5e28a7519322ff409e8a028e6740e458a873325261e5c3808b2d15b20b440e181330c1229d45b48ffd1932317405f8a030326019a81cd20b165a4c0c5e2897d2526138c2708797177a2ed43ba864b08e640e45018bcd04a6312c2088da2a6072b649058b2d162a4c0c982c79725254c0e38081c312fa2da40a78c5ca603036c7fb520b81be482a97fc2bd2482424a956c1e305f9348e3258d229c5f4ab471752938c42182456c4b15a5fe2ae497f929316294bfe596833715b1098e0ef82629dc3146c77052fd89c623120b7c16f190d482e70784869473094c8c1453b8a3a14ea44ac895241628e297dcf7d090d4be60cb866ea4870d3c3b682a7049e490a97bc93b09c62b3a874c4111653094c6254acd92761384566495192a213845944211865a122c17d847708ea08440ff802497870b2c8be4a73a1d205e21b1c18706c529a65398881097629a2463cbc3118e12ec5d352f5872e009295cd2b91d9d4bce86d8fd503c602fc59552f187124bbe2f48f9c97671e840f180bf17471b8c59548c39766230c25d8ba29ae30cdc0d08d71255d43c6631919e9783077c4354b2b998a43c4965486b866221aa399cb2b17862f045b28ad10e6629b2925c06d049146367a58248a14b061492550058bf640127a3c1871e8d05ce0b980d70376123421585169f4b00a48524f4f8eea1dba6bbc1e31a150c8612983209a6b093c1538d34827b078c4f6406585a24b4419b866d06a202b40a7813d00ca13924ffc5a71e9d1cce19b860905963ff4399866718ba02fc09982af0326019c4ff4bbb83c6424a0b7c4610b3a145c622816f1aee00742104bad8b4a32da4f6c2bd259501de2268077231924460dd8cc490d71694041828e8e97134c5d147298f0a45ca36cc9ed10d63e940cb8910838f2eec5d6407982d61d2c0714033806609b40e380790db21ca2976c083198a05f40bc50978a42425a328c651090d43ee15190faa5d70dac1c8475789761d5a6d5c2cb1b554ba62a58f2aa5bf078c9654cd9864e336417b42fba5be0bea970c0df25c10d6e06f8cd906b54b9e66c82faa037406c7e352e58b5245ca971c43b07714b861ad92df8bfe122a700c3371c023dda96ec4bb032e1d5a678c6050b5233c296cc5a722e54b5605f90149c7b38f472852d3871232c2967c2a725970cc404185a505214b0604b809921594a7e06f832f091617fc17b5283892e3b12931c59f2405393e71e8e4e8093013402441518ec61dac84d86d50dc205427b4d2a31ea132e606d8cd9197132ce0ce90ad0132047a313c2d1059628fa2c1c583074632cc3134e998c264a7a6f7c5ab089e172a37ec5f10df9304e60982531689095e12b90768ac73a642838f6883b70fd41bb81db079515861348dee83b7498c1fa823900860ddc2b18561079211c464180cf2506076c0125283810e365a931c3f51e97010c0364ded80de01d46f64f3f8c0e4b0271ece3d0932125479e4e3d9e7e125c7a54e339c7a38ca839c059089241ca71ece3f069638f26becf2b0b923bba1c2c3851af9478e2d2928288b710fc2e4845aa2f7145c872c1830a1d01f630285a921ca313c8848cf10f3a01f433480a10b95313e3028c4ea04f130c25b88dc9a5f0cb4697447f8606409c23f516d892a3382508c09900a60a642248a10a1f7023c001475f8ebe258a83ec4e9175d3a5683e8e9509f6458a83ec4fd22c540ee18782309f67163c7944fa593fa21ac4e689bb22f62442128c43f04a10e4e1c991e29da33ecc6704bbb891e23045dd84b5119d096e7958eb11e3e3c4412d8ec49c9b11846bb4e0f8bfe11d423b919b06b52eb646088df175a12fc5f04da1892612547264d77886640ec2174d0388ee038a39ac47725910c7662b85fb18ed013e198831d0e6a013c965899095db0afc5764b8389c22a12576c63b0c7a08242c08aed20f91bfe19b86ff25a1215623884851f42366a027c85517060b2c819831d1a06138c7fe84e1009d) (ReplayFast.packedGroup 6 0x46549af81e3237618843cb8701123613841ad8775083e30ec4ab838919262f546d2822b0822443c0f04155a34e01dc8dd86210f2a1be43cb8701241605521adcc0917022bbc5a09315142509ce905857d081d05560aa84e3123505564788bdf17162be495a8b4880ef4a1c03b40b191fa2e5c18b89a680ef47c48d393510a9202c403b40f38cba11b424f40b18c3a179479f934706b64d640588b0d160a255c8ca838903c64a7c7e1894d26be107c2708af08163192c193861f0f2a1be40588b5b120a2fd41688d07066a06dc1b040b1864e187c3ce86690f2e1dd438086dd1bde05544ab91950a3a0e241c6838b03c60bec94f8fc301c20b1c16e8791083e253c9a081e718a2094c625832509a2105c058882901e505563258beb11fa289c5a980e905a2094c3368325066a1e1c1af89a7054e0554139435b9e7e187c3d086e3262e0d6c58688a313b62b244ab9195055e0e240f1834f0cde4b8440cc1970ebd0d6e30f87a10dc61e5437c87970eea283c1ad8957232a14746288389071a078c9708963117e20645928b7f16ed258e98a866f12c6065c4575347896e130c4704077a6a2469c460807723bb0c9c9ac84851b22121c0698397268d01de79f861f262e01dc586835b973a1e8437187950df247745074077a32a255c0f1838906b632c403b51a78c2e11c46418d93090a034c25283c726c20d1c6cb8ba5974a469a9b0c327174a46b2896ce172261148e29189a68a571464295852d0a6a2f54896498b89be138c4c5519d8bfe46749af519b89c62462575c94309c22baa5bfc2d1253a11b410a4b4589c22dfa59dcb3b12b1263e304861f0f3a19a498a8f7908a22d1203bcb7912aa263c31287970f3a1e543b286dd0e021dd433486f926aa4c744e8851d1a7e094c1578f790712166403b827285fb2f548cd82fc93a3243427189d0a6bf0b6c5ea8f8905b94d76953811a941f27ec4f58879256a283a8eec2af23ba0d3a3bec6b108721df29a8d17926a23fd49acc3270bfe11dc23a91aca6a7093c0f05351a3e215f49a8840f88ba0e743a68405081e3f1483b8430872b0e941ca82dd26a614b40fd9358a6a70e941ca8bd525f54d46943857d26a60e749a88c93083e034c5ea919b269d4d461e286250f2a1be43cb87010eca2de44c7895526aa44d468581e326a20b6c9adc52d26b308ac9abc26103c14d5698a92d1066e42cc0a78913255e211a9a9c3c51af94a1e30c9286a6a33fd464b847517a94d3e11582c5048d4d369a491aea69702fc86451a981860852475d1a911d5148e2718c1888d725642718b44842b1be40748d070616071415082210d92194c291846b0bd5080e06f92e1091608541015349820234ec23b848692bf2be42718948923725244d7891b12e640344af534785ba46b2870c64b21c12fee5fd8d6b925a138c5454bfba63a1e2c64b874d017e3e7c5fd8d6a9a470ca415e8d2297f7138c5fd52c989be138c4c5892d1286324c05f8f9ea3a70e742d28ff5192e1d3423a84772592454a71fce3f021e36ca108c0df04220e941ca820523a54aae7be92ab01c600941ca8d60a557121c9559274a68b4d0c37087a10c4618243028afea687431486d8aac8e3b02b438e49df9666277c86e8aa694972a6c52d8a4b137a403451d4ae18c0a2b828adc5fb22b631829a0c91d09c22852204c59d08be1e2c1ce808d086e49242045317a62e2c121e2c617078a4cfe23884a4a67b431c52f533b953607b486390c51561422e03f908aa66b4cd45235339a3662e7244cc19711314cde4e581ed15814cd64ed81ed160935d630b8d74a60f117c1ce808d0e9a4c1a190c2d106412b86303860915c14cce4a2933189c62bd2101c2031ef94cbe1158f7ca65b037c6fd835b090e11dc7cc532b8c3a04f2994d0b302964882993cf9f03522a6c532931514a92d466168b03144a2d4498a8b94a64b049c2435263a4c6402c991c08b004d4c8601e824ca58b11c48c292c4a63f138c5c3531d9286138c579531b885638849865319868e498477f5317972e30bc5138b53262b094c7e84cdf9f3e2c121ccc5270732337a989c47d1d192a362718a8ca623083418e530f88ee083a986c64b1f254c2e924842ea613168c1b9420f841e07f401250ab9efa42aa983cfc5080914a6293852917a947e61d1914081ef0d1407b83128dff1bfc4be4e8d8c3647e2476ce8d032e066c476530583020cfa981c52924e93526877859d1a92393296bc64702e54ab60cb90ac9a93169c6a45299872a4742949c39d18d544461959110977305fc1894bab97562ee293bc63108e618028fac63d23e948d66c88024891300fc24445db8c7a176a911c04f051d2c9e25d84c3164d2f560708bd4a24f44042438485072e49d2880c4751efa49d41d4848ca15749d42434d919b22121a6a3d0ab0306351a877c6470b3a43ba87bc6470bbd43c62618baea073062c0974fff89c6269a7c2c4e111c535f66be8be3098223826bec4b3220135162718988828f035c87840b5816a051a65ac5fb257e121a5eac0d300492dee5bd89809677138459d4b7b89c22f5258cc96d09c22dea07ac2e101e92b3606e91d0912b489c26f80bf24462dea18cc0b306311cce1e28d9a8e2f3df48c246fb9afa3c7a354d1271905179609e8bd08bbf16742ef413d8e2e04f42f2806712fa1bfc354897d0c92)) (q (ReplayFast.packedGroup 6 0x18943ca86f9193219b44fb42219a76429210ac865201a21f20e4c7970eea1d9428e80c99a7e342c058c38900ef078c066400f941e367406480b100ee0724110800f160907d659581e32685003e05880c90c3a179403b81c9044218943ca85490c12431c0fa800f101e22d42d68b6e801f152400781e505921e8437187950df21e7433487970dba085417388fd0b5b00dc37c82c9248a46a2173cc911065085646b882517d237bc7e491730cde16b4082872b0615003e438800f140d07d686386090442189413381f5116a003c5b741f5a18e078c05f862517461e82007c0370f2a1be416492450f2e1dd406180e9042a0c2c00785971ad240fc0fa4221817e18943d086e30f2e1bbc3b287950a3a34fc6858c99164a0e240f182e70bd217ac30391551656273a0e4c077019202c47cf8b050c4a1e5c37782eb0bce37ac0f18d1b1f3e1dd43b28d3f19320e244e480cd90d63ad45eb407780ee032430e85e50c4a02c48ab8221152a02a605f87951f9e1e5c3ba87650292147469f8d0b18a220641c4803b0916119c2f581c90152033434a864f00aa016424f87e0844301dc533861d0bca032431287970eca198c1108d0a8cc701dc54a4221819201dc31287a10dc61e7c335879d0cd21e5c3ba87010eca34fc6288819007608845258663148a1f6c4db887b1bde45cc7bc81e71f9216b41f1935c8cc718943cb86ef264e198c43e931510c9198e3cf866b0f2a1be43ce8669256a03a44dc811b0cbf0f8c7bc42218c4a1e5c3b280c91a7e0e2481180b08193367430e85e500ee2a6c31287a10dc61e5437c879d0cd21e5c377854912c6197c5c98be710622c0447c8c2d0c0e0b2486380e91f920324683830b06760734110872b0d92113c3318f7903e9197e03b80b10c3a17944b180bf153618943d086e30f2a1be43cb87650a9232645fe81f103c607a417388190cbe2cac336c87513ae282c95a89e68cbf18943ca86f922aa46f445c8ac510262044336830b0186197c150902a90330e2c28f85348f9325b442c81a1132902c6058877b8afa3ca22efc57509c622622bac9410342212a139d11b21d641ec49540b180ee18742a480b104e607047948e850aee15d42f286250f2e1d9440c831f167615c498e42739b3a284c058854904e615dc5a086250f2e1dd42ef87c911362b7c4a1860723fa179c6a445df964a431c7cf86090c4a1e8437187950c8e1dec0638159116a42bc2ef4b4180ee02c450991570c3e1e5c3ba82730aee2a543e4c51d1a9109ce50980b10c3a179403b85490c4a1e843718273167615c458189d311362b0497c89428ae318943d086e30f3a19a43cb87750eca32646858d3f18a207a44ec89cb10ce24343e489cf03e20e2c6f78fc9062e065c0638570967718943d086e30f2e1bbc3ca86091f3e436c592877b018e056447d88b50cde21c23bdc0370df20b24922885913021dec8d44b258c4a1e5c37787650a3a4bc469f42738c4a1e843718a8704e626fc444892d15264be453042738c4a1e5c3b28d3f071209cc05f8c9308f12a1e51b8a45136e21ec97c891e84e718943d086e3126a299c4478273032e19bc4e3431f8c4a1e5c377831e942701dc54d80b10c4a1e5c3778d9d063f0c7c64c913d13450c7e89f891881633a9c03b80b103823a1431287970f2a1e843b286ef0e021be43718a13017e3fdc40c8a87063e2bde8a18d3e950f42ec5ee8af7168e2e2495a88ee9033206454d4a138c4a1e5c3b281c11d0a258c40c8f9f1a3624dc2718aaa941f15dc79440b19d4e01dc31287970eca1bbc05880bf12c6283c7cf8d1b219224dc69f838909c232c45544a0f817e258c27c86250f421b8c3cb87010eca0d1c98c8eff1a7e1d7c1c484e11962293452e8065147902c6058840e863f4d0c0f18b3b15d62c649108fd1063e459c92140b19d4e3cfc50792610161283e31287970eca16948ca8d3f03c60e242458c930bf617fc23a9153010200f46b0822b04f609122b8ca870ae20a5c95349b3970624b24b1d0bf153520662ae8d3f0a574b4c49444d19e163c541ea8f2288c72a6c7cf8ac5113e4ab44a3441f803a02040269152851f3d046e683d91e710996132828e881f24144d88b0d173a43445ad439589c2257203bc077064f34bc65e80e10bfe461416e407780ee15d468e4077a50e47c403b414f89c61d7a09ec4b717c501de03b813d064e48340c08d86827b053c03b861d081e107c09e920b0aee3cfc9a3861f0f421b8c3cb87750c8e16748778e4d0bbe169c20882a7072a4ce498b439586a60e541a7441f8c8e118c8728c84881f191c30b84711fc642e41a384a51f8a009c0b7415580de374a0a7d20b029e01dc2bb81550382491c74b4155a60e23020a7c0770aee0f1430e813d029e05521cac8192391055623886171b06320c2428d9101a62e94252414f868e11c430b84c3190612146c891c901a612946af8ba480ef47c494391a702aa4d64193807723760e5430f87970e02336405f80d301be26cc270814f081e2bba0a7c14f120d103e20f935f2359053e5188bf716ba30ec3ab82d104a6053c19243958c3a409c242839502790d6e236865c84e7065c3ab8bf682ab01dc8dd861d0c421e5c3b291a702aa09cc2f2902716a20d6c06f8e0f09160e2469f8c3a86b746ec31087970e021d9448d84e106b611cc2958c3b083e) (q (ReplayFast.packedGroup 6 0x22422dbc647032e0d4c15384610b3a1a244ff85dc89db22745ab8316899b2b8430f87970eea24344a289431a8611842ce8389126e43a421740e795c2187c3ce86690d9e1e5c3b2861d0b1e4cac5808d3f06b6039c5618b39158d039e570861f0f3a1b3c33487970eca34fc1c6838910321dd46288d0b0f421b8c27084cb16722b944508aef076a0c5c6499259079e34ec26680e71ca9132e4ea889d25f22c221adc949127a1cac4a24273844e003c139835b2656132c5cb8ae10c3e1e5c3ba87651a7e0e24276861f0f2e1d9469f83890a3a16dc94e846709161a960708085125516de58b846112561a241da8015807a196400a44ed8d1227d48c944cba6562b8430f879709961c0427685b70cbf21c480688a88b6f43445a944ed95c2187c3cb87950df21e7c33587a10dc6132c27687750e021d946858d3f10320e2427093550b6e2294230892b076a0f3c01e80148b6f31440cb831706a64a6c19d87c324bd13b638084ed144240345a644ed8b8e1dd438087651a164d544f288ab09cb065c18b835325360cec1568269189616dc8c144cb92ee2b8430f87970cbe4cac30f87970e02132c423900d1099132e30f87951f9e1be43cb852109f21c049aa8953076a03a481a84a1093e16cc26584ed0eb2139232fc701122e40344ad435b89f22b8430f879d0cd21b3c3cb876526560d6c32f8b9b168e34fc3528b3911751a96290861f0f2a3f3c3ce86690d9e1e5c3ba87651a1634fc6288819071a2ce440a8b7513f213841da80e9221a079c250849f0b6613b423686a48cbf4cac570861f0f2a1be43ce86690f2e1c049aa865f10ba22b443892e511f522b630f879d0cd21b3c3cb87651a7e2ce4483485d95c2187c3cb84e126561e84371879f0cd61e7433486cf0eea1d940cb831706a64a6c19d885d18621e84371879d0d9e1cac3378a0690bb342c69f8c5110322ce44f487c3855a09a46259183088a32aa32fcae10c3e1e5437c87970e024d5427087a10dc61e7c335879d0cd21d9445581970cbe28843378c288cbf34fc1c4865f017e324c59e465f8eae047c504865f17dd0d6e570861f0f2e1dd41ad890f12da25bc4b9929100f90d6e570861f0f3a26b41ad87c18cd21b3c2d4872b22e6244a1adc61f0f2e1c0448d4273844e003c570861f0f2a3f3c139835b16ce2dcc5cc8b93237a0ed46a184a1093e0e2427384671256433c823848a86b72b8430f835b0f421b8c3cb87010f8223fc43a88f92212380445647c195c2187c3ca8fcf0c3a43440cb85e516aa2d3c59a8d43076a03a43ab83890b63127c05f8467091516be05f875686b71e5437c897110ba261495a895c84e7089c0078ae10c3e1e84371932b04e62e7448290d1032e279c3378b5884e7187c3d086e30f2a3f3c3ce86690f2e1d944b889af10ba1f043e189a9130a268c48c85b11f92146c88483b501d240d440c81e703de127c2d7835a844f089c2cf82bf04e62bb4104858126420a42139c00f15c2187c3cb8765132e25640e08e8513321f24139851d1a7e0e246588aa70bbe2de2553d14d1f3925664cb8227057e167c0078ae10c3a17944ac8ab116062e8c553889111363b8444e4aa78c8e2b848ff91fd155e2a9c2f38b8a9747191c5208a43147614745c5cb8b20692c0e48f894512863b8449b4ab19536251c44f91ff1561256630e82270b3e17944cb82bf001e2b8430f87950df22c0c424895903c646549a28a5114f6298495a888892b3187c3cb870112b23e7c4088b2511524ca445a49598c3e1e5c15f859f0f3e19ac3ce86cf0eca2564290854f0432091402d803d050e093c5d18fd1023a21f25d1ca611a7e1184801411d832e0c5c181811c8a9f191c5c5854e92b3298c44590d114a521264248b2510b226044b692b512b12126493892310924ad44904b038c8e187c3ce86cf0f2e1bbc54d8ba51f3e2c0c5d183b51f5a2e2e23090e2932f089c102832d001e402c15f8f750b3e4904148498d932e260c42d849d131926ae323834724c5266e4b981a11335089e5ef8b8b0412003c570861f0f3e19ac3ce86cf187626ac604852118de2b5c5638a4512922b9445087f5221a0c5c8ff8197018e16cc6ac85b5023232cc1138d569813290c44e894523fe2aba4d5c61f0f2e1bbc6048a9f059226ac7bd83a70bd126ae480881113553026104861f0f3a1b3c6378c09153131be2908c4f0b5233c4127854f054e0a1c10c924098772a6c5868c09a5aa3e7a5efcb8b075b08241968bdd07360eb416e82f497bb0cb469b928b01c20bea5d2c9a311f2344454d4ba39352031c47f4533a18e0e2429992ee9607261406388da96032c0c57f8b010e562b7a3e4c7c9218241fc5c34b8b801e2e2630e8fb297070e245bfc3cd16930e042424b47972a1cac5b74b41934623e45c990d1169d2ce62d4908324f5284e05f82fa941f1d348b04a0b8bfe4d7a4ebc5811919116e050845a9373181c94644ef812e13ba4b1c39918dd15ce2b98d74925711848cb489989ea4952432c0711bd9212e02a92a6815f02bc91f44cd80ae1332412c05319ad204e02c8d2884a30a64128437d80560df2408c60924fd0efe1539294822b04541df47e1813a499a3bdc4b71671000e15180028e57182c84b466d8eca326428e8d3f139e27241c486072431003e3bd800e8cc734ec08084770915193e7008b4e85cf) (ReplayFast.packedGroup 6 0x2c9410a92b514a5132e41d88f7099a2a42231c7950df21e5c3b28e0f01be4cb424583891a7e0d6a185c227002a003c570861f0c3a482c54d90c71f3e0b9c0f180bf08c60c2c29f87950df223e45f392b5169d0c2e16490150f2a1be43ce866911f22f9c511858f185a03a48b985710615118e80a8c26844f089c2318014894320ec53788c909962ea2231d0d52655089e00a8331001e2b8430f87970eca089c5ce8463057e14fc2508221117d12862fe8b6e863f20ec18f8a6288c7003c570861f002a089c5ce920b0f2a3f3c3ce86cf09da0b242318f7b08ce151c39583b508d222ec5c080e90942139c8f045478b262dd2231c00f15c2187c3ce86cf002a089c5ce920b09da1e5441d831f916e13345b84227802a0cc40078ae10c3e1e5c3b2831f044e118c15f853f0a8e14842d886d90442223a36cca7b0bfb4b7c68545b18f2e1bbc3ca85ad9faa470488345478a7e205429f8ae10a8d088611091ae8a8f20ec30f85470a9f29f45928be488c7003c570861f0f2e1e743678015063e089c37784630b5a153c86d81e318de241a2d6c463001e005418f82270a422b8430f879d0d9e18742c985ad076a40d407485510ae243542c745ad8a4229fc5928575074e2fa22c9cc4f1a6a33c22b8ce4b246234ec93883cc88c7003c570861f0f2e005411387a10dc61bbc23192f31115118e231800f10762b8430f8015063e089c2a3ca9909971e5c377879521b616b47ea4463801e2b8430f8797002a089c3d086e30dde4bcc53e435b91ee2f9495a8b4c863f0054139c00f15c2187c3d086e30f2e1bbc11392f31535089e06f8d2e80bb2fb447f92b516a900560078ae10c3e1e7436787970dde089c00a805d04e60c7c1ad8ab9146e224c4e58ac31576031c64c872b05de2b0456381e3074e0ece2c0854686b7017456c800f002a089c02e8ae10c3e1e743678273063e0d6c1d985811e510ece27183b31136219c64c887a87672b8430f87970f421b8c3cf866b0f3a1b3c3778197062e0d4c153829708c63f4c06391fd05de32cc08f81190bce078c02d82450432132c2a883b507661fb484e44cb93aa326457f4463947e16745d1435b801e2b8430f879d0d9e089c00a805d04e61e5c18f87a10dc61bbc3ca8a87099614841ad83a70bd2486c23188970e562282231c3a715c2187c3cf866b0f3a19a43cb86ef032e031c177811f03c631dc2fe8d8b15663de44e4435b95c2187c3ce86cf0ae22c0218fcae10c3e1e7c335879d0d9e1e5c3778a9b160e227c5628ae315aa031c8fe8197076a0bbc231811f0bce15440f182a700b639da139cae1121a247c49e8945128e24ec1ad8c99076a14844a185510a9a166c2c09231018341241e6405d844e00540078ae10c3e1e743678273063e0174060875914b213b4271858122d2297a276ca5b14c61cac53240c180ba003c570861f044e0054139831f0f3a1b3c06081c11e523a142c088ed0336065c46a88c50e5623c2060c05d001e2b8430f8227002a09cc18f80c10db216dc3ce866909da232497288cc89db1e8437187970dde34440cb866f14e1030602e8273044e00540078ae1063e16dc30f87a10dc61e7436780c109da14843e1854f911a1cac44144ed911624044398f9f0677056433740c18c3e1e8437187951f9e1e7436787970dde34440cb83a7018204743378a7f076a03a42d88756823b26f439589c281832a5c33789c080bb09cc1138015063e01745338811164a22d202ec227002a01745e286d9193229d202ec00f15c2187c3cb8227002a09cc18f876500ba0704276405d84e6089c00a800f15c2187c3cb86ef063e1e84371879f0cd61dd43b287c1171211842ce805d111e2c9447e405d8c8e148430f87970f421b8c3cf866b0f3a1b3c3ba8197062e0d4c19d82a70a9e177410d811d0606169c04c805d0232164c2a680c110251f063e085c70f9220564458b2511ed1f2668889c11522139468547c19676270454b92f911150c7e54d831f0eb3431c7cf852983c64b52139c015044e26c41398923121e431c7cf82c922fa078c05f901512d909ce0078ae10c3e1e541138015136214a43ce82730eb207047948e850b0225943e0899b10bd1d66139800f15c2187c3ca8015136214a42908759124a1f0e1d385748eb309cc0078ae10c3e1e5400a89b1044e14a4290879d0f820e9c2ba89310b6f16048b445758f2e1bbc3ca85e9220d14a641d892f1306216c266d0c70b5a3e7a139c00f15c2187c3ca801513621be44244015a6220052073cc770a52405200ac00f002a039c139933109c64c742708d4325a62ba2139d32b038224f44a28943127215d46a183b517063a4a073d32b002a039c0078ae10c3e1e547e78797099a09cc98f87651a7e0e246588b7884e725ac139896d12ce213c24e8d4325a625a2266c01501ce0704113800f15c2187c3cb8765099a13b627687c91d0913b669f8af709c60e2405f84e119622f4c96e88e2899b2b844d3861f0f2e1d9469f83891962187c3ca86f90f2e1c049aa895484e7260c4d0898d25a61dea073c1c113323a1200ac227001e2b8430f87970eca09cc58680e7099a2ae45608ac3157634fc1da838912561a242308014899b2b8430f8b0d099a1e8437187970eea1d94276932b0a42191c2db889b15be11842ce8197220640d22dbcd3f071216dc433868921d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x342c28e8076840b0e7430f87970eea1d942a785210aea16c453d419580ba00540078ae10c3e1e8437187970e021bbc0ca839d253e2a6c17390db03e7193c511419584e60172064c331042102a602e86750029017600a805d00fb161c794405d802a003c570805d015203240f9807d0e9a2c6203ec61f0f2e1d9469f83891a1600ec3ba8c510f3a1b3c156821d0a420f4c3cf866b090a12349a48cb108ce02fc94e807d040a065427088b0840b213c4b980e9040907ce4b384e10e9a2daa064c0c9001e005402e80a915c207cc10f861f0f3a19a49a4822709c20b343a688e4859b4d2407481970eae38d40a9817d1c61089e48a885925ca03a44d282058b16395a0f9c61f0f3a19a40f9820509d907ce30f81f30f2d08162c5840883e71d9469f83890a421214233929d01d5067e49384e114ed03ae3b28d3f071232c4075419d9926297208dca7b1302344446b40c9801e005402e80a901922b8430f879f0cd60cb41028d3702020674113819f12da22d4074931f040a0cb417289ab25ce38e45ca80bf189e33c40f9811a833f081419683d315c2187c3cb87750eca342c69f8c51071200ec166819f109e138c459419f8c3e1e7436782ad043a1e7c33587951f9e067c509819581d21d5c08d81950cc9067e074896b093a25a464980bf0eae046c0cf8664859b1d9469f83890a422b844d5848508ce4a7403e8b22844f2b8430f879712ce2dbc11384e316d9089e3b28d3f071214844d5848516ea119c94e807c833b08141968ae10c3e1e74367821d0f421b8c3cb8701044e0ab410f819d0b4a3784454419d9a6e040430f879f0cd603a41e992e71c7202fc3ab811b032e067401687bf0cc9087e570821e855b14842d983b70a99087e30f87970eca342c69f803b07121dd4628852107a612142468cb108ce02fc94e8f7b05aa0b4c10f88a709c22132113cae10c3e089c3cb421d8a4216d410e42278a421d945708beb1a7e0e242428cb108ce4a74075cb2f09c2254a064d1d3002902a65a0805d0a36003c570861f0f2e350c1c484851962119c94e8395167d017600a800f15c2187c3ca86f900ba032405480eb12de13843a68b7c81d7187c3cb87650eea1e7c33587a10dc603ac3ca86f906b6187c3cb87651a16147469f803b071220ec1e9861f0f2e12142468cb108ce02fc3c882d505a6087c42d84e111cd087e30f879f0cd61e547e780e90eae127c08d819d06d62092075ca0916e2260c46c8be5032e342c33784e481932b8430f87950192132c592934d111503264c18a7d10222362054c00f17e202a49a688b68153003c570861f0f2e1e5437c805d17e20d6c102832d0eca2b8428e8d3f07120bec05f848508ce4a7445592dd12b5017602e8b98802b00540078ae10c3e1e7433486cf0152032455c8ad315aa4cac07589cd25ca14fc56b40eb841214fc6378ad6819302a400a800f15c2187c3ce86cf0a8e089c23180c901d62aec39583b5059a2b1a075c00f15c2187c3ce86cf002a02a42a3822708c6032407586690b260ed416680a9044e118c290800f15c2187c3ce86cf0cd200542a380c901d6164c1da8551206a16d41f687970dde073410f86cd222e40842d9872b13b21fd41d382ac8b27273c972853f15c90fb651d872b076a2914166c59b0b0241241e68f1481d72b84104853f18de2c42064cae10c3e032407582cd1396326456042cd8a422b8430f879d0d9e0adc1da855100ae1b2c3cb86ef0f2a40d42d985b5039a087c36690a92042445c33687f113a60ab41c48f7107da026c83a42ada06a0ed430f87951f9e1e5c37785e92432127c6ab8d59055a199a15bcadf1932273a075c5210f3a1b3c3cb876514761f743ed8a41136e0ed481a8d0b1032079c0f785510b6a28d410f86c90ca611b416b879081931484570861f0f3a1b3c3cb87750eca164c2e380c9056e03ac56442b7871246d469f920715bd03ae13385210f2a3f3c3ce86cf0f2e1bbc2f4879124360b3c16685fd076a40d42a8849f0b6a087c36690a91f62445c37480eb1ab2199c6a7819d056d17f63ba876515be16c603b8d0a81931dd43b280c91481164e0648b0089430e24066446381522c32113c0a9001e2c2a08ec5a30412473c909915d0a4e2b32054c0150152482c08e8a5916ce431c7cf8b2503c602fc80a8b64823b003c00a82270152482c570861f023a118c995853f0a421e7433487c313764b94538446395c2187c3cb86ef14022a6c64c90c71faa14a45df411d89422f1a054c015001e2b8430f879501522e7408e831f173a299c2908ae10c3e1e54883846706173fc47cf421b8a421e5c3808a5b0ae215d41d38b6e823b187c3cb87651c1e037c996848b01e70e2469f8b9681530054054853f0152151c18584630a42089c0078ae10c3e03cc3e1879d0d9e1cac54f40f38a422b8430f879d0f8619a43678a7f25ca0472054c5470616118c2908227002a003c570861f0f2a1be43ce86cf0f2e1bbc2c983b5206a15442d985b500ae086c05485ad11124ad452840a98c3e1e547e787970eea1c043b28d3f18a2206459280a9042a0e343ab80e9033a03ca2c9c7970e021bbc2b88a0714f640344ef4571964a292a2a3d20b002913b650392e517d1118e1858227002a003c570861f08c6133430f87970dde2a6486d85291fa9133630f87950df21e5c380854f0996) (ReplayFast.packedGroup 6 0x138465888b080bb01748a4800f01d60b9c593800f015612ec260805d01d60b9c10986090c421e8437187970dde31fc1d180bf090a3f542fd80b908ea15fc33a82ad062f3e6407342ad924e29fc97c89bc8427452459840eb80ba003c26184bb01d633fc5b440eb8c122d8463f83a3017e32c45b586210f2e1bbc7ea8a5b241613844b3405d801e130c02e878b265501760078609042618843cb84bb01560174380821080bb003c02e920b0c12084c310879705ce12ec075405d8c1218843cb86ef0eca0ab44ee8c83071202fc69f805c855b003c26184bb0156187415689fd14d214ec5d342ad801e0ab425d8675033d0ab6156800e84e7296c4f7917f16dd046e7ea8a60815702ac1d6811a844f1874679838909c232c446184b711a5046e08d827311fa046c304822719e60b441c484e11962229a139c11b04e6182442c822705a22132166c8eb19e60e2465882cd09c63e12166c8570966214a08dc00f098602ac16682e7062e046c5964317801e130c995878b062e003c25d8beb059a003c17384bb0c1233cc1c484e119622cba18bc2cd001e0b9c25d82730f16254a166c0ab075a084e00784c326561e2c00784bb0c122dbc11382d1162d046e10983a317b902ae139800f059a046a00bc6090c421e5c3778fd51cba00dc3ca86f9059249143ba851d18a233cc0f480ab0f223f4c270836f0cb6005c2378697096e0e4208dc6090c421e5c3b2811b23a6220425b888313ba452418b411b8c1218843cb876505923ff405f8c83091a0e2469f83a702350c7e42984b710a1046e377861d023612dc8e988c6859b003c26184bb04e6182430e86210f2e1bbc1669149073e29a46888978859b182431087970dde1d940cf89dd19060e2405f8d3f1faa474c536419f8c1218843cb86ef023633cc1c4848d196202fc7ea819e84e7482c13982cd063d02ae01b86210f2e1dd428e8c5119e607a43c880ab06de1d7466d431f8c1218843d086e30f2e1bbc979888e85ab18843cb877505a90bee30486210f2e1d9417d888714f212f42388881090a0e8c18bc3891a7e222217dc6090c421e5c37787651faa02fc2468c8311822bdc1d188ea85cf182431087950df20b4419b8309021a317216ac51d19e602c47c842d38c1218843d086e30f2e1bbc97942cda1aa003c261861d055a19d42f242ad8982182431087970dde1d9415684711906121405f83891faa34fc54542ad898212ec30486210f2e1bbc3b28a7917b63f5405f8af684e709cc43f82c90c12435411388b484e7003c2618273073e2da2139c00f098618742f28675001e130425d860914be2c6c3138b6d242e320a113c6210f2e147467991a50f2108865468930834f207c0d381aa843f405463b821d81ba0344630421ba5724b2a031c389017e3252007c063001e2c32102d31d13a232640a2400f801e452431287970eca27741c48d3f2631072614b9018819330d46a18c2e80c7018c207800f1fc61824031861f0f2e1bbc00786a91535018e0319149001d02a6228927a80fb297c86e89f280ef0684967835280c7018c0078f7f0f2e1d94054807713ba0e2469f878b00f901de0078063015201dc29140a99fc6003a03ec4a724c9018e00786090c3e1e5c377806300ef182430f87970eca0052031cc83017e01767ea8a94805b18240544015a31634fa007c01500fa0174586805d002a018c007839d19622baa007c063005a01dc02e8015001e2b8430f87970eca342c69f81e30712032424285ff032b0bd408fc45d090a18ec62384d50a1d0326570861f0f2e1d9468587a10dc61e743348775266603244e885df25ca0d4c1348c4b082202344af40c9865a099c570861f0f2e1d9469f83891a1600ec0f183d30f421b8c3cf866b0eea1e742ef82fb0b4a0d4c1a880bf054e0a5c1b49215049e16a46258d530822047c04688a080c700b48bc8014805b01dc02e801507a6003c570861f0f421b8c3cf866b0f3a1b3c3cb86ef0192018c52089430fe2226c56f8aff032e0c5c0638cb3055a0d4c08f82ef052e00b43324063819201dc02e801507a6003c570861f0f421b8c3cb87651a1634fc01d8389090a1234794847701c6474c2c5803f008a2a1c6dd8e0b19324b047f08062828b247c2718a3e819301dc02e8015001e2b8430f879d0cd21e5c3778795028a03243368f29148626dc2c592e5148905165708a4115fe33b4914921b155903260078ae10153072430f407780ba003c570861f0f2e1d944498ac3158a2b046768d3f071201dc94f89391962138455e40778c3e1e5c3b28ac11a16078c69f8775146e4cdc250893923fe2a8a02ec01500fa017400a9179028a0654007801500ba02a403b8ae10c3e1e5418f821b019229845c38895163903265928a6680ef2b84064839d0c3e01dc530821d172101de30f87970eea1d9403b4195828a017400a800f15c2187c3cb86ef172606544fb839d253e4cea0cacb7311720cc411041458152017400a800f15c2187c3cb87010eca0654102821f22f213341ce85210f2a1be43cb87010aea085495a8a4f235e137c080818d028a293210fc2111a7e15c41c4929e8423281c8068b32840b0654054805d002a003c57080c9073a0844102421d8a4215d2108c61f0f2e1dd43b282110a4215d42d8888915062a2c64981a10b5d084630f87970eea1d943ca84cb00ef)) (q (ReplayFast.packedGroup 6 0x3f4c56e914f15d2486c3a692f71032195c033873b1c86105c221849a815f02bc31287a10dc61e5c37780d701e602c200ac4e3015e18943d086e30f2e1d94064860701e64c7400a893c81e7181c7ed80d71656455c56f81e317f9032626f84e3015e18943d086e30f2e1dd437787650f2a099c064931d028a1ee43dd893f0a3a404c69f81e90e9a07c41c492f713ba17a490c8819127a17ac16780670cae104439d8c5f1c86139c24d40c981ae02c616a81f5148102be31287970eea1d9455f8ac109c614748098d3f016224e202ec6210c0e0adc8ab401780ba003c08d80171536182431087970dde436c0f182c91ffa02fc80a805d80ba003c0818017019203cc54d8e5d0c1218843d086e30f2e1c040f986090c421e5c38087950df20b247fe8e5d006e491464c81e90fa6279c19b8f77060e199c184829304b21c4436b851b015e486a079c0171726017400b80c913ee326454d40c9819203cc00740c9801e080c00b80c9001e089c30486210f2e1c0454d82c91ffa02fc1398ff709c2054c9688b3e84e70b243048ffd017e18843cb87011cba078c4d1848708ce17ec2ff91011fce26a44ae822b26a63dda113ca9b12e20b243048ffd017e3fdc5a24215817e4072064c227001d005e00b9149001e005c06492bd042a182431087970dde11c43c5848713ba02fc1c484a71faa33cc4d942158c1218843cb86ef08e2121c4ee80bf07123f546798d6a84231e2c25389dc8193005c7ed800e80cf31448d98c4b053e43b200bc01700bb47c40074017802e00b6094800e802f003c016805d00ce005c0648a7b125a12dc270932b0e9a2a12064c6090c421e5c3778fd5017e3fdc64b932b096e2dea00bc00f005a017403386090c421e5c3b28795020633cc00b819f07120b4465882e680cf182406b80c9091a4cac1c484b719e62faa02ec6090c421e5c377810300ba0b341ce8cb1192e02fc7ea892880bb182406b848d071233cc1ce82ac805b017498b805d005a003c0328a950c1218843cb86ef1faa02fc7fb926480cb035c488405d801e182431087970dde14744ab82150712123465880d708f100b6033860900ba18843d086e3001e040c0168065042209cc54989bf0aba19ba139cbfb2656182431087a10dc61e7433486cb0f2e1bbc72e8fd5006e0c7c4ca8c150676285a108c06500ba019c01686090c421e5437c879d0cd21b3c3cb8701001e2d441089177265637bc4c7872b0fa2285c4df89e308a2397485983071ae64162032c00f164a09cc18b402d805a2a54304805d0c421e5c3778fd5017e003c033802d02060b4c64b932b0c1218843cb86ef1faa397401b87a10dc61e7433486cb0e020c7c4ca84e100ca11aa18fc4e3259226943df838908a241641f485cb14220fba016c6090c421e5c37789570a6600b418bd139151d0bee3ba80cc85cf24842708a4c80cf351c03342159faa47047ce406780ce017400782150a46040c1668b251252132430486210f421b8c3cb87012272019452742cd8c120ab467980170a550ab61568bdb097a2e9a156c4b7178908562c5930680cf182402e86210f2e1c04007861d01ae08541138067055a12dc246912b04210ab600792d7044e4c5c139c0d70c1218843cb851d12ae2c941c484851926119c94e8a4f09be2932113c33101ae4bb210ad177001d080e100910118ad0176007805d025316841d38c5722ba440208dc0db1901017608d805d001e036c24693010c1204a208dc05d0235067e28e8535234a17aa0cec51d1c39046e304811b017e3fdc2468129871233cc58c411b8c1218843cb86ef02363f546798923071213846588a5c81e7036c697405d801e4acc02e40eb8c7605ca02ec00f23e2003c02e80d70192244413980eb096e4caa075c60901ae187c3cb876501e61232064c1bb025206140ba863b1a0101f63b9869480bb1824007807d16c60174689407d801e01f406b80c9074e405410181e32679032606b83a7202a080c64981e3218e3f9203ec6090c3e1e5c3ba86ef0eca03245c3851d1a7e342c1c481e325c2033403e40c9801e035c5cb8609164a465467981e30712137c970819c80bb45041c48e9f0eca34fc8fc9132801f017448280eb001e130c02e8bcd13ba0e241e28cff019103ae00784bb17ea017602e88a301d6003c261805d033e1e2c56c419f898612ec49e8acb09c21d3456d40eb801e017425d84c3098203ac10a9149033d085656e8cff159d03ae007920b00ba130c0758c83017e27741c482130f162b42109d089148d03ae25d84c3098203ac0cfc675159506567fb8cb1017e0e2484440eb95e62b7456783c513ba46ac57a40ab83c6424202ec00f00ba02ac0ca9149033e4c44075419f8c1218843cb86ef0746121463f80b908ea0c5c156419581560174007932d05f619d48a480eb81d639740f1831c81d7220c25b888081570174055860901d618843cb87650e0206542388485071234fc32f419580ba18240078213032a0c7c1138214832b003c02e8213033e182416686210f2e1d940ca81e31a1623f20cacff50bfe0e740ca419f8c1218843cb86ef0c3a067c25b82ad10a2089c46342ad992e1d3405f8fd51109084e075805d0156003c90582fb0cea084c10ad0cb11ad084e30486210f2e1c0400b821481d7017445a805d015621a4304917f10fe482c4278cf30712) (ReplayFast.packedGroup 6 0xf2c12a40d381a6013470c8da502dd084e2c0912300da129a105c0e1009a01b407091dd029a179417981f3065e082c25380230796084c387420ba3ba053419781f301c2082c109c4231b4a11ba105c3890bca08143d2834704a908165ab8ea5239249846f3915f098644a2070c0e1029a081402f40e1829a017c0f9832d065e082c20491dd001e053431d82f304160cbc0e080e101a607cc1a3806d094e008c109867902020f3419d82db051d084e1a3820d1d4a3d32105c0e100be162c03691dd029a017c2c4800f05e60ecc196832f068e3a942c5820d0bca038431d863d0416084c2ee8085059b433421a42138bae403c8cb420d93ba071a105c5d1042507ce0f9839d04160534196805f03e60cbc070808523310816196832f0d4907ce0f98d05029a017c2bb82f3009a034c8c6822b25e907ce105814d00be15dc17980e1249608ac057405f83e60e7402f41f380be053431d905d059a082c02f814d065a0bcc2be91dd269e02be070912e80bf47741a381f300be2c54102405f80be08340a682f303e618ec8ee80af01cf328c24340af8b76003c1a3852a80bf039c02f82f903e60bf42f991dd029a0cb43db91b507120d1c31d80db05e24d241f684a1015e103c291904704c23ea427282f5080e0f9c43c8d8d1b1d148e28b84e5889a101a057c0af11f1103e69f8de711fd0fb65ab8b3723920c261da84b91e210bf617c814d0c76329a17cc1f3059b47741a382fc83e70b340f9814c859b053402f84ed23ba0b3407382f181b64822166c0e7001e3a941a382f101b634ec25089088417165424542058b76103a02fc14d00be07ce10581fb05e64bea02fc05f01cf467417c405f81ce148c0a691dd068e0cb419780db01c2070469d85bb00da0fb48c482cd061246d402f8da50846139417a81f322e212c410288dc80bf07048c480b509ee09546f4842b00bd0c261a3846506110fb61f691c881cf148c8ee814d068e18ec0738679001e16ec295cea50991148e0a6863b0c22148c8ee814d068e0cbc06d81c71a763bfc0e083470ebe3a9459b91c9235e03c4794824309c6472c55f452385e20532184c3cf06110bc6178863723de0384069905089e33ca4744810d1c9513b6321861089cb3d0c7a483dd1b9d133628d854d198214da265cb4b171e0cdc57e436f86de306a264c58f1ed1129e1188248894338fc77f41998332065c5c6449d980a126e26f8c1880bf39cc7478dcb1ca2017c709446f801e2642231c8f3033622f2207c2ad1e05101e3b28785117e21e47bc890687df190c90240af91ae02bc47d42fd8b76003c75292a31e05095612a82f59e8a37241ee8f3c85b7042c8e4414d829a0bd469b85ff05b6461417e433b868e070458a91890599084e19d8dc8829b07ec10587170425017e014814d0eb6017a1f6c1c11a7603c21f4d2a31e5d0f6608b8e88878b192c3c381bd261a061c0c7918102ed0eb627b83ac876f2ee40c843ad86d23c9a1cac4df1841042e6df8e890216392a1b7cc0709d22fc21b4cc25181e13a45fc426b855a09ac501435b9c8a3bf41818ec280670534019433b9e8a0f8c79b432186ee3eda184c32106120f641f18f3a86433cd46e183dd1e650c7e095803c861337141ea8dc685cf095417342dda60a331a16ac2d51b5d09667d981c784b2071a109c2dd042509664608258860f3b140878e3a85ef19646e842e79e223ef46dd42d59d7e0f7476142d39d3637d41368eb6859b4bf442842b7976a41f45de42ad9bba2f3a14fc5bd0aae0f542b242739e4636fc1f18f0a84b3096425f84b111bd096647984b917c1095612a8db907b636da12ac3df1f75089e7b68ef50b923d9a109cbd505ed081646c886d112e229429085a9064102be057887111ee22a47a792908403237c5f08199130d07d60748afa83e7236c46584b111dd065630d80fb09e1051663091d51a81047e1d3915a808f40541d385a11bf6454c0238d610402021208dc4c3096e235a03ec06b08ba01f2079cbc5098623f2064c7650eea34fc8ba91b281630e7408f40af91f61cac47b406599a641448ef402da42221aa00bcc4b23060db42228d5c802b095470f400f802e2c34016800f23e2005c00a8b0480bb4d2c7fb4015802e005464189dd017e0e241094015802e005402e87970eca4cd468540159e7e005c00a800f00ca188467987970f2a0e243b28cb1033e253c1658a4680fb31ac20385a50afa4c2a00ac015001e046c00a8017001e01f41d380af016232c44a084e115d101f600a80170c4a1e5c377800f074e01f405381e3019228fc4a08deb09c202fc6498ae88193138c26f891f127e48946f540a7a02a31dc06780d918c101f61d380d7202a324c0f1807d09be28fc8628aaa80fb28f48628aa8802b005400b800f00fa005c007801501b64684524931d0a3a404c50581e305f101f695e80db192e3dca00ac017001e032400a8017001e18943cb8795040a029c0a481031fb6035c03e40a78992137c89a92511f1d01f638086ef01e629044e98aad219237940f580a700fa032a079c7650cda34fc80e8a3c802b005c0078015019302bc058931d147e2504270819515d102c625e84df09c602bc49f874d25ed02be8bb8fdb1ee5005613386250f2e1e543b286ef0eea02bc98e81450a3a404c69f8c51002a07a40f883890fde25044ee85e909c2))) (q (q (ReplayFast.packedGroup 6 0x3bbc04c834505773bbc1a482ff1dfe0a5c15d86e50e0e0d042e28f2a867b0d14112c22d1d8a186426a854906920bfc77f92a90a7608940c282bd04be1b34736833d1db50ab627b85bb055a0adc797448980da100424446b18d6233ea1e0cd9b078249d2145c28b215502f617080bc8db31ac442a45738bbe0c749878c56873711cc6588d91073647542b946d788c2380a358c4711806339a354d0d919851a9630c84d5045a177c32d8f7d004a16c424346978c7218f41b345af830616ba024c0dd0092122a34ac4730c62300c33241fb83da07ea336c6150cad129e0c284a68ccf163431446658bbe47441d480dd0919197e2be822d0c3201a41d291e9049217fc88945b185c202cc2d8465b9b22195e2ff91e882a307b40a845fd940607b453a40a98bfa02a2327c65920d610d22fec7830e550bce1798c388bdf15f48e645b1845a43e22cac04b042d11f627184df096625fa05ec47d017915d60408d608a9b06dc91d43a181020e848f1453b832205fc95444d585be08a48f4442fa53244ba144c289207a091220ecff51a06325a03ec05f0f160e747fa8c9723c601f439a43c5827e1ac21acc18b1e010cee17b842e8353003c043c05f026e0cac04390f30b4a0d640de81a90cea0cea1acc4d50f2e14ec1e283890eca34fc09b80870b4a020c1958ffb083a05e409990c306b24b2c0f18cf4883b02fc20e453b826e021c26a87970eca331405f83c5071234fc20ec5a501062a6c5dd856c878b04dc811808682173a246df810b1f4a3832043c137035e021a15ac4292635021e043864b026e05cc195819903520ad419dd30d00da072a15ac087026e18d41e24087810e13541c487970eca34fc19d408793ba021a0d4c0dd2321021e0438137065606a4324841c835304dc19584d50f2e1d9415a81a923220cec6858d3f03c60e242458d610bfe4d6a19dc657153506a626a87970eca3cfc09b80bf01ae0cec3338d3f071232c40d442b589aa1e5c3b282b5228616c215ac4d50f2e1dd409b80bf01ae0cec3278db1153214ec2ba41a98c9e17f46d891b6810f04dc19582b51e8e02fc79f833b0c3e1e5c3b280870cce16743248d3f1f2a4202043cf3f056a0cec30f87970eca02fc3338d3f071204dc0d4919503c6328495f80dd01a21704130854d010e4cbc94b86008a9b12146b78f7c835304dc19585c5035219243c782c320cd06a609b832b066a0ad479f833b0c3e196c1a481a9017e3d1a0d4cd431e7e0cec30f87970eca06a42ca42b5826e0cac06b8f46835300ec28d8ae10f3a19a436787970cce06a42d48cf1189e2ce493d86650a9a0a4c05092eb056a1bac39341a98f2a1be43cb86ef0352396c32f8a450bde29fa32dc7950df21e5c32d888b148629f49578a528cb71c043778e5b0cb62792333ca9b1cb640044f346658eea396c13491831535197e3ba8e5b153621f444692911115135631286210c12135231fc5ed0c7d16566858a9b1932165232dd0d3231e487a2fec5fd151d193e3278a4689ab2bf425e84b315b21e2c57344319e82152c7664407816e0b8a1b9d11921a5085628d9034826f003c02f8136833311741ce850f090a123428b84d5208e10c209bc215026e18240cc4137842a04dc32d851d19e60e2431087970dde17a43c882c90333066457e4215826e08542d28329080e11e44a78dd70c12335492e42158cb604dc1b98c9913b613843048db1142a0854679465b826e41e46798389196211e21b9c91d22fe2532064c5a7019104de32d85a513622d6c89d832906e6101c86181371815196e54d8c9913b624743048dad09c202fc7fb8a148caf3264516464f9932276a0a8c1511a15189e6d88af28c23013c199433b8676326453c45fd9932287a098c57d026117ce1618577026117be9578a54851f18f4147452d80424c4a117c52d045d177e23a91848b071bf42c1444b868e08b42e280878896021a2dec05f0ea916d61a488ec80f3011403c45b3846e4b1a273c4e71d2916c669f8de7186916be0be90548b2b279c6d58a288b27345c671457f865636622bacbf716ba489c54f45738c024c0c2434571a16a2eaa2aecbf5096e2f322abc8550a45153e2a784bb096e23422a7d0f111c1151e234921a843b17ec10e848a8a772a6c4e3929114ad14ce1168572827b04f425984bd175d04f609e8bbc8a570374539422f85be08ba291cc831b2611c46fe8e8d01c513960c881250625133627b8f271e223c7c6dd83dd056d129e0c6905488f706bc91d43c586560f12237c2bd20cd04ee325813b0a25118e38d8792881f07146868d668813191c6cc44078c9636621d9c37b0765078630081e11ef90fb619d8a0c876707544f04047991e011a19dc33b098212cc436433b90de12ec502432d931633ba17ed0f90c32479a17cc3b5119d0bd6114935685e73a745e842f19b1218fa0fdc3b50999017e193805e815f009423d80b30951017e02f82d91a0a02bc11491e90bde07ec9ab42db8a323192147c63b0bba08ec6364213830e063c26c420b8f1623aa102c1a1032e26720f9c00f1d490666271894c82df06640a681a11339053645e819912e903862ce845f1b4d02be5ea8397015d034e231886080bf47c468280e1073a017c3a082f1029a18f431d805f03e60bcc070804d0426082c196832f0c6e47742f28389068e0814069802308c2) (ReplayFast.packedGroup 6 0x12bc8124107992e00f2020c1070a0601040818505007a01f483b41078a0614ec75f8059008202cc73d8103038205f40c18181069239647638ebb00e2041c83b879b04ce072475c41078a763afc0598e7b0206140c0bf8e3b03063b1c24c817d1cb201c40c08ebb038210ec02c8041089a34246d782d50136041c711904705060cfc75c8251052e3b2c83a85c320e20ef2281c041016639ec0b58e230a0638ec0848ec48a7701040598e7b0206141401e83f500be01e4246452f883a00f2282c0b31cf60c1e0bf83068083140c0208307860e36ba020c0411d7a040c02188228a0702cc22bc17f1cf510d62008ec888330f9c76240419bea0254081804107a60f541f18ebf1b5e3b24120806d04863a6c00e8eb904de41bc82586851d961bac14c9268808337d40208daf006a02cc73d829d1ea63594339908709c6407a020cdf5086a00740208e9b1d9200d420c82431d7241bc34086870e461a7422b8ecb20964bac75f44359bea040c0368ec908330fec76286a31d7d0a7621e810183063b1a059c5030166388c0898ec48167040c21a8daf007e01b41ce80b3020627740c58419020102ee24289dd053a02ea277c49709dd140e762810d1c75140634784c488f719dc68a446f87e63b22225c4391d8111260c38e58888f0f941ef8ebd1d92376475f44378312396221ac1171d8909ae04185a504d509c61388d0f0dbd102e0bc824f18a90fa616586251a362ecc85343cd879a14142808ee4879b41642818cce8733434c376909b05960cc443592cb049e0a9c19290990266064c4f8420f8732083c4b143ad8b4617dc2f685f50bf218dc75389d7041215042dd83ad079a009c21382910486072a1e6c5f90bda11bc1a3844b216d0ede869852921890eb62a286350c010e9675281a924c10dbe3068b12840b0814727436180be2a6a1aec3d3079d0d1600d8c7c847f0d141218239047e3acc764873f1e610d166e0854b1b7e08ec6d741ad83720cac0c78787035a0d821a0c02523aa3ab219ec58f1c550c662bd83ca862316141ae430d9cb61ca217ec4930932395a0b6c16d06650be602c8075088241d215dc295202102360d48619035232d42bb808d073a0ea41cb914b200a3f6c8ef86370ade365c01e8ed2811b15dc24285f70bfe11cc8028d5501190ade75d8db31df2381487d8f0283a3074402f8216855b0d1c01340c988c2191c2ce80c90bb909ce378870282f7035c07581bb02f509ae22e8da684b315541e7423388721c82109d0430d6612642239257205108166d08e3c840312e459b409382fe3652028c6a50222230430e80511d8a024c1008f2881273ca417f803d048609047058eef1d620a54049420184b20a747628485236a080478884f7099a3c9c2e892e906dd05364688903076a2382088c051022205340e383ad053a0806253821306250536028861509aa185432d86650299056e0c78312829b37f407191d5063104460a681c702210536336848680070adc001405180a208a404c8665118248f2088cff7075901460288feb013208b411481c7079e3c4433281c703823a140a68201040a0be42da4051822208b412c916f08ca08a4116823b046e4b2c028815b0b4a10dc022912e82b7096430a83a9090608cc0714051846e08f4114815b0aea01420adc22907524bea088c22d04b245bc0ad82291efa11cc1d4822d0b1e18542ff9289047a0444156415b845219940ad423385c23f320adc22904be08b42c78615047608f487a83cd0a5e16ec30091d507523e24022826b022311946e840998ae601a2028c0511ac1024e686901080d3024c03480988217423c1774069812600cc717810b00d21072085c033012608b4717810b1bfa153411d839d0815042e243848d0be211dc1d284d5255500ce049803300d2042c1e1822d23aa0bf2085c0930066042c11c80988217042c1a283b68217024c019810b00d208a47be8111061a0c44300842f1f9504461148069085e06440bf928500d208a47be8235047a37f40c1817d09b20aec8228d1f0679042e03492fb04520a742434033812600cc30c822d0bde15f426a82bd0492197c10b4033812600cc04cc29d1fe9000e6de8e871d8e3cbc7898097000500ce0888099046608ec11482bd012641141398345057a403c1e98349068200cc2538e890216056c7064033816a3c047448dbf1dbe3acc7068e6f012e00ca1a0cdfd058605f40c1817f0b5e0cf62e183d108420d02088c345013208ec049833d1fee13dc7448dbf1e5a38ac0888de8867b05fc940429d8be2195a04cc345013109fe2dd84f706d20fa2139c0dd085d02660c88bb9012609cc6398191053a0cfc23d817d0306170c90e8dfd07a20cf4126809904fe40bc1a0cf151e5a392c9478fdf09322cd204cc27308f606446398267243a37f41e886e703060e747858f011de236fc78a8f2d1c1a00d404c8297088e1cda19ec191250a08dc15dc07921250a761398c73250a0644243904708f605f40c18dfd205e0e7421a427382fe0642049c3450126192c7f782ff0e5a0aec0c882c30a2606240c692a9062649ac078858f208a3a246df8e6f04e63c047258edf012e02b414e42bb836e024a139c3cf0b863c542248f30844b46d413940939fde0cf41a281c7007a382c1128fb30b8e0b0c777809305750cf67f781c71b760cf47d985c70586)) (q (ReplayFast.packedGroup 6 0xa47618ec5000a0ffc24c8e3b092e2ebc27a84ac8137000475f807b1d8211040148ec3085637d403780591d8a0f4c1ef8daf1d9212642578fb51c76125c224407b8052108c7614029800200a475f8ec507b607241ce8bae80533afc76283db0876001427c8041091e13143a7870b0d661d149168ec1084e37d404a845480030134762800506ee00a46d783f500da048c71d845900023b0c0aa8899175d00060148daf07ea0ddc026806d02460034002807b1bea3ed473d800101b634247cd837908521844284402980f637d40148377009a0104684805b01363b0c1808fa30c2e120c62b846304ce16f412482d30aa60774012409b80f637d40208ec507ce0a6c33d869d0cee1a34047800509f2115421e8ec703123964626829d1cf501ee762804108563b0c0568daf01360f9c1e2807a815b10ac7618377009a00a476280051a120fd40368fb502463a2c09484831c760f2c0aa905123be179203dc42b1d863b1400284f901360f9c01a406180820f4c1fa8daf01360482014c37708de02e405b8d090ab23b22006c04100523af40308ec3001a37d40b58e7b000a13e40a4809f034a1b0434e81711a12321c76283e108aa10fc2e08eca80c300a475e800d1bea05ac73d8005029213e4020807b1b5e00bc04b81a50d7a428c03083e51d8901ee0068df502ca39640b8804502920014762807b07f201b40918e3b015a13e46848425085a3b042848ec709a6125422184ea80f73b140148ebd001a37d40b28e5902e201140028d091d7e0f5c212845d085a3b04036850902463b1c26d84ad09261d2a014c00d1bea10ac76180291d7e10ec0068df502d639ec00284f90082052404f8ec50a220f6c0768502805300346fa804500520ae46d74029801a37d40b58e7b000a13e402081491d86027c0d286bd214600a468a4035884e112c22a402988323b0a006c149017636bc0d88e7b00523b0c20c800c80530a6472c8167036239ec05d8daf006a3af40028ec5029200a40478d09085201ec28486831d8e1a342094299836239ec05d8daf0052023c002814909f201043c08c4c836306c400240bb806a3af400280bb1cf606ec21a40bb85323b0c00280351d7a02ec762814909f2010416a8ebf07b610ec0768e3b024610d2076c1a5092e03b435c42d5809a0ae214cc0351d7a035c25740bb812a02447618e7b037612ba01ac005006a025404780911d8636bc73d845d1f6900d6762838902920b5471d80351b5e048c05d4035806a01041f2829885ab0b5424a8ec7006a052400284f9008201ec341868d034a0c1e0c18e7a85ab00d40a48ce50292001427c80411f621a3467081a51cb2058473d42998536023c18d40ed8d66410c1dc801301d90486213877d1d81003604f804100521e8a002c0bf00820c1c7618ec507ee001475f81211c76055414c8daf01360b541bb83fb118a036c06b812f14d625ec0c98459098a1d3c34790430cee338414d800d0d6e057a22cc48f07910fee1838ec30a0a3b1216ac2991b5e0c1c7618ec507ee001475f81211c76055475e85050082310433d869d0cee1a3c2628233091e131a14cc3071d863b141fb80051d7e048471d815500aa3ed473d809f0a0e207476485df0486412c75c8ecb08b610fc14c866082ab01541f083e71d7a3b246d78241048637647da8e9b1d723b2c73d80a1087e0a642e4850702aa37d4213845900ea3b02090c3f71d8a0c1c761812107c20f9c75e8ec91b5e120c091848882433b141838ec307ee001475f818d1d8e13ec02088c502460b546d781210cb10b567608ec718be2ec40c2923282433b141838ec307ce001475f83f70082123c2518ec709f6231426281210d1e11ec73d40059d8a0c1c76183fb05aa123c76283071d860f6c1fb8e3b000a36bc7da8e7b0a0e2ef2002c041000a13bc7d88e7b19c205f472c43fb8a0a0b542478ec5060e3b0c1ed83f70082231426281230d1e00146d742d59d8a0c1c76183db05aa0fde76283071d860fdc3c5839d1d7a0fec75f81c90a750fee02083fb1b5e310433d869d0a0a08cc76092490aaa3b2c21f87208a770e7475e83f707a63b141838ec30082150475f83fb1b5e310429d86768a830e7475e83d31d8a0c1c76180410f121cc429dc68f098a141628384fb020239ea1fbc3f7060e4a4a281c18d1c750fde3c5874d07ed131e32c8ec087ef010427b8de91d8d0c1e1838ebf077a0e747d184650aee3b221dec5df090a11c41fb8ec8871f0da40d4849c860f3b1402083071cf60ef475e83d706d638dc763818f031206341898e591c7602b424b80ed0d3e1a9c34586a1071e06a426343bd860e39ec762804108463b041b883bd093236bc1ef80b39c6e02ca24cc123095d100e1ef8402877b108c7608441085637dc6fa83071cf601647628e3b092e0ef4764844907be10046d744499cf638ec020812f0482090c74d8eb920de1a0433e90530fc233842248eba877b125c1b880411c6e48b476387311f6206246708e58860f3b14020830708560e742118df51d820ef47da81211b5e38ec1ef84970807337414d43bd9d8a01042578daf07be2342183cec500823af40c1817d02fe3b1c72c8e3b092a3b446b642d5975e072624b84931c7602ce0c68ec6808302cc73d830700823b0c08181c91c4648242018ec88507038c128c0b9090907260208ec30206) (q (ReplayFast.packedGroup 6 0x86c0318b2a813741bc0a0815e812f191426540358b0e00d204ac1f517c102460258282811f2f2c1da8bf2810b017c19940619dfe3be41ef8db280a7182c5fc40418bbe48d201cd2c521e900d658f83a7043900c616190f6805f011c1d385a101b2177c101808522a500ae1e98c8708c22774344892b0cb200f414f40298662020c205886a8027008c00e821680230fcc8da400d89ce158c8b140078c0a0dba002cea51cfd00060008005017611bc75e4001816600141e4838100010016003800508ad00060008486800f3afc71d9283012a3b0475f80070d3e1ce4721800d1d8e134c72c800502fa39ea006c005060d001e71d80011c4601046d44005800a3af40158001001a38ec003801300223b0c75f802907b63b12014c0951d820dc483880111d8600a4971401386ee320c1e440078022001c76184ff013e000471180410d7a06c40d2400d8022001c76184ff013e00047118041001a414c35e902c801b000471180a5000a3af401580070082483c814848f20d63afa002c011002637d40038ec309fe02547608443008200146d780b70712027c22a87470d1a00340d2402b800e004476184ff013e025476084430002388c1e9802b1d7a00e41b68742805700ac75f8011002637d40038ec309fe0182015c3d3012a3b041b8800700223b0c27f809f088611543a2802920e24b8a014c02f000d00460ae8ec50022001c02084fd00520694048815480531aec843842b0002026c71140118002388c0ab8154800f064c04a8ec10002388c7638ec5000e110421c84451d7e3b0c7658029002236bc01592730ce2410c05d8ebd07e22adc1bb8e3b08b2483a008c1931d8e0254760800708823afc21c8ec300020fe400880310946041a018c0011c46064c0208e3b0256029401e8f6f1be900a6762800107a6111c6d78ec904b2412c251801d025601b2008c0ed095d001e7628ec7032600c47658007088e36bc0088ec3002604046fa401180623b2c7628007088e36bc7638193000202ec75e8011095d001e0188ecb02423aec7628ec70002388c0038daf0056025c93986730cee421c3468035005206246fa85071cb23b0c0a5811508563af2003c1211d76023c0038053052e04fc75c40079d8e064c0008055000e016471d8ebf02d6004c6fa81c901963af20b5c0591d7e015471d84a3000248ac1fc81079ac60f22047cec7032600040488df5031a04ac08340539d8e00c476581211d763b140008e2300a6052c21b4053812a3b0403a86f70d7241d439180410ec201ec3b384f91d723b0c93683ff02d63af201ac0011c4601040ab8013188601ec0d182671d720d242ea403182423aec7628ec70326025476080750002388c02085a7054a02ec75e80351bea00c404881570026023c0298daf095e04ac9158ebf00b20dc48398c49047e1ae403d8eb880a7014c119408f8002388c01a8df502ae024405d8ebd02423aec1528ec51d8e0254760807507a6023c6d7805307be41d475f837d156e38ea047c3d3006a37d400980011c46055c04880bb1d7a048475d82a51d8e064c04a8ec100ea010c036812b24563afc02c90fd1d92421c120808f188500d605d8ebd1d8a3b1c0c98035049236bc080821284930f9c109403582423aec1528ec5012a3b0403a80011c4600d46d780530056025c119c65524e500d605d8ebd02423aec1528ec51d8e064c00081c91d7e016401a821388563b0a01ac0951d8201d404f8507006a06aa0e4c3f5156e0c7a065c0951d820db40008e23007201041c887250d36032c0d8c14b030a39620b5c0951d820db40008e2300720e420aec001091905562158df4806b1a7401a413f84863b22090c18f1d8d0406762800107a60f841ed803d1d7a3afc076cab70255039638f87e10dc9004e0008e2302ae004a05dc0012285025604a8df50002305a04ac001012a0004711815d00250256211848c811f3a6c1378eb91d92000471180310082090c6d7808f0ee1004e04a801304823b22009cec9012a3a6c0008e230176029471d80131d8600c4020824308023ae4092826f1d8a39ec283877e812b36bc0008e231d86025401880410ee102ee76180950002388c01880410775004e7618ebd002602de1f08ec480273b0c75e80410002388c80f86810d32025466d8013249d02ce0008c828137378c6fa407b813a33aa017c4931d8900a60008e230082060c0c48e7b1cb2052c0d2400d8292095a002cc41027e08ca000c005001a38ec000817f031a1442000c0291d7e0004017807b13ba0f2203dc0291d7e00045a4402f88ba0012006c00d00020942006c0291d7e000475e8ec5001a0f841de8ec2801b03940148ebf00020034684807b1cb2026c0178daf007e017c07189dd090a17c42ff806b070500be73d80011d7a3b14006800509f2010402d802f025e19dc3468c4d1bea0114807832701c5026e04d8100815b00fc093805f01c5026e03d8e591d8a001427c8041092a49bc8b6407b82fa06247638ec5092a00a475f80011d7a001427c80411cf6144403d8daf005e140433b407b87f227745d7402f805e49ca014c0011d7a3b1400284f900820f5c0148e3b092e0c8c3a790430426338421b8ec68053000475e836b1d8a0f5c020817f016639ea000cec50082000475f80291d8610ac6fa807b1d82026c6d781c90805026e04d80011d7e) (ReplayFast.packedGroup 6 0x21dc4e28293018e1cf2047c03f003e08f4107403f800e00fa021c007007e0cac02f801b083a01b201fc48d00864bea003c23900be00fc05a80b9000e19241b386370656041c1a28483095e08c48f2828e800f08e405c819103161a5c05a803f00be08d400180070c7618dc1958329020e0d14090825d090612bc0ed823123ca145c950823d211a039c0958df0800f08e405c869700be08d4003829101060482003c235063a02e411c805f046a0d9c325810b000e021c0478235025e00fc21781d70416476a097c03d025d023e090808f063a04be5db91ec800f08d411c805f017206441b3810b0c96062c01f8003000e041c1a281210906076c11892a123da04ae04781c6800f02e411c805f0432064419a83670c6602d405f800315422c4c095800701d630e465a91ee8217000c519831d010e289a05cc03f00be042c05c81af01c5042e7fa8fb481d726e45fc40e780060fb41138a2f010e289205ac05f03b2101a058c17f0b2100260048415092e1592051c59321b9023e01f841c80c3089438740038c8a18bc2c4805f00063fbc523905f00060184447808f0006191433c8a8114ea02c40518a8f01522a6a030c003011e018469986450cf23fbc82f8a8114ea040c07480ea8163017c07380b50006023c0308d330c8a19e47f78a45111e03a405880eb876a12e41ae8e531a7638b2073c00319721aac0518220816b000c322867900be29fa001c003016902c682f8bce81030a5466840038c8a18bc2c48081000619143178585186102061c4800300c23fbc040923701623f744ec40818592023c28d838900c236141754003a0be039c05a808f00c234cc32286791fde46d4040800301d6042c5f1830911e9042e7f786450cf234cc03085c701ce02d48da8081000603ac04784510216238425f84651e3d042e1da84b11e2103ae5d788d1177a03a425a8e471a7638a2001c08100061aac37f40038c8a18bc00182430102039c164808f00c218ac2f685f10216121c7da8697196e287c2c280ea8217042c322862b0be219e42588fd91a89000e04080b50b8e000c0dc86ff0102191433c8d33016a46d42e3862b0be20b9c7d5842309ae44b2001c6450cf234cc8da862b0be218bc8eb9039025e064423281850b86136411d82e70005042e04086450cf234cc05a91b50b8e18ac2f8810b0366475c0978465030a1364266410b8c8a18bc12180811a66171c2e184650df503ae60c81ed0d51020605186450c5602d47d78e2f010244840db8517095e03c443188af10f223f40a8890481cf19143178585011e3fbc582851b016a0e2432285350ec61abc33c8ae720be2b643958b0c816b1914653408f8c8a18ac2f8848501620e2404780610c8a18bc6998fef0b0a30ac05a8ce31a7e28a205ac76b0dc243fc0f68fd513a902c6322862b0bda2eb2051c0810c8a18bc0df812f048604ea040c6450cf23fbc9a4818d0101023e02f8d33153102060df86450a25018605f864501cd012e040804b090e11d423b8cc88097023c04082850c7618f431b8f9706520704901804f02fe012c08380eb089a142c2578301030202c431d863d0c6e3e5c9018dfd084202d436b863b0c6e18f49018f970096041c1048329071209f402785c1014613b4665904100c1028e0518237062604f2051c04b01c6028c09f8569045a04f2075c63b0c6e18f49018f970102023c6fe8421050a10ca047c63b0c7a18dc7cb8329038234e48bd40818c7618f431b8f97065207040be808109e64152040c0810c7618f431b8f97240603aa040c0810c7618f431b8f97065205f40e0810b0a16108c0bf81810162023c6a380b10652013c18084af074e0c4c09e83290b8213b4027806180c22c5459b8b5702ba481a030c061056d05768e48201162904fe0ae80171dce04fa0aecc3f18724a8c1768c32811f0ca40278301095e40f42d98287057e48bc1d385c1027a08b47d98f1d1cde3c549478e4b1e5a3f7c00b808f0e3904f62f283a500c1042e70180818c7618f431b8f970652060c0e08081021610ac287410b8c7618f431b8f972406041a075c48d083e041a023c05f153d005e0858017007619d42a7403ba28206ec0bd80eb01ae10ac0ba818918f100be0f182fa802f00bc09e810b008e181c25b8017136233cc1c4897d091a01f4052401789c2302c27086070c421e5c3ba8765096e12ec6798d0b0076005c12788e9026e181c6798389091a036431087970eca342c0f184850bf617dc2f88795033e0b1c893822903c1011e09e898909c22f62017c13d24ca00bc02f8046827b1d342ae874d027a153c7fb8cb1260202fc1c49089212a33ca09ec74d19620e9c5e284b717d5042e09e810b097a12cc23e874d175d042e09e912d0c3a18c47fb8cb1017e0e243a681c70ae2036c5478db11ee642240ae831d0736078c301810a82bb44745e24157a1a62d2a09ecd7d22ee04f20aac05f151d052e8628b4a8283342c54d413f9cf23d8c7b58f5b1ab640c48f9412b85921d247ea4121808a14ba088ce5b0e2a1e148d140918c2a1874926916f0b0a0444319862a808f0e9c0238091063904563048c58820f0a0c24640978c86025a029c60500a502261bf80890e5d02ce41080b2820316ec26440ed8c661b62065c633075902ee2b98bc4816f148c04c40b3813e069a052c39d08ba0664807877880c7))))) (q (q (q (ReplayFast.packedGroup 6 0x22404984e3105e3fdc05f808f07de1fa205bc05f0fd1022605b8809011202dc40b805f0fca02e43ea807100e6418c0478fd70e0202fc0f18715165502e605b8089102e01c403a806f00e6017c3f2880920c63f5c38281e303da0dd4369883518b621048428cad107902de04480b701f6185405c80dd00ea01cc07e83351db2411418a81dd04bd03f603880751cd2061c03a8efa81f7202c06e80b910360d1c156807100ea01bc03987d90fee0cdc0e18e711c221c140b483750da6316c42186411a4220e4628883e81ab1f7c0388073011e3f5c0f680bf03c6405440740b981ba03ec05c818910361f6440580fd01aa1c5438090630fd2314c19787a681ab20bc03780731fd6210c1578c5b22d61b6c3da909b01aa040683187e881fb202c40d83470fee0cdc0388e6681f702e40c480fc817302e403981211db902e6090810101ba01c4037807301f605a40b28163017204ac097810b10361f644058ff90fd2418c7eb870503da0dd441c8c5b1936210a097c0731cfa109477184ff105d04ae0c3810082430374130410b9036202c19b87f682030374130807100e6399409a84251cc220bc27d8e6281fb01cc0388e5e81f701bc0398df881a70cc406940dd81060cc453980bf01be202c04787e881a705dc0c190548197017c3ef40b78c8602dc900808b80ea01bc039808318e2022c63d40b9997606140398c9d0cfe062469640b78c8601d40378073016e32ec1308c711a4e05f421281890a2902de044805f016e190c0cc40b78fd202dc3ec90b101721fe406586d506ea1e3438c80d30b3a201a069c643055e19bc0c992b70a2d032e037807320c2200c62d85b7100d02de3218173016e190c64189dd02da05c40b385170846219205bc0b70fb202e406587ff09721fea065c0b909da1fec3ff807100de20ec1e783b51c2a05a473a40b980e201bc0399063011e3f5c38280bf03da0dd480d80b918b6161440740b98b12161441940b780de01cc3d787ab0f5a418c382837520c2316c3d885b70f65024e8368cba811f31d4831408980062112027c4e30f7900760d4801d199a3264547804f0712137c6588a88809f06a464c8d431532137c34a8a88803b007464c805f1269007664c84e302a9001e0818007003a013c04981cb011e02242bb85810586361c19f832b068a16541188244811f072c2bb858b0586192404792851f2602da047c1cb011316741ab404f803a001c2bb8581058619240818c69197e0644195804f068a1654122903b01e1013e0c58d7a803b001c11e80010b16040c01e824100060b0c200806d003a41a48cb892b041a17447058eb11e223bbc2078f2a800f0b0c08180071a3e46c2003c04f0206001a027c04f05ba0b0c126824b039608ac0448c8b0abe156c047819102fe36548e286d0811f062c0c080f081131a5c0c09284809f0b0c044804f1b0d02260c082c318d2013e2e285da80934d241ae8e528087055c5474041a292277410880411d420122020c2110b4a2774020842708463112020c04109ea2774215878b08e214440bf80428083008415685a5009e10cc284800f0b4a10cc4ee847106f2459482d86330b4a1e2c010847100820d1c75281010c2e075408540498042013c1568fa6808712b419084a8805b013c3c58fdb005a11c4024806d004e0084021800f12120d1c7528eff1b66128408b817f0009010e01681af12a1009e3c5802108e2184c00184a5008618cc2fc8347069a0224013404393ba320c2388613094a0ddc068804f005a01240128f1b178100b6238818519060374068816502c200b430989dd095638841bb808f004a3c6c31c810a805b320c06f80d101ba3f6c3c5802108e2010c30b905100da072c8f782e303a600b2021c9dd0086320c0b0816501ba3f6c0c2878b1c4245242c784f111a201b405c8ca91f463b5205cc04f095a1c3c23285a50a11010e15f8c830b3e05940278291051a010c0108187017219040f180df0266003c12780d281734c8c7cb40438c920b0402140afa20a0a42021c17d06c500161a3800480431e2c057802100ca03ec06580b90c3611c40218d4103aa0ecc1c38bd6815f008402f8556808733dc0e5402181f6081c05c80211906010c4ee402181f611c488a80af01fa00840e58241046a0ff207ec5f50c3647ac674830f039609042b540af878e47ac0c7847101f6445430d848703f202ba07dc0fd00cb03ec238878b13ba121c1d4806481fb1e2c6418d9301fa2774032c0b90c3611c42558d3d06ee0f2c021818f23d5010e2388d4100ca4afc02140fd8172186c23880fd13ba013403681cb06f600940ef886b00be039a085c1df2445032e1cf8d93017211c4065911f1a82149c296814481cf010c07140d396be3f5c55040b985be0b84238804080870e7402140b582de034a047c04f1f15010e021805f0b62148a021c01f004249d201fceeb1df20d2c74040078472192411e803f000e47d40214007800e00fc324804383020d7a003c4af007e08d4003923906560d542428c731f82123201fc23d0c9208d400383670bb617cc2e24007800e08ac01f4007808608e411a8f7506ca023c01f801b000e02d40438003017212341ce8c83178a046c7d940b5811e00fc00d823d1eea001c11c805f046a000c1a480b9192e00f405a833c8173347c03640b59be638347788edf19f2) (ReplayFast.packedGroup 6 0x364c07340658c1607ea024c0290e262caa013c027176a01243c58bd8809301246078027176a1634247807509ee0194578860f0b06301402f8a890c5a451c2f88c070a36121c7948f2d017e12443a840758092303c0138bb50b06301402f8a8900ca2bc48038c0700ea3f1c80d85f1017e12147ea83890de61b146f340758092303c013858d176901960248c0f004e49345da404980ea012450a806519323012032c027176a0e8c81280651cba2bc40138bb505de1b843d086210c0a49f42998c0680cb009c0558bb4809301246028027073e2ed2024c027176a0124135807c809330045fe8049170a078c89692cb054e0afc1e68c0c80932ff40f18027176a021c15e813116863b84603402780ca303c0138c050b0a3a643a08fbf17b2303460091470152301a013c065181e451c0138065181e012457891b91802017c544808b071245040474027980e0194607805f01260224794807717b21edc0139130811f138c4c9407787a6123c1da8f1100222dfa032c0930c4a1e5c3b2808f00ee303404d8a15057e01946038577045a3a9c60582471aee301204dc077181a017c5448c99180a14fc2db913080cb013c04782ff00be2a2404986250f3a1b3c3cb86ef009220a404d89931fa601941018bd9180a0ed410a808b24b20a8c1c6838b039a133a04dc077181a012404782ff00be2a2429f8c05230e022a03bc0930c4a1e743348077170a302c0538c0725ca026c50a40a7811e024c312879d0cd201dc5c280a7180a3a9c7f992d91429029e027854900be2a2404986250f2e1bbc024808f045a00040e682ff04461b2460587750eca20a46858e5b0116206428e81e303e228541c48653019a3f4c4c9409b8092080c04985c70c3a0f4c7d9408f80be2a2430e804915e2023c72e8c0503c6029a03bc0490126017c54486250f2e1bbc3ba807703721ea4606809b03c62d0c86980bf016e30140f68cc5142902de86a8525142a301c9488c0a8137017c0658a8880ef18943cb86ef00be2a24065805f1512078c0538c0503da2854691912c8093017c544809311d2012460780771326031c31287970dde434c5a1407780ee2e140248c0f00be2a2404d81e3016e301464c89ed1429026e0248c0f00be2a2404980b880ef0124607805f11d22a24049809b180244b403b81e3017318946f590a70f2e02fc2f38765091a0e2429c83a7180901de04980b7180a32643128a150f421b8c03b409b80be2a240248c0f11d2024c92e86230f2e1e8435a86ef0dc602e44c98d11032e031c7e991ff215a0d4484f829706861c2481b9087013502e60248c0f00be024c92e86230f2e1bbc54480b9180a02dc0f180cba18a2d0a05cc049181e024c92e86230f2e017c5448e5b142a0fa45a140b78756047c63b40498172012460080b717b2017c4748d33000e301c60680a98152302a05ccb8500be02dc5ec88e9009230040488af11ae22d0a024c0b709da46e45ec8c07076a23a40498af101d2012205bc7b711d2184c6008003170a06847f68c0d08a2333c1578a15005a44b2049c093180a02dc47484c3097e12e46078c0106222f6205bc093180a02dc60785851d323efc5ec84b1180102de0498c05096e2f6418e8d9303fa0a2a049c09311d2130c25f84b9181e30043db8bd8812702dc0498af0816f02dc60791b90c2a45bc600862b096218cc3588bd8816f12dc0328bd881270bfc047805f1512451c603851b0126379c1c48485091a119c05f910a8127301c3b1876b0dc216b2044ca8905fe023c50a81ed21ba1bcc3628cc30111023e0d48c0e81172bc40458c0f193228540108bd90ef6302a045c3d3199646e431d864101da30046068bd908a212c478f8f09225a10ac7ec80d71f0e05e2044d147180d01d602f8a8880e734ac1df826d1d4501c60c0903880df02fc014404f809e022441f8c510eee1e6438686251a7e462c00b404f907e022402787770f32189441c9149002d013e044804f0692003c037883b0b2e4aec41c406f80ea01cc2908598809f02240278621016e202c0448607011e40cc413404f817201bc027879700be1dd438080cb18a2024a027c7970e0201c440386490b3616dc5a584df100215fc027407180be0402037c0b900e20224043883900de02dc04593090f2e1c048318b4b21aa013a037c089010e1e5c06e88390eea01cc8ac883b0b4247748e386ef0dba01bc06a87ca80df01bc039827481bb022404387970dde1b7403780730fe620c43e9805f15363f54294827481ab436c3e3407181121e5c3ba80d518a201c464c836080e302e43cb870101aa03743cb80d50eca01c43ba8c510e02024e07d8a9a80e3022c03880751ebe0b6491c927903fe078c66185371076146430c860101fa3e1c734408b8116024a07ec619238a0e1401240dd8a6201c403780730f9a418c3e38f5f247249e40e88df91cbe059480740d580be1e5c06a80dd15361e5c38080fba0c6201206ec775011201cc6278597257620ea06ac70100be032e83287e2817302e43e787f900be035205cc0b90112032c310860700422032065c0cb05ca1fac04481150e06037205cc7970e02017c06e4089811202e43ec4089811203ec271882e81f7211405b91b91f7e16143fb883900de01cc1d7408981121f1205cc0b9011220ac27087c481bb1f7c83187f88173202c04487c5108a)) (q (ReplayFast.packedGroup 6 0xaac19c40b5817e147c8a185348077030c01d88788167181c2a3407d88e6324c8d08f890712475403e8534811b27ac0d480e70f2e1bbc3b2805f143e271c26f84e321a63b84013891d017e28ac31884732342324c63182db23bd00ae05280b50eca1674014800900be00ac00e8e5b0076118454d91371a7e0e2403689dd067500ae0148009011a02d43b280b30076034c06c838912561a24015817123421082059c05f011a02d44e3853101b2009c26f8b4b1dc202ca06cc76525a6034e69f9144816b1e5c07381a8814b04dc07380b5014a07b49a089eb017b1e5c3778372816b017c09b80e70f2e1dd42988a9b016a009c27080f3121502d66d2841114ae2ca44e340a580be04dc07387970dde1d9468585370bce0ba454d4095a5a634fa03fc02900b901f628c927680e3039c3cb87750e02186c0108b5309be138c01389a7144e00a42398fdb0c624a4402f826318c6034c85e8c2b152a08bc68d8de5017e04cc05e919e801f4ac40074029801e3fd42f88fe8801f017c03e8019005201c40d4800f0e9a0cb203ec5a100fa003c1ce8485192e041c2fd8d5080fb325c05f802900321e2c038807d023e470c8a78ffc80fb325c06d80290e9a003c4944071801e00a407040459296183c4c3403595420b2c5af4029801e01f4052400f8cea0e742468035073a450406f878b00321d341c784f7017e198c0138029001e3922014c0170051003e48484df0129001600780b503820012012c02516bd00a60d486250f2e1bbc8648a94804b2a846198a33178630f200cc39d003201ac24291270be217fc11480710629006602f8025073a00a400c81068053009402f8c97073a03ec07180450229009633a839d01f6009407387970e021bbc08f805f151e010c0478b4b017e078c649848b234200a42fd85ff22a601fc17a8d60804b0e7407d802500d645046588c9701b2033c89384850bbe454c8ea82290bf6403c13d8cc90489009602f802502164934070c74d1321009607d878b249a0e7433a812b0242117c84580e1025e324c253839301a2059401290550452056a097d24d0f1619d409581210b1613dc1b48f2c8257017c04c863109ee0da46a641218e9a0e742468675249a19343c584f706d203ec090812b00fe03440b880250c7e1352095c0fb249a0f0c8d085bb254605c41784121941e03ee3a685a5249a18e40cc81210b422ffc090924d004e017c2d286390332167431a839d0f160e5426f8991143a2a3c8a081ed013203ec1578b8c82431e2c00b8f29024216842d286390332047c07241218afa169431c81990b3a49341ce878b196209fa08fc4df0e9a009a08ac2cd1b4d035e1d384df023d01762b9805c81a744542de405d801e035c08a8087001201742618101113602fc6d8405d81ae01740698115010e2d4c513925b0242337c3cb832b037a02fc380817502663794617405d810e127404380d7022a01745db925b0f2e1bbc88c90d31f3e2ab202ec087022a192c85c812b0f2e1bbc02e412b810e002406b811b1e7e187a06bc12b08e61374097812b08e6035c08a830b010e4c72097c12b010e045400484bd1fee02fc00b82110c4d04ae06b8115010e00240958131026a02fc0978db1096e2b7a09ad0df031a3492098c08701ae045464180bf1b622baa097c0871f3e2baa095c087065a035e0438e2f093a444406b8c93084e06b462f4121960a269c40888fc81a7021c0698c190242021c7ff4121822a034c04382bd21e64b2c5db81e3010e431c58240d38c960ca408a8087160a0b243048ffd017e034a08ad1dd010e2a52060c6390181044625f800880df431486981e300dd00be0178398821702941d0841c81a73e3424340a5814a325a05dc05f152902ce608801d143101261f08008805f02fc02440098012451c0174009979202cc01780bb01a6009c27084df12fa2ef40418331005a190c327852b02f642c45d7806d01620022069c02f01a6190c2398da3219a45ea069cbbd09c625f4041814301a502ee5968a0300be29d41658d81017502ce085812b0b4a280c0908b6901662b640888bcf162a1da2088c63d0c6a32bc01740b3805e04542d28a0302422da415781111cb60c3438a87850cde0d3c7bc82a5087e02ca095c5a117890486001802e822b3fac5e7402f80be29d45e88115178a06a407387970eca2f3469f8389005e25f4270811f9962009a017cbc50352039c3cb8765179a34fc1c4851d00be2ff401785fc822b14c405d410b80be29d2039cd2b00e615846ff41019906046a07ec20517e210c47a8408f82962a3a03dc29700f61a3404740fb951e307450e80e984e22d2a073c0e7002e1892073c9dd0712320c05f80210c42178c2f0914901ce289c29a876b0dc2017c01082eb138d039e8a480e70c4a1e2c02f80e9032a3f6c079c47919324992074c0e9193203ca074c88f098629d2073c02101ce452407240e781d2008431284bd09824524073873310f2007447e40e9804211c431286210c0a180c5158c1b003a12f42608c2b1792240c18e9009191207541e040e7978a007450140e59832007450f40dd990603566c980e713b9013e02780e48197013c82640b9809e212a05bc04f0fc102ae02781aa8153013c32e40a7809e405a04dc04f0ca5024e0278692811f013c182408b809e43f2044c04f20e901de02790d680eb) (ReplayFast.packedGroup 6 0x2e408c401b8052002403280530072177c00d80270c6211cc7fb8cb11b4a449c60183c9019e109c21190e12586034c1a381f3015a33f4034401b82520194270805d00de11a400d805505a2014400b851d00ca01142f586ed00aa06741c4848d017e036c7ea80668037449c00f801b00a6177c30c82df21ce062c1a040859b3a005a032c0650071014e01c805300cb084406440538052002402980a9007215cc00b80990b3a11840648409008e01f404285a700ca029602f8032810b413c0424099805215cc1e780a5013216ec06a405380a6032601384e100d1014e05480390422014c01483cf014a032404c85bb0ae603562c78f60819301442d280a90b6e191c23090a1002e17642d385d31f5a03243b740d3868e07cc12a40cd85fa395424a8f5a811b028c04640c3880a1344004406180c2002203bc2cb059201da01cc07b09c601a2011c0230071005e00b8c32808b005c0224025802e009201ac017006902f600b812a8177005c48440b3802e03aa054c0171871029600b82f28137005c54e4099802e4a8a04ac01723b1024e00b8a2e811f005c50e408d802e2bea043c0171741020600b8c3e80ff005c5af407d802e2fe203dc017184901de00b8ab480e3005c587406f802e2582034c0171369019e00b893280bb005c4c34055802e252a028c0171879011e00b8a328067005c550401d8102000200bc07f0ae6005c00e9265003a039c02f8055017a2a5200bc02900ba00cc1d48067002e039c3cb86ef008e434c05f84d525f5005e00b802900ba186c2f685f10ae6017c7ec8050802f005c014805d00660e5c7ab85f1075200247ec846100da0b9a00bc02900ba186c00b86190ae62e22019c9dd0066121423980270ae6007424d403ba5963b3c15f84648067408c8a08029001200cc230892b0d1200f417b4033807600cc2b9801d144d00ce8a08573003a00cc5cb85730052002400e811b00ba039c3d086e30f2a3f3c3ce86690f2e1bbc02f8f7922a245cc337844f08a62fac152860700ce20dc54a88fd0bd2431468d81eb03ca030c08280a90762127a033c57300a9018e2398026807715cc01d40478ae601a201dc01d186100ce019806700c6017c00e80070f5223f2019c01d0076019c03f804701ce1e5c3ba805500de186411680e509be009c3188473180630bc00e8067186201fc023801d00be019c26f802708e618c40318071006603d40a3406f803a30bc00e8a2718564a44618406780fe011c03180e70f2e1bbc02f821f03c6035c047406380ce018c0134067808e385a031c047003a019c031912508d5019e023805f062d018e01d807f01ce1e5c02387010dde00741db82cb21a6018c2718153142e304c1924063803a269a023c07f1c5e011c87080670052017c2b980631a960262033c05f01b9018e004805f003a005c06a8100808f38bc00e8573219a3694932403b80fe0ca415e80e70f2e1c04023806703c600ec2d283650512093c81e84e5066a1db4031403b807601a600e80ba80cf00ec07387970dde007403190c50175018e01d8055803a2d4a023c03b0042005c010805f1a9601a201dc39f0406168c1048ef3207a4bfa015c09d00f500760148009005606a407387951f9e1e5c3ba86ef0eca0074133803b10322ff40f880471a7e0e240318021192636942f48017017e104417585e3059e019c02a8059093e1ff2031c0470352039c3cb802b0eca34fc1c4803b0dde489486940478352039c3cb86ef00562d6c86980bf0eca00ec770807d0c3230d201dc02b0352039c3cb86ef00761c0400e806f004e1e542708047016606a4073879700561c04377801d00de00844c44047804e138428e89b0807700ac00e81a901ce1e5c3ce86690f421b8c4a78331010629cc04183310dde1d942d280bf0ada078c132802322a60e2469f81e325960afc15e8b5900c62c82015c1a901ce1e5c3b2805f0282078c3ba8a9b003a147469f8389019a11e402f81a901ce1e5c3b2809515350076015803b003a011c03b805f000e21d450d87a9233501de02f8007154a21d2023c05f003a00ac04380e70f2e396c54d401d807600ac04380e70f2e1d943ca851d1a7e342c1c481e3247217cc023801d138e27ac51586052431011e01d802b0586021c07380c90f2d00ee023802b010e00ec07387970dde1d9403b90d3017e2bdc5164077807627aa023c05f138e00ee015808701ce1e5c3ba87010eca396c01d804700be2a6c0a08d3f0b5616a40f781e70fce2a64116800114ae35a459482530d920db439c809b082e0b5c09c8324808f00ac04380e70f2e396c023403b8056021c07387971cb6011c015805f010e039c3ce86690b9a172c05087971cb61dd43b283491536050451c8d7e8057017c046803b014a052401581a905fe039c64c87970f3a1e8454f87650dba1b3c33486e31ef245cc8a8866f013e0a9421f8c99003a13e452b87e70112022c03b80932152421c348869d08aa034c2dc86050a36350c66183d520ae1542069cd3f04a6407c62d40b5a0aa009a046c08d00be299a046cc99007727ec02f89c70352039c3d086e30f3a19a40158a3100760acc1a9809f0b9d00ee01581a901ce1e5c3d086e313d6023405286ef21a600ec3b280b517fa07c40f487d71462034c3ce86690eea02a406c85cb087246cc51640d9805628c42d58a2c81a7))) (q (q (ReplayFast.packedGroup 6 0x9042138eaf1e323c7c0348db9007a011c012812503020d6a012c04708823c7c79180691b7201541218eed00020a5401e80251d0602740158e4506b6125c65281871cd500ae04e8441038a0a5402c80250246062c7138efd006e02dc021804f0056204c3618e1b1ace0bb406281f6808f3c7c79180691b72090c7768001052a00f415d86cd21523ec40238e83013a0be2023c025024a049c7228e27092e03ba021d0a905f101060038f1f1e4601a46dc85891e46090c7048eed04823abc11e8001038a34346b385bb1e4900f678f803d1e1e01a402a8db91e963c1a01ec033005f451c0034025805e00f401280d123f50096012817f1d05009601780251b7100f601d8006805f001c02f802f1d06040c78f810d0226391471380051a763a2c048402f800e00bc0bf8181062608f48b7403b8b1a3c8a017c02f000208f4791402f800e060477e81831e4205fc72283031e3e042424a8e2701a2199c5734025822e3c7a00ec0070e82017c5478025003a306401d800307122e3c01e81e303da287c0178b4a807b46fc5a5403b8006308c00e8c19004a2e3c547882d228223d401d8a1f03da0c341578e5b0e2a1e147e4866f069e3de415280a90156022c3569087007a34646f18276807b146c28e85b88077009401d81f9040e44ba00ec025151e308c1d3821d007a435450f801d0a86307c0f180e8807b000c5c782af023a287a012c025000e000c5c78c23000a2f8c38c9147007a306c019819308ca00e41a985c31e1e172478b403d800e267c0028be30de6451c60d803900663a040ac8042806700148da8b7e804b001c0028be30d8a19a48a38025183600e4016c3cf1e210096003800517c6451c60d8039004a161478a80c10c5d00966118c191bce012493d8c1e8047008c0128033005200145408a9900722a7c4478045079e170c0168f5c80674b6c27680068063000c5334025800e451c01281291529009600380031532008c54f8a67004a064c0cd8a8f1d1611347c085f1090a0e24176802d8b522a6a012c51b09c62a3c00391b9004a0e247c18484804b000c53385350ed61b8c24083508047351c96d40219f02001a00fc58d000d00762c280068007000c003401b951e2be40518c14802f36cc77f806900ca3be48da8ef6802b00d4788400b9eaa3d940348dda800f15cc00a80a5000e0b94012400780fe001c00b82cb005e078c06f4007810e034c06b8029002a017c00f8007003a0144019808100c612141d3801707120524005805d00f5002e00280b300ee067428e85350ec601f423687650f0a1afc03185cf0b96011c03f82b1055216ac00d800b1651007e00a83290b4a020c33282bd015d001e003822d000a03dc05e401d8b3a01ec00a84df0062319a003c01f003a001c00fc0050131007605d87a90029001602f918b000a452401181e31906005c29e876b0dc202fc1778032800b008c06d80230052007c00e80212292017c00280d3007a00b400b847100820e2424580bf1a3214740284041807a00b404680a300ba01c201ec09300ba023a016ca8f00ba2a7a002c023009a008c010803d005a0104002403d9906462c010802313ba452400e80bb003e113400b802908e202fc01e80d9017207cc1a3858f1d523bfc30b809b00a612946d982431bb24b3201ec05d0222026c758401d8046013401180c90042008c2e3801f005207cc1a38f011d5215dc7808095007a090c11e8e05003a3ba204acdb300ce01bc77b87a51df1007e02f8023002a031c011914900520084238802d1fb6318c06e809513ba007c232409588e2318c7ed802900da00840119149005a005c0f98347012a091415380ce812b411404a8ed681bb167403680dd18ce07cc1a38f011d52175c7748245208a3b5c134804681bb037420d40df9a62014206ec0dd002d031e02f80232292005c75780c7005a037602381ed00650236547808d011d036e016801481a3391478f810f021a36e47da8e82818f0054011cc830bbe11c46c88613267e3fb401483cb0af6008c8e892bf045617042b340238c26177c0688021004611c46c8848500be02fc8a48003018e14641a3838901b6053c0e092471d21036e02186f30d8a14d460c40d18c264cfc01483191f8d008e8a384711fb200a402f8613004603e48fb407580a636da010d149004101367ed80148043017c641802113ba036c03a804d01a2186c1cb80ff0681036e6658d9b22de0fcc07640d9811e3f7454740218042009206bc4df00f503566cf8e4700d23902069c0031c5e0052067c033008e07b40288033008e09c403f40c9800e02ea063cc83069a18cc3a940b99f7e02ec05c84af1b7e3ca403483d91e2a142c28692a5060102e67918f4b1b7e014c794400987d60022056c3d5001102a62278008810b0f6c004406f87ba0022034c3df0011019e1f1800880cb0f94004405d88a2002202ac3d70011014e1f38008808b12e40044039876a002201ac4b10011009e2798026806318c4013401f837a0ad2003c05f000d006e28e81ed1bca0b2c139401580d2014c042805f09c2009c01c80150b3a10240298577006243dc15f8332802b020401c84e1004e18c400d80bb00520024032807d00be12e403f853100a200d401980c721a634c401286f30dda1bd437781f103d209e43628669213619ac38a8087103237bc0cb80151f92) (ReplayFast.packedGroup 5 0x172400d80a6802700bc00891b5089a020478880131e52090411e804a802300bc0088f09015a00b2008c02f008d002e0178019000a00440058047809202141e78f048017004401780191e1202b4005401180ee00bc00c8005008e08f400082410486020422680030022023c02680850095013604f805705fe3bac7558295057642a46868e07084e3c3421c8088808f011c009801100ea3c42023c0470092014c6da40479e12019c6dd4013810a01bc6dd400b80663c42003cbf1089a0e2417685a917e9000e0018013003e020400381b508c9001e00580030206004c00f802f004a001c0928241047a00040238eb11c8e071402683cf091e11fc0278efe809b00bc040804b8b7e096a023c025005e02042df8013003e02140178007047a00041218003024e04940058103009e00cc04882a10122390478b8e251dd60c0c21f80928017000c009801f005e02040358465004a001c0bf8127047a1942003c0071b76019c0378f091f423c42003c04900a602146da8fa11b6d000e0028003000e01548bd400780be001c001802f0026007c1e78181030605f405a800b1e964824246400b80d2002c04680828007004c00f808100be119402a80430be217b40238485090e10a40018064808f004c00f808108ca015402185ed0b4a012c032401381020174009802908c9004e0238087005e004c03083cf1e96030a009c02f00ba021c02c8047030601340bf80810b8618e431d8013081a3b5403b924900fa08d411c8c9e808f021c02e802f0102011c014846500c1011e02385f12649004e040807f00da05fc02f85730026011c2f8812d042e073c992824a80db004c02385f1264a0932009c08700ba00bc03b808100fe017c2b985c302fe060c023804d1f7206040be8013048e08c40eb85f100b218ec363806d00e601e42434013802641041e8807c80e701cc03d8f008127028406540919df2021477f407d809e01f2034c0690122014c0428dc480d3371c79d80691e8902466e4806f1e79023e74280851d0101f607e807d010603346bc400b8016023c6ea80851bbd023e029806f1eb10236274801c800f0244003408b812e001a001c00302d9021e31480068107000c59b40818e82001a03fc003058901f60018b5680f7000c92f4077a2de001a038ce8b000d01ae8dc800680cb42c400340638f6e001a02ecfbf000d0166317800680ab190c003405180062dda027c003068d013600181c0808f18b400340438c56001a020c003159100f60018b9e8077000c5cb403780062e6a015c0070cce001c2bc806b0b1a1032012c0070076001c8a380331e3e3c3c03480551b723c8c7838041047a)) (q (ReplayFast.packedGroup 4 0x1e000802f006d0006027800500160094007802f079e000c000803f239600242b9808108ca00842f88485090e12647198497000e2faa007c00b004a000c040800f23ae119402a9252801f00049a4800e80230154289400f800600bc1e7803f01e20532000c0010486020402e800d80161194012400180160094040800100ba1192000c00b004a020411d8465005e0f3c00180550a26475c05880f1002e0354000830311450026004802f000a00cc040802f186e00745fb803500723c42004c02f010230dc02a802f00c60f3c02e800d00060204289800915ca00e478880451142475c121818f007d00260318081001200e45fb400980aa010c2f88485001600940178063079e000c7408f110012040c08b84af1b6d002602a80430be2020402f8009111e3f6401189308013015402185f1090e02fc24283890006144c00580811faa1bcc36589070012016c8eb400d810200f2005c005089a000c008800f003e00ac006800b11ea0d64278400b8016113400680130006013c140400d8022007c02c800b0026022c00f844d00060032009c011003e3ca4226801100560634007801f00063a24278850711e90046005844d000615cc017808100be00441c48071236a023c009808500a6141c78a8db7048608f4775800100ae00642e18f168033) (q (ReplayFast.packedGroup 1 0xdc00080510072000c0008051005e0f3c00a801c8007000402880030ae6017c02a80430be2180c008802708d2001c01d80410062146c16490811c39) (ReplayFast.packedGroup 0 0x5200040358081001900060028001005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31119 : (runProg 6 (evenMask 217) (s31119,get4 s31119 0) p31119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h79 h84 h92 h93 h102 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s31119 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4391 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z5254 u117 117),Z897,Z897⟩,⟨Z1860,(R (R Z5822 u63 63) u127 127),Z1860,Z1860⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6988 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u102 Z292 102),Z4787,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R (R Z5389 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6104,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R (R Z7446 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z543 u67 67),Z4895,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1355,(R Z5495 u117 117),Z1355,Z1355⟩,⟨(R u46 Z2465 46),(R Z6396 u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3591,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5023,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1700 65),Z5629,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2705 84),(R Z6692 u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4511 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z5298,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5850,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7078 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4810,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),(R (R Z5417 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2214,(R (R Z6196 u28 28) u92 92),Z2214,Z2214⟩,⟨Z3425,(R Z7510 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z573,(R Z4938 u93 93),Z573,Z573⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5517 u93 93) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R (R Z7760 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z777,Z5042,Z777,Z777⟩,⟨(R u102 Z1751 102),(R (R Z5652 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6757,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4723,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1012 84),Z5321,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1990 7),Z5956,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3301 126),(R (R Z7250 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z441,Z4840,Z441,Z441⟩,⟨Z1223,Z5437,Z1223,Z1223⟩,⟨Z2261,Z6260,Z2261,Z2261⟩,⟨Z3475,(R (R Z7591 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R Z625 u15 15),Z4959,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z5563 u93 93),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨(R Z2608 u122 122),Z6532,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3689,(R Z7780 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R Z810 u72 72),Z5203,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1793,Z5695,Z1793,Z1793⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z6847 u28 28) u92 92),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨Z163,Z4749,Z163,Z163⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5346,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u102 Z2070 102),Z6020,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3326,Z7338,Z3326,Z3326⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4875 u63 63) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6324,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3531,(R (R Z7651 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z679,(R Z4977 u93 93),Z679,Z679⟩,⟨(R Z1655 u92 92),Z5589,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2658,Z6600,Z2658,Z2658⟩,⟨Z3757,(R Z7832 u52 52),Z3757,Z3757⟩⟩,⟨⟨Z859,(R Z5227 u93 93),Z859,Z859⟩,⟨Z1829,Z5800,Z1829,Z1829⟩,⟨(R u57 Z2939 57),(R (R Z6879 u52 52) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4415 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z903 84),Z5280,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1867,(R Z5832 u117 117),Z1867,Z1867⟩,⟨(R u57 Z3022 57),(R (R Z6996 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4793,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1124,(R (R Z5396 u63 63) u127 127),Z1124,Z1124⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6124,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3382,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z550,(R (R Z4903 u63 63) u127 127),Z550,Z550⟩,⟨(R Z1364 u28 28),Z5500,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2488,(R (R Z6412 u28 28) u92 92),Z2488,Z2488⟩,⟨Z3608,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5028 u63 63) u127 127),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1712,(R Z5634 u117 117),Z1712,Z1712⟩,⟨(R u84 Z2710 84),Z6708,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4645 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),(R Z5303 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1962 102),Z5854,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R (R Z7133 u28 28) u92 92) u108 108),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4820 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1186,(R Z5423 u93 93),Z1186,Z1186⟩,⟨(R Z2238 u108 108),Z6212,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3433,(R (R Z7522 u28 28) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z594 u108 108),Z4944,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1541 126),(R Z5524 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),Z6476,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z783 u15 15),(R Z5047 u117 117),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5675,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2826,(R Z6789 u108 108),Z2826,Z2826⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5328 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1996 7),Z5972,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3305 126),(R (R Z7254 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z454,Z4844,Z454,Z454⟩,⟨(R u57 Z1239 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z6276,Z2295,Z2295⟩,⟨Z3500,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z652,Z4963,Z652,Z652⟩,⟨Z1606,(R Z5569 u93 93),Z1606,Z1606⟩,⟨Z2613,(R (R Z6552 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3696,Z7790,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z819 1),(R Z5208 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5701 u63 63) u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2888,(R Z6852 u108 108),Z2888,Z2888⟩,Z4193⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4771,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,Z5354,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R (R Z7356 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z503,(R (R Z4882 u63 63) u127 127),Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6340,Z2402,Z2402⟩,⟨Z3547,(R (R Z7688 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z686,Z4983,Z686,Z686⟩,⟨Z1659,(R (R Z5597 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2662,Z6636,Z2662,Z2662⟩,⟨Z3780,(R Z7846 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z873,(R Z5232 u93 93),Z873,Z873⟩,⟨(R Z1839 u52 52),Z5804,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4453 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R Z5288 u117 117),Z907,Z907⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R u121 Z3046 121),Z7003,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4799 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1128,Z5403,Z1128,Z1128⟩,⟨Z2190,Z6160,Z2190,Z2190⟩,⟨Z3388,(R Z7459 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z557,Z4925,Z557,Z557⟩,⟨Z1385,(R (R Z5507 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2502 u108 108) u110 110),Z6428,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3613,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),Z5034,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5638,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2735,Z6731,Z2735,Z2735⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4679 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z969 u67 67) u87 87),(R (R Z5311 u63 63) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5861 u63 63) u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7184 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4830,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1198,(R (R Z5427 u93 93) u117 117),Z1198,Z1198⟩,⟨Z2247,(R Z6228 u52 52),Z2247,Z2247⟩,⟨Z3445,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4949,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u126 Z1546 126),(R Z5552 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6492,Z2560,Z2560⟩,⟨Z3647,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1767,Z5680,Z1767,Z1767⟩,⟨Z2832,Z6818,Z2832,Z2832⟩,Z4027⟩⟩,⟨⟨⟨Z87,Z4739,Z87,Z87⟩,⟨Z1027,(R Z5334 u93 93),Z1027,Z1027⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨Z3318,Z7262,Z3318,Z3318⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4848 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1248 57),Z5448,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2304 46),Z6292,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3506,(R (R Z7633 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z4967 u93 93),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5574 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R (R Z6568 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3727,(R Z7796 u52 52),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z843 65),Z5215,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5707 u63 63) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2910,Z6858,Z2910,Z2910⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4778,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5360,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6056,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u15 15),Z4886,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1320,(R (R Z5487 u63 63) u127 127),Z1320,Z1320⟩,⟨Z2428,Z6356,Z2428,Z2428⟩,⟨Z3566,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3566,Z3566⟩⟩,⟨⟨Z695,(R Z4987 u117 117),Z695,Z695⟩,⟨(R u1 Z1672 1),Z5620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2693,Z6656,Z2693,Z2693⟩,Z3789⟩,⟨⟨Z884,Z5239,Z884,Z884⟩,⟨Z1845,(R (R Z5810 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u121 Z2956 121),(R Z6955 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4465 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5293,Z917,Z917⟩,⟨(R Z1894 u38 38),(R (R Z5842 u63 63) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3059 121),(R Z7049 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z5411 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨Z3415,(R Z7486 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R Z569 u28 28),(R Z4933 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1391 u92 92),(R Z5513 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2507,(R Z6444 u52 52),Z2507,Z2507⟩,⟨Z3617,(R (R Z7754 u28 28) u92 92),Z3617,Z3617⟩⟩,⟨⟨Z771,(R Z5038 u117 117),Z771,Z771⟩,⟨(R u102 Z1744 102),(R Z5643 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6742,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4691 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),Z5315,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R Z7211 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4834 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1206,Z5431,Z1206,Z1206⟩,⟨Z2251,Z6244,Z2251,Z2251⟩,⟨Z3469,(R (R Z7578 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z618,Z4953,Z618,Z618⟩,⟨Z1555,(R Z5559 u93 93),Z1555,Z1555⟩,⟨(R (R Z2584 u52 52) u58 58),Z6512,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3663,(R Z7774 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z796,(R Z5194 u93 93),Z796,Z796⟩,⟨Z1787,(R Z5689 u117 117),Z1787,Z1787⟩,⟨(R Z2851 u63 63),(R (R Z6843 u28 28) u92 92),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4061⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4745,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5340,Z1046,Z1046⟩,⟨(R Z2054 u38 38),Z6004,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3322,(R (R Z7322 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u106 Z481 106),Z4871,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1265 121),(R (R Z5453 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2344 u110 110),Z6308,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3524,(R (R Z7646 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u46 Z665 46),(R Z4973 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1646,(R (R Z5581 u93 93) u117 117),Z1646,Z1646⟩,⟨Z2647,Z6584,Z2647,Z2647⟩,⟨Z3750,(R Z7827 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u65 Z851 65),Z5219,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,(R (R Z5795 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2925,(R Z6874 u108 108),Z2925,Z2925⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z4783 u63 63) u127 127),Z268,Z268⟩,⟨Z1103,Z5383,Z1103,Z1103⟩,⟨(R u121 Z2121 121),Z6076,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3357,(R (R Z7393 u52 52) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z526 79),(R Z4890 u117 117),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5491,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2454,Z6372,Z2454,Z2454⟩,⟨Z3572,(R (R Z7734 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R Z703 u110 110),Z4993,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1692 65),Z5625,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,Z6672,Z2700,Z2700⟩,Z3806⟩,⟨⟨(R u84 Z891 84),Z5244,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1851,(R (R Z5816 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u121 Z2960 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4399 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R (R Z5257 u63 63) u127 127),Z899,Z899⟩,⟨Z1863,Z5826,Z1863,Z1863⟩,⟨Z3018,(R Z6990 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z293 102),Z4790,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1118,Z5390,Z1118,Z1118⟩,⟨(R u106 Z2171 106),Z6112,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3376,(R (R Z7448 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z546,(R (R Z4897 u63 63) u127 127),Z546,Z546⟩,⟨Z1358,Z5496,Z1358,Z1358⟩,⟨(R u46 Z2467 46),Z6400,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3593,(R (R Z7740 u28 28) u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5024,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1701 65),Z5630,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2706,(R (R Z6696 u52 52) u108 108),Z2706,Z2706⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R Z5299 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1951 102),(R (R Z5851 u63 63) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7097 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4812 u63 63) u127 127),Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5418 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2233,Z6200,Z2233,Z2233⟩,⟨Z3427,(R (R Z7512 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z574,Z4939,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5518 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z6464,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3635,(R (R (R Z7761 u28 28) u52 52) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R Z779 u15 15),(R Z5043 u117 117),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R u106 Z1752 106),Z5672,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2816 126),(R Z6760 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4727 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1015 84),Z5322,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1992 7),Z5960,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3302 126),(R (R Z7251 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z443,Z4841,Z443,Z443⟩,⟨(R u84 Z1226 84),Z5438,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2262,Z6264,Z2262,Z2262⟩,⟨Z3488,(R (R Z7592 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z629 79),Z4960,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R Z1579 u15 15) u63 63),(R (R (R Z5565 u63 63) u93 93) u127 127),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R Z2610 u122 122),(R (R Z6536 u28 28) u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3690,Z7781,Z3690,Z3690⟩⟩,⟨⟨Z811,Z5205,Z811,Z811⟩,⟨Z1794,Z5696,Z1794,Z1794⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6848,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4750 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5347,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2073,(R Z6024 u52 52),Z2073,Z2073⟩,⟨Z3327,(R Z7339 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z487,Z4876,Z487,Z487⟩,⟨(R Z1282 u93 93),(R Z5477 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6328,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3534,Z7655,Z3534,Z3534⟩⟩,⟨⟨Z680,(R (R (R Z4978 u63 63) u93 93) u127 127),Z680,Z680⟩,⟨Z1656,Z5591,Z1656,Z1656⟩,⟨Z2659,Z6620,Z2659,Z2659⟩,⟨Z3775,(R (R Z7838 u52 52) u108 108),Z3775,Z3775⟩⟩,⟨⟨Z864,(R Z5229 u93 93),Z864,Z864⟩,⟨Z1831,(R (R Z5801 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6901,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z904 84),(R Z5281 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1868 u108 108),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u57 Z3032 57),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4794,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,Z5397,Z1125,Z1125⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6128,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3384,Z7456,Z3384,Z3384⟩⟩,⟨⟨Z551,Z4921,Z551,Z551⟩,⟨(R Z1365 u28 28),(R (R Z5502 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2489,Z6416,Z2489,Z2489⟩,⟨Z3609,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5030,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1715,Z5635,Z1715,Z1715⟩,⟨(R u84 Z2711 84),(R Z6712 u52 52),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4647 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R (R Z5306 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 Z1963 102),(R (R Z5856 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z7135 u28 28) u52 52) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4821 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R Z5424 u93 93),Z1191,Z1191⟩,⟨(R Z2239 u108 108),Z6216,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3437,(R (R Z7524 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4945,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u126 Z1542 126),(R Z5526 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R Z6480 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z784,Z5048,Z784,Z784⟩,⟨(R u102 Z1757 102),(R Z5676 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2828,Z6794,Z2828,Z2828⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4736,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5331 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1997 7),Z5976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4845 u117 117),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1242 57),Z5445,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2296 46),(R Z6280 u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3501,(R (R Z7596 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨Z653,Z4964,Z653,Z653⟩,⟨Z1614,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1614,Z1614⟩,⟨Z2632,(R (R (R Z6556 u28 28) u92 92) u108 108),Z2632,Z2632⟩,⟨Z3703,(R Z7791 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u1 Z823 1),Z5209,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5703 u117 117),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6853,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4772,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1079,Z5356,Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z6044,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R (R Z7357 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z514 u15 15),Z4883,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u15 15),(R Z6344 u52 52),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3550,(R (R Z7690 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨Z689,Z4984,Z689,Z689⟩,⟨(R u1 Z1663 1),Z5617,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6644,Z2663,Z2663⟩,⟨Z3783,(R (R Z7849 u52 52) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z881,(R (R (R Z5234 u63 63) u93 93) u127 127),Z881,Z881⟩,⟨(R Z1841 u52 52),(R (R Z5806 u63 63) u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6923,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4455 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z5289,Z908,Z908⟩,⟨Z1885,(R Z5839 u117 117),Z1885,Z1885⟩,⟨(R u121 Z3047 121),Z7006,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4800,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5405,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z6168,Z2194,Z2194⟩,⟨Z3390,(R Z7470 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z559,Z4928,Z559,Z559⟩,⟨(R Z1388 u92 92),(R (R Z5508 u63 63) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6432,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3614,(R (R Z7751 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z758,(R (R Z5035 u63 63) u127 127),Z758,Z758⟩,⟨(R u102 Z1739 102),(R Z5639 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6732,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5312 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5862 u63 63) u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z3195 126),(R (R Z7192 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4831,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,(R Z5428 u93 93),Z1202,Z1202⟩,⟨Z2248,Z6232,Z2248,Z2248⟩,⟨Z3446,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z599,Z4950,Z599,Z599⟩,⟨(R Z1547 u93 93),(R Z5553 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2570,(R (R Z6496 u28 28) u92 92),Z2570,Z2570⟩,⟨Z3649,Z7769,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5055 u63 63) u127 127),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1771,Z5685,Z1771,Z1771⟩,⟨Z2837,(R (R Z6839 u28 28) u92 92),Z2837,Z2837⟩,Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5335 u93 93),Z1032,Z1032⟩,⟨Z2049,(R (R Z5992 u28 28) u92 92),Z2049,Z2049⟩,⟨Z3319,(R Z7274 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u106 Z476 106),Z4868,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1250 57),Z5449,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2310,Z6296,Z2310,Z2310⟩,⟨Z3517,(R Z7639 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u46 Z659 46),(R Z4970 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z6572,Z2642,Z2642⟩,⟨Z3729,(R Z7808 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z5789,Z1818,Z1818⟩,⟨Z2911,(R Z6859 u108 108),Z2911,Z2911⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4779,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5361,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6060,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3352,Z7367,Z3352,Z3352⟩⟩,⟨⟨(R Z519 u15 15),Z4887,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1331,Z5488,Z1331,Z1331⟩,⟨(R u79 Z2431 79),Z6360,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3568,(R (R Z7696 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨(R Z700 u110 110),Z4988,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1677 1),(R Z5621 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2695,(R Z6660 u108 108),Z2695,Z2695⟩,Z3801⟩,⟨⟨(R Z885 u20 20),Z5240,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1847,(R Z5812 u117 117),Z1847,Z1847⟩,⟨(R u121 Z2957 121),(R Z6957 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4467 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5294 u117 117),Z932,Z932⟩,⟨(R Z1895 u38 38),(R (R Z5846 u63 63) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z3060 121),Z7061,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4807,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,Z6184,Z2210,Z2210⟩,⟨Z3417,(R (R Z7491 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R Z570 u28 28),Z4934,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1392 u92 92),(R Z5514 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2509 57),Z6448,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z774,Z5039,Z774,Z774⟩,⟨(R u106 Z1746 106),(R (R Z5646 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2809 126),(R Z6744 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4707 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1003 84),Z5318,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),(R (R Z7217 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4835,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5434,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2252,Z6248,Z2252,Z2252⟩,⟨Z3470,(R (R Z7588 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R Z620 u15 15),Z4954,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1558,(R Z5560 u93 93),Z1558,Z1558⟩,⟨(R (R Z2585 u54 54) u58 58),Z6516,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3665,Z7777,Z3665,Z3665⟩⟩,⟨⟨Z797,Z5196,Z797,Z797⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z6844 u28 28) u92 92) u108 108),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4063⟩⟩,⟨⟨⟨Z141,Z4746,Z141,Z141⟩,⟨Z1049,Z5343,Z1049,Z1049⟩,⟨Z2055,Z6008,Z2055,Z2055⟩,⟨Z3323,Z7325,Z3323,Z3323⟩⟩,⟨⟨(R u106 Z482 106),(R Z4872 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1270 121),Z5473,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2345 u110 110),(R (R Z6312 u28 28) u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3527,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u46 Z667 46),(R Z4974 u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1652,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1652,Z1652⟩,⟨Z2652,(R Z6588 u108 108),Z2652,Z2652⟩,⟨Z3752,(R (R Z7828 u52 52) u108 108),Z3752,Z3752⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5221 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z5796,Z1823,Z1823⟩,⟨Z2926,Z6875,Z2926,Z2926⟩,Z4253⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4784,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1105,Z5384,Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6080,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3359,(R (R Z7413 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z529,Z4891,Z529,Z529⟩,⟨(R Z1339 u122 122),Z5492,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2459,Z6376,Z2459,Z2459⟩,⟨Z3574,(R (R Z7735 u28 28) u92 92),Z3574,Z3574⟩⟩,⟨⟨(R Z704 u110 110),Z4995,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1694 65),Z5626,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2701 84),Z6680,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3809⟩,⟨⟨(R u84 Z892 84),(R (R Z5246 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1854,Z5817,Z1854,Z1854⟩,⟨(R u121 Z2961 121),(R Z6978 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4375 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4407 u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z5278,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1865 u108 108),(R (R Z5827 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z3020 57),(R (R Z6992 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4791,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1119,Z5391,Z1119,Z1119⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6116,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3378,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R (R Z4900 u63 63) u117 117) u127 127),Z547,Z547⟩,⟨Z1361,(R (R Z5498 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u46 Z2469 46),Z6404,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3594,(R (R Z7741 u28 28) u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5025 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1703 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),(R Z6700 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4599,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z942 u20 20),Z5300,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1954 102),(R (R Z5852 u63 63) u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7130 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4817 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5419 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2236 u108 108),Z6204,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3428,(R Z7518 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z577,Z4940,Z577,Z577⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6468,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,(R (R Z7762 u28 28) u92 92),Z3637,Z3637⟩⟩,⟨⟨(R Z780 u15 15),Z5044,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u106 Z1753 106),Z5673,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6762 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4731 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5324,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3303 126),(R (R Z7252 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z446,Z4842,Z446,Z446⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5439 u117 117),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2264 u42 42),Z6268,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3489,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z632,Z4961,Z632,Z632⟩,⟨(R u79 Z1585 79),(R Z5566 u93 93),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2611 u122 122),(R (R Z6544 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3691,(R Z7787 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z814 1),Z5206,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R (R Z5697 u63 63) u127 127),Z1799,Z1799⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6849,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4768,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5349,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6028,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z3328,Z7340,Z3328,Z3328⟩⟩,⟨⟨Z493,Z4877,Z493,Z493⟩,⟨Z1288,Z5478,Z1288,Z1288⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6332,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3545,Z7672,Z3545,Z3545⟩⟩,⟨⟨Z683,Z4979,Z683,Z683⟩,⟨(R Z1657 u92 92),Z5592,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2660,Z6628,Z2660,Z2660⟩,⟨Z3776,(R Z7843 u108 108),Z3776,Z3776⟩⟩,⟨⟨Z869,(R Z5230 u93 93),Z869,Z869⟩,⟨Z1833,Z5802,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R (R Z6907 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4435,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z5283,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1869 u108 108),(R (R Z5836 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z3033 57),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4796,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1126,Z5400,Z1126,Z1126⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6136,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3385,(R Z7457 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z553,Z4922,Z553,Z553⟩,⟨Z1378,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1378,Z1378⟩,⟨Z2500,Z6420,Z2500,Z2500⟩,⟨Z3610,(R (R Z7748 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5031,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1728,Z5636,Z1728,Z1728⟩,⟨(R u84 Z2712 84),Z6720,(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4669 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1966 102),(R Z5857 u117 117),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z7154 u108 108),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4822 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,(R Z5425 u93 93),Z1196,Z1196⟩,⟨(R Z2240 u108 108),(R Z6220 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3441,(R (R Z7525 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4946,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u126 Z1544 126),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z5050 u63 63) u127 127),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z1758 106),Z5678,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2829,Z6795,Z2829,Z2829⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4737 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5332 u93 93),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R Z3315 u127 127),Z7258,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z465 u42 42),Z4846,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u57 Z1244 57),Z5446,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2297 46),Z6284,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3503,(R Z7603 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z654,(R (R Z4965 u63 63) u127 127),Z654,Z654⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5572 u93 93),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2634 u52 52),(R (R Z6560 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3716,(R (R Z7792 u52 52) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z825 1),Z5210,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u67 67),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6854 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4775,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1082,Z5357,Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z6048,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z515 u15 15),Z4884,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5483,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2425 u15 15) u63 63),Z6348,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3563,(R (R Z7692 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z690,Z4985,Z690,Z690⟩,⟨(R u1 Z1666 1),Z5618,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2664,(R Z6648 u52 52),Z2664,Z2664⟩,⟨Z3784,(R (R Z7851 u52 52) u108 108),Z3784,Z3784⟩⟩,⟨⟨Z882,Z5235,Z882,Z882⟩,⟨(R Z1842 u52 52),(R Z5807 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4457,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R (R Z5291 u63 63) u127 127),Z910,Z910⟩,⟨Z1888,Z5840,Z1888,Z1888⟩,⟨(R u121 Z3048 121),(R Z7018 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4801,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z5407 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z6172,Z2196,Z2196⟩,⟨Z3412,(R Z7481 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z561,Z4931,Z561,Z561⟩,⟨(R Z1389 u92 92),(R Z5509 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2504 u110 110),(R Z6436 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3615,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z769,Z5036,Z769,Z769⟩,⟨(R u106 Z1740 106),Z5640,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6738 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4687,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R Z5313 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 Z3197 126),(R Z7198 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4832,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z5429 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2249,Z6236,Z2249,Z2249⟩,⟨Z3452,(R (R Z7530 u28 28) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z606,(R (R Z4951 u63 63) u127 127),Z606,Z606⟩,⟨Z1553,(R (R Z5555 u93 93) u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6500,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z7771,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z5056 u63 63) u127 127),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1773,(R (R Z5686 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2838,(R (R Z6840 u28 28) u92 92),Z2838,Z2838⟩,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4743,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5337 u93 93),Z1038,Z1038⟩,⟨(R Z2052 u38 38),Z5996,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3320,(R Z7276 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z478,Z4869,Z478,Z478⟩,⟨(R u57 Z1251 57),(R Z5450 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z6300,Z2332,Z2332⟩,⟨Z3519,(R Z7641 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u46 Z661 46),(R Z4971 u93 93),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1635,(R (R Z5577 u93 93) u117 117),Z1635,Z1635⟩,⟨Z2645,Z6576,Z2645,Z2645⟩,⟨Z3732,Z7824,Z3732,Z3732⟩⟩,⟨⟨(R u65 Z847 65),Z5217,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5790,Z1819,Z1819⟩,⟨Z2914,Z6866,Z2914,Z2914⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4780 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5362 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6064 u28 28) u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3353,(R Z7379 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z522,(R (R Z4888 u63 63) u127 127),Z522,Z522⟩,⟨(R (R Z1336 u92 92) u122 122),Z5489,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u79 Z2434 79),(R (R Z6364 u28 28) u92 92),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3569,(R (R Z7728 u52 52) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R Z701 u110 110),Z4989,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u1 Z1678 1),Z5622,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u84 Z2696 84),Z6664,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3803⟩,⟨⟨(R Z887 u20 20),Z5242,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1848,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1848,Z1848⟩,⟨(R u121 Z2958 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4487,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5296,Z935,Z935⟩,⟨Z1897,(R Z5848 u117 117),Z1897,Z1897⟩,⟨Z3071,(R Z7064 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z4808,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5415,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,Z6188,Z2212,Z2212⟩,⟨Z3422,(R (R Z7502 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4936 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1393,(R Z5515 u93 93),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6452,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z775,Z5040,Z775,Z775⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6745,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4715 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1006 84),Z5319,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1986 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),(R (R Z7238 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,Z4836,Z436,Z436⟩,⟨(R u84 Z1219 84),Z5435,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,Z6252,Z2259,Z2259⟩,⟨Z3471,(R (R Z7589 u28 28) u92 92),Z3471,Z3471⟩⟩,⟨⟨(R Z621 u15 15),Z4957,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1574 u15 15),(R Z5561 u93 93),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6524,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3666,(R Z7778 u108 108),Z3666,Z3666⟩⟩,⟨⟨Z800,Z5199,Z800,Z800⟩,⟨Z1790,(R (R Z5692 u63 63) u127 127),Z1790,Z1790⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z6845 u28 28) u92 92),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z156,(R Z4747 u117 117),Z156,Z156⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5344,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u102 Z2067 102),Z6012,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3324,(R Z7328 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z484 106),Z4873,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1271 121),Z5474,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2346 u110 110),Z6316,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3528,(R (R Z7649 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4975 u93 93) u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1653 u92 92),(R (R (R Z5585 u63 63) u93 93) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2655,Z6592,Z2655,Z2655⟩,⟨Z3754,(R Z7829 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z854 65),(R Z5222 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z5798 u117 117),Z1825,Z1825⟩,⟨Z2928,(R Z6876 u52 52),Z2928,Z2928⟩,Z4255⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4785 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1107,Z5385,Z1107,Z1107⟩,⟨(R u121 Z2125 121),Z6092,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3372,Z7425,Z3372,Z3372⟩⟩,⟨⟨Z535,(R (R Z4893 u63 63) u127 127),Z535,Z535⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5493 u63 63) u127 127),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2461,Z6380,Z2461,Z2461⟩,⟨Z3579,(R (R Z7736 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5001 u63 63) u127 127),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1695 65),Z5627,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2702 84),(R Z6684 u52 52),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3823⟩,⟨⟨(R u84 Z894 84),Z5249,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1856,(R Z5819 u117 117),Z1856,Z1856⟩,⟨(R u121 Z2962 121),(R Z6980 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4385 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4411 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z902 84),Z5279,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1866 u108 108),(R (R Z5831 u63 63) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z3021 57),(R (R Z6994 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4792,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1123,Z5395,Z1123,Z1123⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6120,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3380,(R (R Z7450 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z548,(R (R Z4902 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1363 u28 28),(R Z5499 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2472,Z6408,Z2472,Z2472⟩,⟨Z3606,(R (R Z7743 u28 28) u92 92),Z3606,Z3606⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5027,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1704 65),Z5632,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2708 84),(R Z6704 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3828⟩⟩,⟨⟨⟨Z35,(R (R Z4619 u63 63) u127 127),Z35,Z35⟩,⟨Z943,(R (R Z5302 u63 63) u127 127),Z943,Z943⟩,⟨(R u102 Z1957 102),(R Z5853 u117 117),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7132 u28 28) u92 92),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4818 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R Z5422 u93 93),Z1182,Z1182⟩,⟨(R Z2237 u108 108),Z6208,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3430,(R Z7520 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z583,Z4943,Z583,Z583⟩,⟨(R u126 Z1539 126),(R Z5523 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3639,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R Z782 u15 15),(R (R Z5046 u63 63) u127 127),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5674,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2825,(R (R Z6783 u28 28) u92 92),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4734,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5326 u63 63) u127 127),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1995 7),Z5968,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3304 126),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z452,Z4843,Z452,Z452⟩,⟨Z1235,Z5440,Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z6272,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3498,(R (R Z7594 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4962 u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5568 u93 93) u117 117),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2612 u122 122),(R (R Z6548 u28 28) u92 92),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3692,Z7788,Z3692,Z3692⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5207 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1805,(R Z5698 u117 117),Z1805,Z1805⟩,⟨Z2878,Z6851,Z2878,Z2878⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4769,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1076,(R (R Z5351 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨Z3333,(R (R Z7353 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z497,Z4878,Z497,Z497⟩,⟨Z1296,(R (R Z5480 u63 63) u127 127),Z1296,Z1296⟩,⟨Z2401,(R Z6336 u108 108),Z2401,Z2401⟩,⟨Z3546,(R (R Z7683 u52 52) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z684,Z4982,Z684,Z684⟩,⟨(R Z1658 u92 92),(R Z5594 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2661,Z6632,Z2661,Z2661⟩,⟨Z3778,(R (R Z7844 u52 52) u108 108),Z3778,Z3778⟩⟩,⟨⟨Z871,(R (R Z5231 u93 93) u117 117),Z871,Z871⟩,⟨Z1836,(R Z5803 u117 117),Z1836,Z1836⟩,⟨(R u57 Z2946 57),Z6919,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4447,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5284 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1870 u108 108),(R (R Z5837 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3034 57),(R (R Z7000 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4798 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1127,(R (R Z5402 u63 63) u127 127),Z1127,Z1127⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨Z3386,Z7458,Z3386,Z3386⟩⟩,⟨⟨Z555,Z4924,Z555,Z555⟩,⟨Z1384,Z5506,Z1384,Z1384⟩,⟨(R (R Z2501 u108 108) u110 110),Z6424,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3611,(R (R Z7749 u28 28) u92 92),Z3611,Z3611⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5032 u117 117),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5637 u63 63) u127 127),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2713,Z6722,Z2713,Z2713⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4671 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5310,Z958,Z958⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7178 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,(R Z5426 u93 93),Z1197,Z1197⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨Z3443,(R (R Z7526 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4947,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u126 Z1545 126),(R Z5551 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2556 u117 117),(R Z6488 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R (R Z7767 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z787 79),(R Z5051 u117 117),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R Z5679 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2831,(R (R Z6808 u28 28) u92 92),Z2831,Z2831⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4738,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5333 u93 93),Z1023,Z1023⟩,⟨Z2036,Z5984,Z2036,Z2036⟩,⟨Z3317,(R Z7261 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u106 Z470 106),Z4847,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1245 57),Z5447,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2299 46),(R Z6288 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3505,(R Z7630 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u46 Z656 46),(R Z4966 u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5573 u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R (R (R Z6564 u28 28) u52 52) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R Z7793 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z840 65),Z5213,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5706 u63 63) u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6855,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4777,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5358,Z1088,Z1088⟩,⟨(R Z2105 u42 42),Z6052,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3341,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z517,(R Z4885 u117 117),Z517,Z517⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5485,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2427 u15 15) u63 63),Z6352,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3564,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z692,Z4986,Z692,Z692⟩,⟨(R u1 Z1668 1),Z5619,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z6652,Z2665,Z2665⟩,⟨Z3786,(R Z7852 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z883,Z5238,Z883,Z883⟩,⟨(R Z1844 u52 52),Z5808,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2955 121),(R (R Z6949 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5292,Z915,Z915⟩,⟨(R Z1893 u38 38),Z5841,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3058 121),(R (R Z7043 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4804,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5409,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z6176,Z2198,Z2198⟩,⟨Z3413,(R (R Z7484 u52 52) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z564,Z4932,Z564,Z564⟩,⟨(R Z1390 u92 92),(R Z5512 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2506 u108 108) u110 110),Z6440,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3616,(R (R Z7753 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z770,Z5037,Z770,Z770⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5642 u63 63) u127 127),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6741,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4689 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1000 84),Z5314,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z5867 u63 63) u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 Z3199 126),(R (R Z7205 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4833,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z6240,Z2250,Z2250⟩,⟨Z3454,(R (R Z7568 u28 28) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z609,(R Z4952 u93 93),Z609,Z609⟩,⟨Z1554,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6508,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3656,(R Z7772 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z794 79),Z5193,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1782,Z5687,Z1782,Z1782⟩,⟨(R Z2850 u63 63),(R (R Z6841 u28 28) u92 92),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4744,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R (R Z5339 u63 63) u93 93) u127 127),Z1044,Z1044⟩,⟨(R Z2053 u38 38),Z6000,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3321,(R (R Z7288 u52 52) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u106 Z479 106),Z4870,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u57 Z1254 57),Z5451,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2342 u110 110),Z6304,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3521,(R (R Z7643 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z4972 u93 93),Z663,Z663⟩,⟨Z1642,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1642,Z1642⟩,⟨Z2646,Z6580,Z2646,Z2646⟩,⟨Z3742,(R Z7825 u52 52),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5792 u117 117),Z1820,Z1820⟩,⟨Z2923,(R Z6867 u52 52),Z2923,Z2923⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z4782,Z247,Z247⟩,⟨(R (R Z1102 u30 30) u54 54),Z5382,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6068,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3355,Z7387,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z525 79),Z4889,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5490 u117 117),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6368,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3570,(R (R Z7733 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4990 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2699 84),(R Z6668 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3805⟩,⟨⟨(R Z888 u20 20),(R Z5243 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1850,(R (R Z5815 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u121 Z2959 121),Z6965,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4509 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R Z5297 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1902 102),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7072 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4809 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R (R Z5416 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2213,Z6192,Z2213,Z2213⟩,⟨Z3424,(R Z7508 u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z572 u28 28),Z4937,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1461,(R Z5516 u93 93),Z1461,Z1461⟩,⟨(R u57 Z2515 57),(R (R Z6456 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3632,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z776,(R (R Z5041 u63 63) u127 127),Z776,Z776⟩,⟨(R u102 Z1750 102),(R (R Z5651 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 Z2813 126),(R (R Z6754 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),Z5320,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7248 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z440,(R (R Z4837 u63 63) u127 127),Z440,Z440⟩,⟨(R u84 Z1221 84),Z5436,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2260,(R (R Z6256 u28 28) u92 92),Z2260,Z2260⟩,⟨Z3472,(R (R Z7590 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R Z623 u15 15),Z4958,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1577 u15 15) u63 63),(R (R Z5562 u93 93) u117 117),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨(R Z2607 u122 122),(R Z6528 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3670,Z7779,Z3670,Z3670⟩⟩,⟨⟨Z803,Z5202,Z803,Z803⟩,⟨Z1791,(R Z5694 u117 117),Z1791,Z1791⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z6846 u28 28) u52 52) u92 92),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z4099⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4748,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5345,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u102 Z2068 102),(R Z6016 u108 108),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3325,(R (R Z7333 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z485 106),Z4874,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1276 121),Z5475,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6320,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3530,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R Z673 u30 30),(R Z4976 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1654 u92 92),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2657,(R Z6596 u52 52),Z2657,Z2657⟩,⟨Z3756,(R Z7830 u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R Z5226 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z5799,Z1827,Z1827⟩,⟨Z2930,(R Z6878 u108 108),Z2930,Z2930⟩,Z4263⟩⟩,⟨⟨⟨(R u102 Z291 102),Z4786,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,Z5387,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R (R Z7444 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z538 79),(R Z4894 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2463,Z6392,Z2463,Z2463⟩,⟨Z3589,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5021,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1698 65),(R Z5628 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2704,Z6688,Z2704,Z2704⟩,Z3824⟩,⟨⟨Z895,Z5252,Z895,Z895⟩,⟨Z1857,Z5821,Z1857,Z1857⟩,⟨(R u121 Z2963 121),(R (R Z6982 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4387 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31119 ok31119)
