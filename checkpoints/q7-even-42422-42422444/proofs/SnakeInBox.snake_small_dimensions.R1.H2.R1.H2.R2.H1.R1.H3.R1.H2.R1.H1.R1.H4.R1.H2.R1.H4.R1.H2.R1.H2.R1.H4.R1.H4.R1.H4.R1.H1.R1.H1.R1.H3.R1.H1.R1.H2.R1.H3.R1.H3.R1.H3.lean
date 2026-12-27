import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29066 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 4295393291) (lf 6493974572352735019030) (lf 155653)) (node (lf 123156108132496) (lf 125351037141020) (lf 123156108132496) (lf 123156108132496)) (node (lf 1495237412451287052) (lf 139654620708928) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204310388959) (lf 7969660047360073564168) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 221195) (lf 139651399639112) (lf 6493992592248802672672) (lf 221195)) (node (lf 1433647) (lf 112155823800364) (lf 1433647) (lf 1433647)) (node (lf 186922882998340) (lf 125351037157460) (lf 186922882998340) (lf 186922882998340)) (node (lf 3162407) (lf 8781442887394336833544) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 900803493189877784) (lf 7969885243834116915238) (lf 10403111059)) (node (lf 1564851) (lf 1117002666804314164) (lf 1564851) (lf 1564851)) (node (lf 140202699612319) (lf 136355147104376) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244383) (lf 6125039685380314759180) (lf 3244383) (lf 3244383))) (node (node (lf 119309428007061) (lf 8486529178191163850776) (lf 7674755370644922777670) (lf 119309428007061)) (node (lf 47834058006599) (lf 1008906378532257846) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 96767761055776) (lf 131407411765419) (lf 131407411765419)) (node (lf 83571943931928) (lf 7453205263087864905748) (lf 83571943931928) (lf 83571943931928)))) (node (node (node (lf 1335431) (lf 15704580148) (lf 7305658333195195957270) (lf 1335431)) (node (lf 55528894275619) (lf 136354072559644) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989323) (lf 119860189904968) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 8781325793804024987656) (lf 3318163) (lf 3318163))) (node (node (lf 112159850864778) (lf 136348502523988) (lf 8191147090228696973344) (lf 112159850864778)) (node (lf 16040452267) (lf 126450683002924) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 1117015860944044116) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506485) (lf 7453367386077380771848) (lf 3506485) (lf 3506485))) (node (node (lf 83418980732527781374738436) (lf 1080947480969183256) (lf 999900284157935664) (lf 83418980732527781374738436)) (node (lf 17114325175) (lf 15704162356) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 9150666049822886068324) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457383) (lf 7305676342096147333132) (lf 3457383) (lf 3457383))) (node (node (lf 14698111123) (lf 126450682658844) (lf 14698111123) (lf 14698111123)) (node (lf 48933166964805) (lf 139653681692726) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 111062486171696) (lf 132507192090799) (lf 132507192090799)) (node (lf 9060122652) (lf 7231871355800711905300) (lf 9060122652) (lf 9060122652)))) (node (node (node (lf 4630683653) (lf 1026920779659116598) (lf 7231979443291280621590) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 139654620708892) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192783) (lf 9150593976835685220424) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326221) (lf 7969714090555602108424) (lf 3326221) (lf 3326221))) (node (node (lf 1433759) (lf 136354072559627) (lf 828755800930730020) (lf 1433759)) (node (lf 131953275027600) (lf 139653412601900) (lf 131953275027600) (lf 131953275027600)) (node (lf 66526426767385) (lf 125358956118102) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211591) (lf 5903624713299868942348) (lf 3211591) (lf 3211591))) (node (node (lf 87421443301523) (lf 1053942378563813400) (lf 891817192172601406) (lf 87421443301523)) (node (lf 13624713411) (lf 131956025983028) (lf 13624713411) (lf 13624713411)) (node (lf 23891583044) (lf 118756383326216) (lf 23891583044) (lf 23891583044)) (node (lf 3408249) (lf 7305766414088694906892) (lf 3408249) (lf 3408249))) (node (node (lf 4228112411) (lf 17046077468) (lf 4228112411) (lf 4228112411)) (node (lf 14027399365) (lf 14630420544) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 118760544075846) (lf 62129856716849) (lf 62129856716849)) (node (lf 131948911755275) (lf 855785094202769428) (lf 131948911755275) (lf 131948911755275)))) (node (node (node (lf 1122439) (lf 918844284206678088) (lf 828750302701420570) (lf 1122439)) (node (lf 1515657) (lf 109955995140140) (lf 1515657) (lf 1515657)) (node (lf 132506252353741) (lf 1117004865827668044) (lf 132506252353741) (lf 132506252353741)) (node (lf 3490073) (lf 7969741112153366380552) (lf 3490073) (lf 3490073))) (node (node (lf 10805715085) (lf 139653278367755) (lf 7969930278730879074340) (lf 10805715085)) (node (lf 135802505339063) (lf 5771886644) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 139653412601942) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490125) (lf 828744804203675660) (lf 3490125) (lf 3490125))) (node (node (lf 48929945329673) (lf 1026904284635758616) (lf 972891881070067792) (lf 48929945329673)) (node (lf 55531042086981) (lf 131957099724852) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128805) (lf 107762072190996) (lf 16175128805) (lf 16175128805)) (node (lf 112159246352395) (lf 7674521155976508391444) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 1318945) (lf 1008916274136809500) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 125358956118080) (lf 129206375243971) (lf 129206375243971)) (node (lf 135255098540210) (lf 7231754255613330292744) (lf 135255098540210) (lf 135255098540210)) (node (lf 5771722763) (lf 7453376399873705295892) (lf 5771722763) (lf 5771722763))))) (node (node (node (node (lf 286731) (lf 112159514787892) (lf 7305631311597431685142) (lf 286731)) (node (lf 2885984291) (lf 136347495596060) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204243271902) (lf 5903633718300100444168) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269899) (lf 1035940071326973963) (lf 7674584212968361459744) (lf 1269899)) (node (lf 7449485359) (lf 139651667558444) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 136347495612500) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3309867) (lf 909828288926007304) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 128653061226520) (lf 828759099868315690) (lf 1220629)) (node (lf 1400987) (lf 119860458258484) (lf 1400987) (lf 1400987)) (node (lf 1144036915530023070) (lf 1053967672163467360) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408225) (lf 7305631306099873546252) (lf 3408225) (lf 3408225))) (node (node (lf 119309428007049) (lf 139653681446936) (lf 8191327255104513048646) (lf 119309428007049)) (node (lf 56630687948871) (lf 139650191228982) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207784521898) (lf 12349374500) (lf 129207784521898) (lf 129207784521898)) (node (lf 1008889888475185176) (lf 8781370836397368541204) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1597587) (lf 131948911951883) (lf 828759098526138390) (lf 1597587)) (node (lf 10773132750418740527108) (lf 1117015860944044060) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449862223) (lf 1080973869248593992) (lf 7449862223) (lf 7449862223)) (node (lf 3482023) (lf 7674539163777948139528) (lf 3482023) (lf 3482023))) (node (node (lf 647199) (lf 17046339595) (lf 936849888300892192) (lf 647199)) (node (lf 8781505959783715651750) (lf 123159932829740) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882121) (lf 1080989262411497556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522871) (lf 7674737322161552801800) (lf 3522871) (lf 3522871))) (node (node (lf 83572884127876) (lf 918817891967991832) (lf 7305793455477668479024) (lf 83572884127876)) (node (lf 140200551833759) (lf 14630436916) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062240) (lf 9150666050922397696102) (lf 123709958062240) (lf 123709958062240)) (node (lf 3285391) (lf 7231916387398939181068) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 17046011932) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 119860189790272) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485287) (lf 13154844740) (lf 140203773485287) (lf 140203773485287)) (node (lf 4295196683) (lf 7969741118750436147220) (lf 4295196683) (lf 4295196683)))) (node (node (node (lf 10000375941) (lf 1116992772206690358) (lf 7305793441184017317910) (lf 10000375941)) (node (lf 15503646887) (lf 5637570604) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192777) (lf 1144039663100264520) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 6493992579054663139336) (lf 3260687) (lf 3260687))) (node (node (lf 1187857) (lf 1080987063388209163) (lf 7969786163542802956324) (lf 1187857)) (node (lf 1466531) (lf 139654620708908) (lf 1466531) (lf 1466531)) (node (lf 136904298930329) (lf 17047437398) (lf 136904298930329) (lf 136904298930329)) (node (lf 3342663) (lf 7231790286609372577804) (lf 3342663) (lf 3342663))) (node (node (lf 819738705199775878) (lf 1026904284635594776) (lf 909834889216999492) (lf 819738705199775878)) (node (lf 14161600707) (lf 128657893621812) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 91268860657676) (lf 15369789637) (lf 15369789637)) (node (lf 3506553) (lf 7969885229540465754124) (lf 3506553) (lf 3506553))) (node (node (lf 6375858207) (lf 1026920777309929500) (lf 6375858207) (lf 6375858207)) (node (lf 14564335817) (lf 15704162368) (lf 14564335817) (lf 14564335817)) (node (lf 202317723467824) (lf 118761215164496) (lf 202317723467824) (lf 202317723467824)) (node (lf 9060122668) (lf 936849887495585812) (lf 9060122668) (lf 9060122668)))) (node (node (node (lf 1122313) (lf 119860189790219) (lf 7969714100451206758426) (lf 1122313)) (node (lf 1342097980609806346) (lf 14630256684) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 123709085524113) (lf 1026940575498928204) (lf 123709085524113) (lf 123709085524113)) (node (lf 3277083) (lf 828755799051681800) (lf 3277083) (lf 3277083))) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 882806693175001126) (lf 14026940553)) (node (lf 105015642742935) (lf 15703998516) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 139654083772502) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375445) (lf 7674521151578461880332) (lf 3375445) (lf 3375445))) (node (node (lf 10330573015638421438472) (lf 139648177963032) (lf 1071978769453793374) (lf 10330573015638421438472)) (node (lf 125907840344261) (lf 139654083772468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892553) (lf 122055723565076) (lf 1892553) (lf 1892553)) (node (lf 123154362793995) (lf 6125012668180596998164) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 53330676293661) (lf 1117002666804314140) (lf 53330676293661) (lf 53330676293661)) (node (lf 8043708269824413548682) (lf 1035951066443415616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114783927) (lf 8190984947447971807240) (lf 17114783927) (lf 17114783927)) (node (lf 125353386082348) (lf 8781541973183208931348) (lf 125353386082348) (lf 125353386082348))))) (node (node (node (node (lf 548899) (lf 9060401204) (lf 6125057705276382412822) (lf 548899)) (node (lf 12013838499) (lf 125351037157404) (lf 12013838499) (lf 12013838499)) (node (lf 112713499443340) (lf 109956934828104) (lf 112713499443340) (lf 112713499443340)) (node (lf 1148553160883421374) (lf 6493929528659879837704) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 42333143965709) (lf 123154362794068) (lf 7305658338692754096160) (lf 42333143965709)) (node (lf 4228243495) (lf 125351037141036) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 126458467762260) (lf 52232641372183) (lf 52232641372183)) (node (lf 3506477) (lf 1071957875511640072) (lf 3506477) (lf 3506477))) (node (node (lf 29139004497941) (lf 83566373732376) (lf 7674728333653995716650) (lf 29139004497941)) (node (lf 1564735) (lf 1080976068271767604) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 8855473106447699329120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3514795) (lf 8191075021639542636556) (lf 3514795) (lf 3514795))) (node (node (lf 7969822186296669536392) (lf 4295327772) (lf 8191327260602071187536) (lf 7969822186296669536392)) (node (lf 98531217821735768159698950) (lf 128657491673142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 96768163708966) (lf 62129856897071) (lf 62129856897071)) (node (lf 1035911486239457304) (lf 828752501322055700) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 872488965) (lf 17046757428) (lf 7969786155846221561878) (lf 872488965)) (node (lf 125355399856260) (lf 1080989262411497500) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1035947774485250120) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 6272613635771236352008) (lf 3211529) (lf 3211529))) (node (node (lf 1302673) (lf 131950455947350) (lf 7674701306558673305632) (lf 1302673)) (node (lf 35737416605713) (lf 136354072559660) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 1117019159478976596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408193) (lf 7969903241739952013320) (lf 3408193) (lf 3408193))) (node (node (lf 30238650343447) (lf 1008889885857579032) (lf 7674737344151785357360) (lf 30238650343447)) (node (lf 175926223028256) (lf 15704178740) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 139654621642872) (lf 15369789635) (lf 15369789635)) (node (lf 3408241) (lf 855785093665898508) (lf 3408241) (lf 3408241))) (node (node (lf 1279039888305635340) (lf 112155286732828) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852041) (lf 139651399090240) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452495) (lf 14899675230) (lf 140203773452495) (lf 140203773452495)) (node (lf 9060401180) (lf 7305676346494193844244) (lf 9060401180) (lf 9060401180)))) (node (node (node (lf 13221666949) (lf 5637668875) (lf 7674737329858134196246) (lf 13221666949)) (node (lf 1515687) (lf 126450682724396) (lf 1515687) (lf 1515687)) (node (lf 101553901283135817486237712) (lf 1144046260170129480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227925) (lf 7969732104954111623176) (lf 3227925) (lf 3227925))) (node (node (lf 5435957261) (lf 1035953267681312868) (lf 972878685588357156) (lf 5435957261)) (node (lf 169328347742228) (lf 119858981683252) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354476007576) (lf 1080987063388209238) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162443) (lf 7969660049559096819724) (lf 3162443) (lf 3162443))) (node (node (lf 18143619768341) (lf 900803494129762328) (lf 1071964475802632260) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 1035953265466703924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 108861046964236) (lf 61029808136231) (lf 61029808136231)) (node (lf 3416479) (lf 5903633724897170210836) (lf 3416479) (lf 3416479))) (node (node (lf 14966595743) (lf 14630256668) (lf 14966595743) (lf 14966595743)) (node (lf 7969930299079227113608) (lf 14630436928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16174948529) (lf 5534653800828964536328) (lf 16174948529) (lf 16174948529)) (node (lf 4295327755) (lf 7305766418486741418004) (lf 4295327755) (lf 4295327755)))) (node (node (node (lf 9740205143286557491204) (lf 1035937874518523976) (lf 882806692369694746) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 136347495432236) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855378520966094717072) (lf 1144037464345411660) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3490077) (lf 828759097586614280) (lf 3490077) (lf 3490077))) (node (node (lf 1204243) (lf 131957099724811) (lf 972878685722574886) (lf 1204243)) (node (lf 9076626847213796245654) (lf 918844280247222324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312652513787934) (lf 1080987070501879904) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490133) (lf 6272586616372495335436) (lf 3490133) (lf 3490133))) (node (node (lf 119307817394327) (lf 1116976278525362200) (lf 7969930293024530235454) (lf 119307817394327)) (node (lf 918844288368394372) (lf 128655074787382) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2040037) (lf 107762206408726) (lf 2040037) (lf 2040037)) (node (lf 136348502523915) (lf 7674539170375017906196) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 87045020344130017658339344) (lf 1026932871938015260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1679437) (lf 128658162090048) (lf 1679437) (lf 1679437)) (node (lf 25233924184) (lf 6051198663690790535176) (lf 25233924184) (lf 25233924184)) (node (lf 15703834635) (lf 8191291198819703324692) (lf 15703834635) (lf 15703834635))))) (node (node (node (node (lf 1204357) (lf 123154362794036) (lf 7674584207470803320854) (lf 1204357)) (node (lf 15235113123) (lf 125358956118044) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 128656282910792) (lf 5436465223) (lf 5436465223)) (node (lf 3219847) (lf 7453160220494521352200) (lf 3219847) (lf 3219847))) (node (node (lf 81000834017446539126980612) (lf 126450682986507) (lf 828759099197227040) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 136347495596076) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 17047437396) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 7969849198544423469064) (lf 3309873) (lf 3309873))) (node (node (lf 46732801155093) (lf 83568655433752) (lf 882806693846089776) (lf 46732801155093)) (node (lf 11732417495893667069982) (lf 14630420532) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 9150666047623862812768) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3457381) (lf 7231871351402665394188) (lf 3457381) (lf 3457381))) (node (node (lf 10404098780955983101962) (lf 5771722780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1035941177416278150) (lf 1053968768856539190) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1648378493358686254) (lf 108863060230186) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 1116976279532273688) (lf 8191093040436098662420) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1409392645) (lf 900819990092513334) (lf 936849887629803542) (lf 1409392645)) (node (lf 56628540203047) (lf 131957099724828) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 139652608098376) (lf 14966972615) (lf 14966972615)) (node (lf 3178765) (lf 7231844327605877866504) (lf 3178765) (lf 3178765))) (node (node (lf 1695883) (lf 125358956118027) (lf 8191246169420499304480) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1117015860944044076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 17047568468) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522881) (lf 8781587002582412951560) (lf 3522881) (lf 3522881))) (node (node (lf 84022336846697872777953286) (lf 1080947480969248792) (lf 8191291214212866113584) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 123159932829748) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 90169080578056) (lf 15772442819) (lf 15772442819)) (node (lf 3506545) (lf 936849886958714892) (lf 3506545) (lf 3506545))) (node (node (lf 2214846487) (lf 125351036878876) (lf 2214846487) (lf 2214846487)) (node (lf 119310502125765) (lf 1026932871938015296) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855513644349823500462) (lf 114362363281476) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 126452897726492) (lf 7453277320681902964756) (lf 126452897726492) (lf 126452897726492)))) (node (node (node (lf 73735) (lf 126450682822667) (lf 8191291199919214952470) (lf 73735)) (node (lf 1515685) (lf 17046077484) (lf 1515685) (lf 1515685)) (node (lf 132505178595533) (lf 1026932871938080844) (lf 132505178595533) (lf 132505178595533)) (node (lf 3277079) (lf 7231871349203642138632) (lf 3277079) (lf 3277079))) (node (node (lf 3288604689) (lf 1080989263955099748) (lf 7969849213937586257956) (lf 3288604689)) (node (lf 170428463505446) (lf 1080963973643681844) (lf 170428463505446) (lf 170428463505446)) (node (lf 122610245066955) (lf 1080989262411497558) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342667) (lf 6051207673089068548108) (lf 3342667) (lf 3342667))) (node (node (lf 48930482233367) (lf 9150485864056349065240) (lf 999907981276201030) (lf 48930482233367)) (node (lf 46734412161093) (lf 139653278367796) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007335) (lf 82473304375316) (lf 15504007335) (lf 15504007335)) (node (lf 9060122635) (lf 828744804740546580) (lf 9060122635) (lf 9060122635))) (node (node (lf 12819095703) (lf 918844280247222300) (lf 12819095703) (lf 12819095703)) (node (lf 1486230763019452426) (lf 131948912230464) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023603) (lf 6124949611188743929864) (lf 2023603) (lf 2023603)) (node (lf 9060384812) (lf 7674728321559367811092) (lf 9060384812) (lf 9060384812)))) (node (node (node (lf 13490135177) (lf 1080973870792310856) (lf 7674737332057157451802) (lf 13490135177)) (node (lf 1351106279510458404) (lf 119860189790252) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 9150666036628746534988) (lf 14698569923) (lf 14698569923)) (node (lf 3244321) (lf 7453277314084833198088) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 139654620831864) (lf 7674728331454972461094) (lf 10134659219)) (node (lf 16711622839) (lf 1008916274136809524) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 1080989269525135460) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424599) (lf 7674539165976971395084) (lf 3424599) (lf 3424599))) (node (node (lf 101715631349909) (lf 1117012564556840984) (lf 7969930296323065118788) (lf 101715631349909)) (node (lf 1026932878649892996) (lf 981894682143948854) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2040009) (lf 12349292570) (lf 2040009) (lf 2040009)) (node (lf 83565836697611) (lf 6493974571253223391252) (lf 83565836697611) (lf 83565836697611))) (node (node (lf 123705863905425) (lf 139651667558428) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 1117019159478976576) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130777) (lf 7231790284410349322248) (lf 16712130777) (lf 16712130777)) (node (lf 17046757420) (lf 7305604289999667413014) (lf 17046757420) (lf 17046757420)))))) (node (node (node (node (node (lf 286725) (lf 109960223064116) (lf 828750302432985110) (lf 286725)) (node (lf 1008894837821472912) (lf 126450682986524) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1495239061920055308) (lf 918844280784126024) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140204310388927) (lf 8191020976244990836744) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 352267) (lf 112159246417996) (lf 828752502127362080) (lf 352267)) (node (lf 3288719403) (lf 119860458258476) (lf 3288719403) (lf 3288719403)) (node (lf 186922882998292) (lf 126450683002964) (lf 186922882998292) (lf 186922882998292)) (node (lf 3227943) (lf 855785093397463048) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 918817891967795224) (lf 7969930279830390702118) (lf 12013723795)) (node (lf 1564843) (lf 139651399090228) (lf 1564843) (lf 1564843)) (node (lf 1008928926708908190) (lf 1117024663613931632) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277151) (lf 6493974566855176880140) (lf 3277151) (lf 3277151))) (node (node (lf 101715631349897) (lf 8855464059666025971736) (lf 8191264204709729747014) (lf 101715631349897)) (node (lf 56630151028807) (lf 1026920777310175286) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 12349341728) (lf 130857656139978) (lf 130857656139978)) (node (lf 900803497418096664) (lf 7674566191972782178324) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1597575) (lf 15703900171) (lf 7969741119849947774998) (lf 1597575)) (node (lf 29140078338053) (lf 17047437340) (lf 29140078338053) (lf 29140078338053)) (node (lf 7449731147) (lf 1008916274136924232) (lf 7449731147) (lf 7449731147)) (node (lf 3326211) (lf 5903651732698609958920) (lf 3326211) (lf 3326211))) (node (node (lf 112159649513604) (lf 136347495596043) (lf 855785095008075808) (lf 112159649513604)) (node (lf 12819226791) (lf 131948912230444) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348809) (lf 139653009899604) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522869) (lf 7674728314962298044424) (lf 3522869) (lf 3522869))) (node (node (lf 83572884127876) (lf 139648177635352) (lf 1071957878195994672) (lf 83572884127876)) (node (lf 17114325167) (lf 131948912214068) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 1144046262049177700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162479) (lf 7453250294686092181516) (lf 3162479) (lf 3162479))) (node (node (lf 981871590588432522) (lf 15703834652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 40136939708425) (lf 918844280247222336) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 114361021104176) (lf 140203907735783) (lf 140203907735783)) (node (lf 3489890315) (lf 7305658332095684329492) (lf 3489890315) (lf 3489890315)))) (node (node (node (lf 9463472261) (lf 128655075369014) (lf 7305766419586253045782) (lf 9463472261)) (node (lf 12282290339) (lf 100059182432300) (lf 12282290339) (lf 12282290339)) (node (lf 53331750395977) (lf 1144037464076976200) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 8191075019440519381000) (lf 3162383) (lf 3162383))) (node (node (lf 1695903) (lf 1026943869403299936) (lf 7305676355290286866468) (lf 1695903)) (node (lf 1499315) (lf 136355146301484) (lf 1499315) (lf 1499315)) (node (lf 103972048137830297584173080) (lf 126458467762262) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3227975) (lf 6124985642184786214924) (lf 3227975) (lf 3227975))) (node (node (lf 100615985504407) (lf 1144014371111223320) (lf 909831590682116158) (lf 100615985504407)) (node (lf 14161584323) (lf 136354072559668) (lf 14161584323) (lf 14161584323)) (node (lf 23891583012) (lf 122054918258696) (lf 23891583012) (lf 23891583012)) (node (lf 3424633) (lf 7305793435686459179020) (lf 3424633) (lf 3424633))) (node (node (lf 6375596059) (lf 900819985864507420) (lf 6375596059) (lf 6375596059)) (node (lf 114912455598217) (lf 123151745450048) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723713616) (lf 130855172161606) (lf 202317723713616) (lf 202317723713616)) (node (lf 136348502523932) (lf 882806691967041556) (lf 136348502523932) (lf 136348502523932)))) (node (node (node (lf 1237127) (lf 109960223162440) (lf 7231844337501482516506) (lf 1237127)) (node (lf 828759099600830600) (lf 112155286831148) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 123709085556881) (lf 139651667624012) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162395) (lf 8191102041038283653128) (lf 3162395) (lf 3162395))) (node (node (lf 11879456909) (lf 128658296324107) (lf 8191327236412815376420) (lf 11879456909)) (node (lf 135802102669463) (lf 14630256692) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489244826) (lf 136355146301526) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178833) (lf 7231799293808627335180) (lf 3178833) (lf 3178833))) (node (node (lf 48930482233353) (lf 128653061685272) (lf 999913478834339920) (lf 48930482233353)) (node (lf 55530505150469) (lf 136355146301492) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892581) (lf 108861583835156) (lf 1892581) (lf 1892581)) (node (lf 9060384779) (lf 7969669061156398088212) (lf 9060384779) (lf 9060384779))) (node (node (lf 53330676293663) (lf 1026930672914726940) (lf 53330676293663) (lf 53330676293663)) (node (lf 129207314784459) (lf 15705260096) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114800375) (lf 7453115184498247565320) (lf 17114800375) (lf 17114800375)) (node (lf 14630092807) (lf 7674737328758622568468) (lf 14630092807) (lf 14630092807))))) (node (node (node (node (lf 548875) (lf 9060384820) (lf 7674566193072293806102) (lf 548875)) (node (lf 2886000675) (lf 17046339612) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 140204243271870) (lf 6051207670890045292552) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1400971) (lf 1080976069815566412) (lf 6494001599448057430048) (lf 1400971)) (node (lf 3154468903) (lf 5772050476) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 17046356052) (lf 52232775721031) (lf 52232775721031)) (node (lf 3391789) (lf 936849886690279432) (lf 3391789) (lf 3391789))) (node (node (lf 15944596496403) (lf 1080947480969052184) (lf 7305703380186586021930) (lf 15944596496403)) (node (lf 12819259547) (lf 1008918473160097844) (lf 12819259547) (lf 12819259547)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 3440993) (lf 7453205258689818394636) (lf 3440993) (lf 3440993))) (node (node (lf 6789122479188201341064) (lf 1144050654995480600) (lf 8781623065464292442182) (lf 6789122479188201341064)) (node (lf 98530627489893313900199942) (lf 1035927976699150390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 108862657576996) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 1008889885857349643) (lf 6125057704176870785044) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 1597603) (lf 136348502523956) (lf 7231916392896497319958) (lf 1597603)) (node (lf 10773348923200854310916) (lf 139653009899548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448523) (lf 1117002666804428872) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 7969687068957837836296) (lf 3514795) (lf 3514795))) (node (node (lf 647215) (lf 123154362794070) (lf 972878685319921696) (lf 647215)) (node (lf 1450033) (lf 125358956118060) (lf 1450033) (lf 1450033)) (node (lf 48934106505241) (lf 1117018059967332436) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277119) (lf 7969885227341442498568) (lf 3277119) (lf 3277119))) (node (node (lf 10000416900) (lf 83568521281560) (lf 7674728336952530599984) (lf 10000416900)) (node (lf 1144019320927797406) (lf 123151745466420) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123709957996704) (lf 1144046262183395430) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309935) (lf 7305703363693911605260) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 100059182432284) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852101) (lf 128656282812480) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994799) (lf 13289062470) (lf 131407411994799) (lf 131407411994799)) (node (lf 109960223064092) (lf 8781397857995132813332) (lf 109960223064092) (lf 109960223064092)))) (node (node (node (lf 11074117765) (lf 139650191646774) (lf 7674728322658879438870) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 14630158380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843385361) (lf 1117021363871088712) (lf 62127843385361) (lf 62127843385361)) (node (lf 3293455) (lf 828752500516749320) (lf 3293455) (lf 3293455))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 882806693040783396) (lf 1140957193)) (node (lf 1466515) (lf 100059853537332) (lf 1466515) (lf 1466515)) (node (lf 136903761928345) (lf 1026943867054456918) (lf 136903761928345) (lf 136903761928345)) (node (lf 3408201) (lf 7305577262904345001996) (lf 3408201) (lf 3408201))) (node (node (lf 819742003801809030) (lf 1116976278525181976) (lf 936856486981271620) (lf 819742003801809030)) (node (lf 15235342531) (lf 1080987063388209204) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 96766418878476) (lf 15369543845) (lf 15369543845)) (node (lf 3539321) (lf 8191246158425383026700) (lf 3539321) (lf 3539321))) (node (node (lf 10805829787) (lf 128655074705436) (lf 10805829787) (lf 10805829787)) (node (lf 119311039013001) (lf 131948912214080) (lf 119311039013001) (lf 119311039013001)) (node (lf 16175194321) (lf 122060286967896) (lf 16175194321) (lf 16175194321)) (node (lf 3490021387) (lf 972878684514615316) (lf 3490021387) (lf 3490021387)))) (node (node (node (lf 9739988966106397196292) (lf 119860190339144) (lf 7305649328194964455450) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 123151745286188) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 128657491853388) (lf 132506252353681) (lf 132506252353681)) (node (lf 3391773) (lf 7231889363602151653384) (lf 3391773) (lf 3391773))) (node (node (lf 11879587985) (lf 1117019159478976523) (lf 891813892429758502) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 131948912050228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 139654620708950) (lf 1826911) (lf 1826911)) (node (lf 3391829) (lf 7969669056758351577100) (lf 3391829) (lf 3391829))) (node (node (lf 101715094462613) (lf 1008889885857857560) (lf 7305793463174249873470) (lf 101715094462613)) (node (lf 112713432342661) (lf 139654620708916) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081637) (lf 87970996813846) (lf 16712081637) (lf 16712081637)) (node (lf 126452897726475) (lf 828747003763834900) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 35736342700049) (lf 139651399090204) (lf 35736342700049) (lf 35736342700049)) (node (lf 8634004080183119200394) (lf 128657893621824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 5534689829625983565832) (lf 16577781943) (lf 16577781943)) (node (lf 125351036813323) (lf 8191264177221939052564) (lf 125351036813323) (lf 125351036813323))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630158343) (lf 6272631657866327261206) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 126450683002908) (lf 15235063971) (lf 15235063971)) (node (lf 114362968211596) (lf 119860189888584) (lf 114362968211596) (lf 114362968211596)) (node (lf 3162371) (lf 828744803935240200) (lf 3162371) (lf 3162371))) (node (node (lf 42334217805837) (lf 125353386082388) (lf 7674593220167616217120) (lf 42334217805837)) (node (lf 7449468967) (lf 126450682986540) (lf 7449468967) (lf 7449468967)) (node (lf 1540282755513507910) (lf 15705260116) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3522861) (lf 7231979435594699227144) (lf 3522861) (lf 3522861))) (node (node (lf 46731190542357) (lf 83567179038744) (lf 7453376411968333201450) (lf 46731190542357)) (node (lf 35738356211759) (lf 1117004865827602484) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315920) (lf 9150621011627589025888) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539297) (lf 828752500785184780) (lf 3539297) (lf 3539297))) (node (node (lf 7969822190145161576584) (lf 109955994976284) (lf 8781623070961850581072) (lf 7969822190145161576584)) (node (lf 927851487757353094) (lf 1117012566570106934) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503521126143398363182) (lf 12349390886) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1035911484024225803) (lf 7231862348601457147924) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 1409359877) (lf 17046077451) (lf 882806692101259286) (lf 1409359877)) (node (lf 1368103) (lf 1117018059967332380) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 128657491820616) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 6493974564656153624584) (lf 3227913) (lf 3227913))) (node (node (lf 1433745) (lf 136348502523990) (lf 7674728328156437577760) (lf 1433745)) (node (lf 62126769446957) (lf 17047437356) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332377) (lf 139653412601940) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440961) (lf 8781559980984648679432) (lf 3440961) (lf 3440961))) (node (node (lf 47832447000599) (lf 1026904284635496472) (lf 7969885249331675054128) (lf 47832447000599)) (node (lf 1441187619047604256) (lf 131948912230452) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 1144050660901060720) (lf 15369789603) (lf 15369789603)) (node (lf 3441009) (lf 882806691430170636) (lf 3441009) (lf 3441009))) (node (node (lf 1279038238836817932) (lf 5637570588) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12101460473106039095364) (lf 112155823800384) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773452463) (lf 15973417070) (lf 140203773452463) (lf 140203773452463)) (node (lf 123154362794012) (lf 828759098391920660) (lf 123154362794012) (lf 123154362794012)))) (node (node (node (lf 13221798021) (lf 9060401216) (lf 7969885235038023893014) (lf 13221798021)) (node (lf 1368201) (lf 15703900204) (lf 1368201) (lf 1368201)) (node (lf 101553901350691461298487312) (lf 1144050658216706120) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162391) (lf 6494001586253917896712) (lf 3162391) (lf 3162391))) (node (node (lf 2214731785) (lf 1035953265466703883) (lf 1071957877390688292) (lf 2214731785)) (node (lf 169328347742228) (lf 1008906378532012084) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354006106264) (lf 1117015860944044118) (lf 136354006106264) (lf 136354006106264)) (node (lf 3195211) (lf 8781316788803793485836) (lf 3195211) (lf 3195211))) (node (node (lf 13745439023113) (lf 981894680130682904) (lf 909835988728627270) (lf 13745439023113)) (node (lf 1613893) (lf 128658162090036) (lf 1613893) (lf 1613893)) (node (lf 196819964190790) (lf 114358605185036) (lf 196819964190790) (lf 196819964190790)) (node (lf 3383707) (lf 6051207677487115059220) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 125351036977180) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 125351037157440) (lf 1663051) (lf 1663051)) (node (lf 132507124760752) (lf 5682227753418909384712) (lf 132507124760752) (lf 132507124760752)) (node (lf 109960223064108) (lf 7674701299961603538964) (lf 109960223064108) (lf 109960223064108)))) (node (node (node (lf 9740205143287027277830) (lf 1035937872303685643) (lf 891813891624452122) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 918844280247222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 9150611993433217990732) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3522845) (lf 7010555456314998652936) (lf 3522845) (lf 3522845))) (node (node (lf 1543675923) (lf 136355146301451) (lf 999900283486847014) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 109956800512052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393488019486) (lf 1117015867520909408) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3539285) (lf 828747003226963980) (lf 3539285) (lf 3539285))) (node (node (lf 119307280507017) (lf 139648177979416) (lf 7674737355146901635140) (lf 119307280507017)) (node (lf 8412634141899923931268) (lf 139650191065142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876169) (lf 114359276273686) (lf 1876169) (lf 1876169)) (node (lf 17046757387) (lf 7969687075554907602964) (lf 17046757387) (lf 17046757387))) (node (node (lf 87046200935750735069642768) (lf 128656551280668) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921925) (lf 1080989262411497536) (lf 44535388921925) (lf 44535388921925)) (node (lf 3080313) (lf 6124985639985762959368) (lf 3080313) (lf 3080313)) (node (lf 131948911886347) (lf 8781587009179482718228) (lf 131948911886347) (lf 131948911886347))))) (node (node (node (node (lf 1335429) (lf 126452897726516) (lf 7969732112650693017622) (lf 1335429)) (node (lf 8338730055520019054755) (lf 126458467762204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 1080973869248577608) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 7674521149379438624776) (lf 3227907) (lf 3227907))) (node (node (lf 112709673787525) (lf 15704162315) (lf 7305703374689027883040) (lf 112709673787525)) (node (lf 16040468655) (lf 17046339628) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 1026943867054456916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391797) (lf 8191210127429340741640) (lf 3391797) (lf 3391797))) (node (node (lf 46732801187861) (lf 119856968335384) (lf 891813893100847152) (lf 46732801187861)) (node (lf 1432179319744348190) (lf 123151745450036) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1585320401054597152) (lf 1144040764490956900) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506533) (lf 7305658327697637818380) (lf 3506533) (lf 3506533))) (node (node (lf 10404098780955983101962) (lf 14630092828) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1035941177349128326) (lf 8855473083357955145782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090855) (lf 118758665027626) (lf 132507192090855) (lf 132507192090855)) (node (lf 139648178380824) (lf 6272640663966070390804) (lf 139648178380824) (lf 139648178380824)))) (node (node (node (lf 2483134469) (lf 100064618512438) (lf 972878684648833046) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 136355146301468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 8412724213885960978504) (lf 16040714439) (lf 16040714439)) (node (lf 3195149) (lf 7305631303900850290696) (lf 3195149) (lf 3195149))) (node (node (lf 1302663) (lf 126458468032614) (lf 7969930276531855818784) (lf 1302663)) (node (lf 11216124835161333678096) (lf 139653009899564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769417) (lf 1117024657037197396) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 8191327221019652587528) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 1116976278525083672) (lf 8191327243009885143088) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 125358956118068) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 12349145096) (lf 15772442787) (lf 15772442787)) (node (lf 3539313) (lf 972878683977744396) (lf 3539313) (lf 3539313))) (node (node (lf 4228128799) (lf 15703900188) (lf 4228128799) (lf 4228128799)) (node (lf 13490512069) (lf 128656551280704) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762097385646) (lf 118760409858116) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 126450682527755) (lf 7674638249566820237332) (lf 126450682527755) (lf 126450682527755)))) (node (node (node (lf 188423) (lf 136348502523968) (lf 8191327228716233981974) (lf 188423)) (node (lf 1351817) (lf 900819985864507436) (lf 1351817) (lf 1351817)) (node (lf 123709085573321) (lf 1035940071327039564) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293463) (lf 7305658325498614562824) (lf 3293463) (lf 3293463))) (node (node (lf 5436088337) (lf 1080989262411497483) (lf 7674728330355460833316) (lf 5436088337)) (node (lf 170428463505430) (lf 109955995140148) (lf 170428463505430) (lf 170428463505430)) (node (lf 122610245066907) (lf 1117018059967332438) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391821) (lf 6124994649384040972300) (lf 3391821) (lf 3391821))) (node (node (lf 48929945346057) (lf 1144024266716020760) (lf 1071965575314260038) (lf 48929945346057)) (node (lf 55530505183301) (lf 128658296324148) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 87970862596116) (lf 16040911047) (lf 16040911047)) (node (lf 100064618266635) (lf 7231799298206673846292) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 14966579351) (lf 109956800512028) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 136347495612480) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795)) (node (lf 5637505035) (lf 7969876226739257507860) (lf 5637505035) (lf 5637505035)))) (node (node (node (lf 7379382255801213173892) (lf 1117002667811340360) (lf 7969885237237047148570) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 1080973869248479276) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 1144050658485141580) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 7674638242969750470664) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 139654620708875) (lf 7969876236634862157862) (lf 10403094675)) (node (lf 136901614297241) (lf 1026930672914726964) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862863) (lf 1117018066544164964) (lf 140202833862863) (lf 140202833862863)) (node (lf 3539287) (lf 7969687071156861091852) (lf 3539287) (lf 3539287))) (node (node (lf 119307817394325) (lf 8412724187497681911832) (lf 8191291225207982391364) (lf 119307817394325)) (node (lf 1630279) (lf 1053952276181876790) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 108861986488346) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 83571943833624) (lf 828750302298767380) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 88521290481808) (lf 5772050460) (lf 88521290481808) (lf 88521290481808)) (node (lf 1495239061920104516) (lf 139653412601920) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130745) (lf 7305577260705321746440) (lf 16712130745) (lf 16712130745)) (node (lf 17046011915) (lf 8191048005539336503318) (lf 17046011915) (lf 17046011915)))))) (node (node (node (node (node (lf 548869) (lf 112159246352436) (lf 7010483406417541988374) (lf 548869)) (node (lf 123156108083344) (lf 15704162332) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912724082885) (lf 981896882375196744) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204310257855) (lf 8781316786604770230280) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 614411) (lf 1026932874287022156) (lf 7010501426313609642016) (lf 614411)) (node (lf 3288719399) (lf 1008918473160097836) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522401300) (lf 15704178772) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260711) (lf 882806691161735176) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 83568521084952) (lf 8191327237512327004198) (lf 14161207443)) (node (lf 1564827) (lf 112155823800372) (lf 1564827) (lf 1564827)) (node (lf 9371954918371161129118) (lf 139654621511800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3318163) (lf 828750301761896460) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394313) (lf 1144039659879039000) (lf 7969930297422576746566) (lf 119307817394313)) (node (lf 56630687899719) (lf 128655074951222) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 108862389141536) (lf 130857656139946) (lf 130857656139946)) (node (lf 83571944095768) (lf 7969714097152671875092) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 1597579) (lf 15704612916) (lf 6494019608349008805910) (lf 1597579)) (node (lf 55528894341157) (lf 1026943867054456860) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 1026930672914841672) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 828747002958528520) (lf 3350935) (lf 3350935))) (node (node (lf 647185) (lf 17046339591) (lf 882806692772347936) (lf 647185)) (node (lf 16040452263) (lf 136347495612460) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769431) (lf 1035953265466703956) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359031) (lf 7969876220142187741192) (lf 3359031) (lf 3359031))) (node (node (lf 83572884127876) (lf 83567179104280) (lf 7305766433879904206896) (lf 83572884127876)) (node (lf 17114325151) (lf 136347495596084) (lf 17114325151) (lf 17114325151)) (node (lf 123709958062288) (lf 1144050660095754340) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211631) (lf 7674611223571009454092) (lf 3211631) (lf 3211631))) (node (node (lf 18143888236565) (lf 131948911886364) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 109956800512064) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203907735759) (lf 118759067680816) (lf 140203907735759) (lf 140203907735759)) (node (lf 100064618266652) (lf 7453232284685629177876) (lf 100064618266652) (lf 100064618266652)))) (node (node (node (lf 10000343173) (lf 128655075401782) (lf 7969849206241004863510) (lf 10000343173)) (node (lf 15503515811) (lf 109955995041836) (lf 15503515811) (lf 15503515811)) (node (lf 62127843418185) (lf 1053967670552854600) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 8781370829800298774536) (lf 3211535) (lf 3211535))) (node (node (lf 1695919) (lf 1035951068658057312) (lf 828759099465662500) (lf 1695919)) (node (lf 12282388643) (lf 17047568428) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930377) (lf 15705260118) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260743) (lf 6493920523659648335884) (lf 3260743) (lf 3260743))) (node (node (lf 6715326495144419672198) (lf 900803493190172696) (lf 972881985465417790) (lf 6715326495144419672198)) (node (lf 15235326147) (lf 17047437364) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 81373255860236) (lf 195719848296484) (lf 195719848296484)) (node (lf 3449251) (lf 7453376395475658784780) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 100061195714588) (lf 4228112407) (lf 4228112407)) (node (lf 14564270277) (lf 125351037141056) (lf 14564270277) (lf 14564270277)) (node (lf 202317723713584) (lf 118760812511306) (lf 202317723713584) (lf 202317723713584)) (node (lf 136347495137291) (lf 891813891221798932) (lf 136347495137291) (lf 136347495137291)))) (node (node (node (lf 1368199) (lf 109960223178824) (lf 7305631313796454940698) (lf 1368199)) (node (lf 1400875) (lf 5637668908) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 1080976068271849548) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195163) (lf 8781397851398063046664) (lf 3195163) (lf 3195163))) (node (node (lf 14026940557) (lf 1080990363466727526) (lf 7305703377987562766374) (lf 14026940557)) (node (lf 105015642841239) (lf 123151745286196) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489179290) (lf 17047568470) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244369) (lf 7305586270103599759372) (lf 3244369) (lf 3244369))) (node (node (lf 10330573015638421454868) (lf 1080947480969510936) (lf 999917876880851032) (lf 10330573015638421454868)) (node (lf 97926090784102505085681668) (lf 17047568436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974503) (lf 114359142055956) (lf 1974503) (lf 1974503)) (node (lf 9060401163) (lf 8191029990041315360788) (lf 9060401163) (lf 9060401163))) (node (node (lf 35736342732825) (lf 128656282812444) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314800843) (lf 136354072559680) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 7674476113383164837896) (lf 16712130743) (lf 16712130743)) (node (lf 123154362794028) (lf 7969885233938512265236) (lf 123154362794028) (lf 123154362794028))))) (node (node (node (node (lf 286739) (lf 5637570571) (lf 7969714098252183502870) (lf 286739)) (node (lf 11208532131) (lf 14630436892) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260804) (lf 9150503904843137646664) (lf 114362968260804) (lf 114362968260804)) (node (lf 140204243140798) (lf 6124994647185017716744) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1663115) (lf 1117004865827602443) (lf 828753601639006240) (lf 1663115)) (node (lf 4228243499) (lf 14630420524) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 123159932829780) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440941) (lf 972878683709308936) (lf 3440941) (lf 3440941))) (node (node (lf 29139004465171) (lf 1116976278524887064) (lf 891813892698193962) (lf 29139004465171)) (node (lf 12819194011) (lf 1026932871938015284) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018385) (lf 9150612004428334268512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473761) (lf 7674566187574735667212) (lf 3473761) (lf 3473761))) (node (node (lf 7969714099905612644488) (lf 3490021404) (lf 8191291228506517274698) (lf 7969714099905612644488)) (node (lf 98531217785703672605851654) (lf 128655074967606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999)) (node (lf 1026904286984699928) (lf 6272631656766815633428) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 7158066364012550996100) (lf 136347495333899) (lf 7305703369191469744150) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 1035953265466703900) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 139651399204936) (lf 14027448519) (lf 14027448519)) (node (lf 3547567) (lf 6051252706886319079432) (lf 3547567) (lf 3547567))) (node (node (lf 81605370723245044590002182) (lf 126452897726550) (lf 999900283084193824) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 126458467762220) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882073) (lf 139653278367828) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309887) (lf 8191246156226359771144) (lf 3309887) (lf 3309887))) (node (node (lf 10201768068) (lf 83568655499288) (lf 7969876242132420296752) (lf 10201768068)) (node (lf 35738356162593) (lf 125351037157428) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709555343520) (lf 1144050660229972070) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342703) (lf 7674638245168773726220) (lf 3342703) (lf 3342703))) (node (node (lf 10477894764999764770828) (lf 4295393308) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535120437257) (lf 1080973869248479296) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485263) (lf 13960151120) (lf 140203773485263) (lf 140203773485263)) (node (lf 112159246352412) (lf 6494019607249497178132) (lf 112159246352412) (lf 112159246352412)))) (node (node (node (lf 13221601413) (lf 109960223064128) (lf 7969876227838769135638) (lf 13221601413)) (node (lf 1368229) (lf 123151745187884) (lf 1368229) (lf 1368229)) (node (lf 62128917192721) (lf 139653681840200) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326223) (lf 7010501413119470108680) (lf 3326223) (lf 3326223))) (node (node (lf 2214731789) (lf 1117015860944044043) (lf 891813892295540772) (lf 2214731789)) (node (lf 20669964324) (lf 900819985864507444) (lf 20669964324) (lf 20669964324)) (node (lf 136354476007624) (lf 1035951066443415638) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457353) (lf 7453151215494289850380) (lf 3457353) (lf 3457353))) (node (node (lf 819742003734659206) (lf 139648177799192) (lf 972885284000301124) (lf 819742003734659206)) (node (lf 14161633475) (lf 1117015860944044084) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 12349177868) (lf 125909249589412) (lf 125909249589412)) (node (lf 3187075) (lf 7969930265536739541004) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 109955995140124) (lf 10805829783) (lf 10805829783)) (node (lf 14027399305) (lf 136347495596096) (lf 14027399305) (lf 14027399305)) (node (lf 16175194289) (lf 130856380121176) (lf 16175194289) (lf 16175194289)) (node (lf 100064618266668) (lf 999900282278887444) (lf 100064618266668) (lf 100064618266668)))) (node (node (node (lf 79791760533807327459983364) (lf 1008916276754251848) (lf 7305676349792728727578) (lf 79791760533807327459983364)) (node (lf 15771984035) (lf 15703998508) (lf 15771984035) (lf 15771984035)) (node (lf 8855446076609906966728) (lf 1053965471798001740) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3440925) (lf 7453250292487068925960) (lf 3440925) (lf 3440925))) (node (node (lf 14027071633) (lf 139653412872294) (lf 909828290939273254) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 136347495432244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 1026943874973335648) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424597) (lf 8191029985643268849676) (lf 3424597) (lf 3424597))) (node (node (lf 119307280507029) (lf 1026904284635775000) (lf 7674737351848366751806) (lf 119307280507029)) (node (lf 125907840311429) (lf 100061195796534) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175112393) (lf 91269531746326) (lf 16175112393) (lf 16175112393)) (node (lf 15704580107) (lf 7231817312605183361044) (lf 15704580107) (lf 15704580107))) (node (node (lf 53330676293657) (lf 112155823800348) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478226456714) (lf 1117015860944044096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144050661371723958) (lf 5682263782215928414216) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 126450682658827) (lf 8781559987581718446100) (lf 126450682658827) (lf 126450682658827))))) (node (node (node (node (lf 1106053) (lf 14630838324) (lf 6493992586751244533782) (lf 1106053)) (node (lf 11476983971) (lf 136347495612444) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1008916274136907848) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 125353654517844) (lf 7969741125347505913888) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 15704162348) (lf 7449600047) (lf 7449600047)) (node (lf 1540282755513507862) (lf 131956025983060) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3178801) (lf 7453340364479616499720) (lf 3178801) (lf 3178801))) (node (node (lf 29138736029701) (lf 900803493190008856) (lf 7674737340853250474026) (lf 29138736029701)) (node (lf 35738356211743) (lf 139651667558452) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457315872) (lf 1117021365481701472) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391845) (lf 6494001588452941152268) (lf 3391845) (lf 3391845))) (node (node (lf 7969822190145161560200) (lf 112155286667292) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8486430125394151096454) (lf 8486511180285328752694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1648379043718479918) (lf 108862791794726) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 1080947482513244184) (lf 7305649324896429572116) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 2483101701) (lf 100064618348598) (lf 891813891356016662) (lf 2483101701)) (node (lf 30239724199971) (lf 139653278367772) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966972619) (lf 1080983770759037000) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 828750301493461000) (lf 3260681) (lf 3260681))) (node (node (lf 1695889) (lf 17046757462) (lf 7674737335355692335136) (lf 1695889)) (node (lf 62126769446929) (lf 128657893621804) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426865737) (lf 131957099724884) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473729) (lf 7969930263337716285448) (lf 3473729) (lf 3473729))) (node (node (lf 47832446984211) (lf 1035911484024455192) (lf 7969903263730184568880) (lf 47832446984211)) (node (lf 175926222913568) (lf 136347495612468) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 81372987424776) (lf 15772475619) (lf 15772475619)) (node (lf 3457393) (lf 891813890684928012) (lf 3457393) (lf 3457393))) (node (node (lf 1279039888305586188) (lf 14630158364) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12101460473106039095304) (lf 112155958018112) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9372026984762366017742) (lf 118760007204926) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 125351036682247) (lf 7231916391796985692180) (lf 125351036682247) (lf 125351036682247)))) (node (node (node (lf 7231862348606289805445) (lf 125353386082368) (lf 7969903249436533407766) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 131948911951916) (lf 12416589989) (lf 12416589989)) (node (lf 114912858317001) (lf 112155958083660) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211543) (lf 828753600028393480) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 128658162376804) (lf 7305766427282834440228) (lf 3288473609)) (node (lf 1499191) (lf 1026920777309929524) (lf 1499191) (lf 1499191)) (node (lf 1117015867454455960) (lf 139653009899606) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3244363) (lf 5682272791614206427148) (lf 3244363) (lf 3244363))) (node (node (lf 48929945346069) (lf 8265042148516679974936) (lf 936857586492899398) (lf 48929945346069)) (node (lf 55530236715075) (lf 1080989262411497524) (lf 55530236715075) (lf 55530236715075)) (node (lf 196819964190758) (lf 118756651761676) (lf 196819964190758) (lf 196819964190758)) (node (lf 83571943604235) (lf 6124994653782087483412) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 12819095707) (lf 15703998492) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 126450683002944) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 5903588682303826657288) (lf 2023651) (lf 2023651)) (node (lf 109955994976267) (lf 7305793440084505690132) (lf 109955994976267) (lf 109955994976267)))) (node (node (node (lf 10268778629) (lf 128656283328584) (lf 909828290133966874) (lf 10268778629)) (node (lf 24741897609229) (lf 109956800512044) (lf 24741897609229) (lf 24741897609229)) (node (lf 8855446076609906933904) (lf 9150621000632472748108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178785) (lf 7231916385199915925512) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 1117024658043895920) (lf 8191210143922015158310) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 109956934729780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 1035953273251348580) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359063) (lf 7231817308207136849932) (lf 3359063) (lf 3359063))) (node (node (lf 119309428007063) (lf 1026940572009267224) (lf 7969885260326791331908) (lf 119309428007063)) (node (lf 1026930679425286276) (lf 900819986669961270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040049) (lf 118757322850326) (lf 2040049) (lf 2040049)) (node (lf 83571943637016) (lf 6051252713483388846100) (lf 83571943637016) (lf 83571943637016))) (node (node (lf 87046201075363972919787536) (lf 1080976068271767580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921869) (lf 1117018059967332416) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924184) (lf 6493920521460625080328) (lf 25233924184) (lf 25233924184)) (node (lf 136348502523948) (lf 8191327227616722354196) (lf 136348502523948) (lf 136348502523948))))) (node (node (node (node (lf 1597573) (lf 126450682724363) (lf 828753600967917590) (lf 1597573)) (node (lf 1351717) (lf 15705260060) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1117002666804412488) (lf 7449747535) (lf 7449747535)) (node (lf 3260675) (lf 7969669054559328321544) (lf 3260675) (lf 3260675))) (node (node (lf 79174300680324) (lf 131950455947348) (lf 7674638256163890004000) (lf 79174300680324)) (node (lf 11745452199) (lf 14630436908) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 128657893621844) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424565) (lf 8781505937789120135176) (lf 3424565) (lf 3424565))) (node (node (lf 46732801122309) (lf 1008889885857513496) (lf 936849889374634032) (lf 46732801122309)) (node (lf 12819292335) (lf 125351037141044) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 1117021365750136932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539301) (lf 7674593209172499939340) (lf 3539301) (lf 3539301))) (node (node (lf 1270031589404983306) (lf 123151745122332) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1646665) (lf 1080992565644099638) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 12349472816) (lf 140203907735787) (lf 140203907735787)) (node (lf 9060057116) (lf 6494001592850987663380) (lf 9060057116) (lf 9060057116)))) (node (node (node (lf 4630618117) (lf 100064618528822) (lf 999900282413105174) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 17047568412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 1053965471529566280) (lf 16040845519) (lf 16040845519)) (node (lf 3244301) (lf 7453205256490795139080) (lf 3244301) (lf 3244301))) (node (node (lf 1433735) (lf 126458467762187) (lf 7305658340891777351716) (lf 1433735)) (node (lf 16174686383) (lf 1117018059967332396) (lf 16174686383) (lf 16174686383)) (node (lf 53332287234073) (lf 139654083772500) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178821) (lf 8781623031379431981064) (lf 3178821) (lf 3178821))) (node (node (lf 84023517546404981246148614) (lf 139648177700888) (lf 8781623053369664536624) (lf 84023517546404981246148614)) (node (lf 5033746499) (lf 126458467762228) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 108860778528776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3252619) (lf 999900281742016524) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 131948911951900) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013063) (lf 1117004865827602496) (lf 119311039013063) (lf 119311039013063)) (node (lf 9372022478413690945710) (lf 111063962566726) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 15704580124) (lf 7969786154746709934100) (lf 15704580124) (lf 15704580124)))) (node (node (node (lf 319495) (lf 136347495432203) (lf 8781623039076013375510) (lf 319495)) (node (lf 1515697) (lf 100061195714604) (lf 1515697) (lf 1515697)) (node (lf 123709085556937) (lf 128656551346252) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326231) (lf 7453232278088559411208) (lf 3326231) (lf 3326231))) (node (node (lf 5436219409) (lf 1117018060974129252) (lf 7674737337554715590692) (lf 5436219409)) (node (lf 170427993604118) (lf 112155286831156) (lf 170427993604118) (lf 170427993604118)) (node (lf 122610245001371) (lf 139653278367830) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440973) (lf 6272568601973985820684) (lf 3440973) (lf 3440973))) (node (node (lf 18143619751945) (lf 83568655761432) (lf 936859785516154954) (lf 18143619751945)) (node (lf 55531042054213) (lf 1117019159478976564) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 96766955749396) (lf 16577781927) (lf 16577781927)) (node (lf 9060220939) (lf 7305586274501646270484) (lf 9060220939) (lf 9060220939))) (node (node (lf 14966841503) (lf 109956934729756) (lf 14966841503) (lf 14966841503)) (node (lf 129206509478091) (lf 17046356032) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763)) (node (lf 9328820268) (lf 8191237155624174780436) (lf 9328820268) (lf 9328820268)))) (node (node (node (lf 1138699) (lf 1117002666804314123) (lf 6125057710773940551712) (lf 1138699)) (node (lf 1351104630041640972) (lf 1117002666804314156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119860928987282) (lf 14630436948) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195173) (lf 7969786148149640167432) (lf 3195173) (lf 3195173))) (node (node (lf 12013707411) (lf 83565836730392) (lf 8191237165519779430438) (lf 12013707411)) (node (lf 16711622809) (lf 128656282812468) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862815) (lf 139653279334500) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342681) (lf 8191048000041778364428) (lf 3342681) (lf 3342681))) (node (node (lf 101715094446217) (lf 9150593950447406153752) (lf 8191327254005001420868) (lf 101715094446217)) (node (lf 47833655337027) (lf 1053954475205165110) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962059) (lf 118757591285786) (lf 131407411962059) (lf 131407411962059)) (node (lf 83572212269080) (lf 7231844334202947633172) (lf 83572212269080) (lf 83572212269080))) (node (node (lf 1008894837821472912) (lf 14630420508) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12248998395249496195084) (lf 136355146301504) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16711884985) (lf 7453151213295266594824) (lf 16711884985) (lf 16711884985)) (node (lf 100064618266676) (lf 6051252714582900473878) (lf 100064618266676) (lf 100064618266676)))))) (node (node (node (node (node (lf 155659) (lf 112155286732811) (lf 7231844335302459260950) (lf 155659)) (node (lf 2617548835) (lf 131948912214044) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082829) (lf 8265060189303468556360) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773386943) (lf 5682272789415183171592) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1155211) (lf 1026932871938015243) (lf 7231862355198526914592) (lf 1155211)) (node (lf 4228259887) (lf 1117004865827602476) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 131948912230484) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309863) (lf 891813890416492552) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 1026904284635299864) (lf 8781623047872106397734) (lf 7748434236364146507923)) (node (lf 1466539) (lf 112155958018100) (lf 1466539) (lf 1466539)) (node (lf 1144037465621381278) (lf 8486529217773582450784) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342687) (lf 7231844329804901122060) (lf 3342687) (lf 3342687))) (node (node (lf 119309428072601) (lf 1144040759390683160) (lf 8191291226307494019142) (lf 119309428072601)) (node (lf 56630687883331) (lf 1080963973643927606) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857655943338) (lf 118757993938976) (lf 130857655943338) (lf 130857655943338)) (node (lf 83571944112152) (lf 8191075026037589147668) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1335443) (lf 131950455947316) (lf 7231889371298733047830) (lf 1335443)) (node (lf 55528894275589) (lf 128657893621788) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 128656282927176) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 7453178234893030866952) (lf 3449251) (lf 3449251))) (node (node (lf 385055) (lf 17046757460) (lf 891813892027105312) (lf 385055)) (node (lf 16040583343) (lf 17046356012) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348761) (lf 128658162090068) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408183) (lf 8191237149027105013768) (lf 3408183) (lf 3408183))) (node (node (lf 10201768082) (lf 900803493190074392) (lf 7969849220534656024624) (lf 10201768082)) (node (lf 140200551833775) (lf 17046339636) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976446263456) (lf 1117021365884354662) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244399) (lf 828759097855049740) (lf 3244399) (lf 3244399))) (node (node (lf 18143888236557) (lf 136347495268380) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 109956934729792) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735727) (lf 122057602613296) (lf 140203907735727) (lf 140203907735727)) (node (lf 9060220956) (lf 7674593213570546450452) (lf 9060220956) (lf 9060220956)))) (node (node (node (lf 13221568645) (lf 1080963975187660854) (lf 8191210135125922136086) (lf 13221568645)) (node (lf 12282355879) (lf 112155286732844) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192781) (lf 9150611991234194735176) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 6272631650169745866760) (lf 3244303) (lf 3244303))) (node (node (lf 7600842271574581133446) (lf 1035951066443415563) (lf 7305703376888051138596) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 1117024657037197356) (lf 12282388627) (lf 12282388627)) (node (lf 123709622395033) (lf 136354072559702) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293511) (lf 828743704692031500) (lf 3293511) (lf 3293511))) (node (node (lf 711652314142883974) (lf 83568521379864) (lf 891820490707484740) (lf 711652314142883974)) (node (lf 13624729795) (lf 1026943867054456884) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 87970325725196) (lf 195719848296484) (lf 195719848296484)) (node (lf 3473785) (lf 7674737324360576057356) (lf 3473785) (lf 3473785))) (node (node (lf 6375596055) (lf 119858981683228) (lf 6375596055) (lf 6375596055)) (node (lf 119310502109321) (lf 126450682986560) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657386792661942320) (lf 122059347443786) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 17046757404) (lf 909828289731313684) (lf 17046757404) (lf 17046757404)))) (node (node (node (lf 1630343) (lf 119860189790215) (lf 7674566195271317061658) (lf 1630343)) (node (lf 10994466657705893576714) (lf 5771886636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353737) (lf 1117004865827684428) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244315) (lf 6494019600652427411464) (lf 3244315) (lf 3244315))) (node (node (lf 10805715081) (lf 1080990361923141643) (lf 7969786164642314584102) (lf 10805715081)) (node (lf 100617327796375) (lf 125351036977204) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410617757850) (lf 1117024657037197398) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342673) (lf 7453160222693544607756) (lf 3342673) (lf 3342673))) (node (node (lf 10330573015638421454856) (lf 1116976278525345816) (lf 1071975470918910040) (lf 10330573015638421454856)) (node (lf 125907840311491) (lf 1117024657037197364) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040039) (lf 118757188632596) (lf 2040039) (lf 2040039)) (node (lf 14630838283) (lf 8781325800401094754324) (lf 14630838283) (lf 14630838283))) (node (node (lf 53328528777241) (lf 1080973869248479260) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 1026943867054456896) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783975) (lf 7969624018563054534664) (lf 17114783975) (lf 17114783975)) (node (lf 123151745122315) (lf 8191246162823429537812) (lf 123151745122315) (lf 123151745122315))))) (node (node (node (node (lf 548883) (lf 9328820276) (lf 8191075027137100775446) (lf 548883)) (node (lf 11476967587) (lf 123151745466396) (lf 11476967587) (lf 11476967587)) (node (lf 114362968260748) (lf 1144026468960534600) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203706269886) (lf 6272568599774962565128) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1155085) (lf 9060401236) (lf 7231871362397781671968) (lf 1155085)) (node (lf 7449468971) (lf 123151745450028) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 125358956118100) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 999900281473581064) (lf 3457325) (lf 3457325))) (node (node (lf 46732801122323) (lf 139648177504280) (lf 7969849217236121141290) (lf 46732801122323)) (node (lf 104465551409306) (lf 128656551280692) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690018337) (lf 1144039664710877280) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490145) (lf 7969714092754625363980) (lf 3490145) (lf 3490145))) (node (node (lf 7969822190145161576596) (lf 100059182366748) (lf 8191327257303536304202) (lf 7969822190145161576596)) (node (lf 98531217821735768226848774) (lf 1026940574022533174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856897103) (lf 118758262374436) (lf 62129856897103) (lf 62129856897103)) (node (lf 1026904284635267083) (lf 6493992585651732906004) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 1089541) (lf 136348770959412) (lf 7674638250666331865110) (lf 1089541)) (node (lf 15369281669) (lf 128658162090012) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 1008926176720977992) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 6125039683181291503624) (lf 3178761) (lf 3178761))) (node (node (lf 1187975) (lf 126450683002891) (lf 1071957877122252832) (lf 1187975)) (node (lf 62126769446959) (lf 131956025983020) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 1080990361923141716) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 7674755336560062316552) (lf 3350935) (lf 3350935))) (node (node (lf 47830433718291) (lf 119856968400920) (lf 8191237171017337569328) (lf 47830433718291)) (node (lf 175926223028272) (lf 126450683002932) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 1117024664687673456) (lf 15772459235) (lf 15772459235)) (node (lf 3375473) (lf 8191147079233580695564) (lf 3375473) (lf 3375473))) (node (node (lf 1279039888305635348) (lf 109955995041820) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933166948361) (lf 1117002666804314176) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485231) (lf 14497022040) (lf 140203773485231) (lf 140203773485231)) (node (lf 9060384796) (lf 828755799856988180) (lf 9060384796) (lf 9060384796)))) (node (node (node (lf 11074183301) (lf 9060384832) (lf 8781532967083465801750) (lf 11074183301)) (node (lf 1450151) (lf 125351036878892) (lf 1450151) (lf 1450151)) (node (lf 101553310987325458780586000) (lf 9150666034429723279432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 7231862342004387381256) (lf 3178773) (lf 3178773))) (node (node (lf 3288473613) (lf 139653010219104) (lf 936849888569327652) (lf 3288473613)) (node (lf 20669964308) (lf 100061329932340) (lf 20669964308) (lf 20669964308)) (node (lf 123159866572952) (lf 128657893621846) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490121) (lf 7674512144379207122956) (lf 3490121) (lf 3490121))) (node (node (lf 1253401) (lf 900803493995544600) (lf 999906881764573252) (lf 1253401)) (node (lf 15235375299) (lf 139653009899572) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 8191327223218675843084) (lf 3219847) (lf 3219847))) (node (node (lf 12819112095) (lf 5637668892) (lf 12819112095) (lf 12819112095)) (node (lf 14564270217) (lf 17046339648) (lf 14564270217) (lf 14564270217)) (node (lf 132507191877809) (lf 5460866824533992112136) (lf 132507191877809) (lf 132507191877809)) (node (lf 9060220972) (lf 1071957876316946452) (lf 9060220972) (lf 9060220972)))) (node (node (node (lf 9740205138888510980100) (lf 1026930675263766600) (lf 7305703371390492999706) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 131948912050220) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8265082710607389065360) (lf 9150593979034708475980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473693) (lf 7674611221371986198536) (lf 3473693) (lf 3473693))) (node (node (lf 14027202705) (lf 139653412601867) (lf 936849888703545382) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 17046175796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001951) (lf 128657894621280) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473749) (lf 8781325796003048243212) (lf 3473749) (lf 3473749))) (node (node (lf 88520954929289) (lf 128653061701656) (lf 7969885257028256448574) (lf 88520954929289)) (node (lf 1026932878649893058) (lf 1035927976698970166) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1974501) (lf 12349259798) (lf 1974501) (lf 1974501)) (node (lf 131950455947275) (lf 7305604288900155785236) (lf 131950455947275) (lf 131950455947275))) (node (node (lf 53330676293649) (lf 1008918473160097820) (lf 53330676293649) (lf 53330676293649)) (node (lf 8634058124478159274122) (lf 1035953265466703936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039929) (lf 5903624711100845686792) (lf 2039929) (lf 2039929)) (node (lf 15703834631) (lf 7969930269934786052116) (lf 15703834631) (lf 15703834631))))) (node (node (node (node (lf 1138821) (lf 14630158347) (lf 7305649325995941199894) (lf 1138821)) (node (lf 12013887651) (lf 123159932829724) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1026930672914825288) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 7305586267904576503816) (lf 3195139) (lf 3195139))) (node (node (lf 81000833945388945089052676) (lf 126452897726548) (lf 8191102054232423186464) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 131948912214060) (lf 11879702699) (lf 11879702699)) (node (lf 1540279456911376406) (lf 136354072559700) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3211569) (lf 7674701293364533772296) (lf 3211569) (lf 3211569))) (node (node (lf 46730922074117) (lf 83568521216024) (lf 7969885246033140170794) (lf 46730922074117)) (node (lf 11732417495893667069982) (lf 5772050484) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457250336) (lf 139653682036832) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424613) (lf 828753600296828940) (lf 3424613) (lf 3424613))) (node (node (lf 1269787) (lf 5637505052) (lf 1269787) (lf 1269787)) (node (lf 1035937878814244998) (lf 1053965470321606710) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503521126143398363182) (lf 118758396592166) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 1080947480969019403) (lf 7674584206371291693076) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 4630585349) (lf 900819985864507399) (lf 909828289865531414) (lf 4630585349)) (node (lf 56628540137507) (lf 1117019159478976540) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714443) (lf 1117012567778066504) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 7010483398720960593928) (lf 3293449) (lf 3293449))) (node (node (lf 1302667) (lf 125358956118023) (lf 7969885240535582031904) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1080987063388209196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 136355146301524) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506497) (lf 8191291192222633558024) (lf 3506497) (lf 3506497))) (node (node (lf 47832447049751) (lf 128653061423128) (lf 7969930285327948841008) (lf 47832447049751)) (node (lf 1597507) (lf 17046356020) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 87970057289736) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 123151745187868) (lf 2214846491) (lf 2214846491)) (node (lf 12101460473106039078920) (lf 119860458258496) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9372026984762366017710) (lf 108864805060676) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 125351036682251) (lf 7305703368091958116372) (lf 125351036682251) (lf 125351036682251)))) (node (node (node (lf 1105927) (lf 125351036977163) (lf 7969930271034297679894) (lf 1105927)) (node (lf 1450149) (lf 136347495333932) (lf 1450149) (lf 1450149)) (node (lf 123709085573325) (lf 1008918473160163404) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227927) (lf 7010510420318724866056) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 128658162089995) (lf 7674701308757696561188) (lf 5435957257)) (node (lf 34638307581975) (lf 128655074705460) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454455960) (lf 1035953265466703958) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293515) (lf 5903633720499123699724) (lf 3293515) (lf 3293515))) (node (node (lf 18143619768329) (lf 1053952274168610840) (lf 972886383511928902) (lf 18143619768329)) (node (lf 55530505150531) (lf 1117018059967332404) (lf 55530505150531) (lf 55530505150531)) (node (lf 196819494158374) (lf 122055186694156) (lf 196819494158374) (lf 196819494158374)) (node (lf 9059926027) (lf 6493929535256949604372) (lf 9059926027) (lf 9059926027))) (node (node (lf 14966579355) (lf 136347495432220) (lf 14966579355) (lf 14966579355)) (node (lf 1486230763086635018) (lf 15704178752) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2023635) (lf 6051162634893771505672) (lf 2023635) (lf 2023635)) (node (lf 5637505031) (lf 7453367392674450538516) (lf 5637505031) (lf 5637505031)))) (node (node (node (lf 10268844169) (lf 128656283361352) (lf 7305793443383040573466) (lf 10268844169)) (node (lf 26941055082509) (lf 109956934729772) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609772716176) (lf 1117021364139524172) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3211553) (lf 7305703361494888349704) (lf 3211553) (lf 3211553))) (node (node (lf 1812127763) (lf 1117024657037197323) (lf 7305793449980110340134) (lf 1812127763)) (node (lf 12416639129) (lf 119860189790260) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862875) (lf 128658163056740) (lf 140202833862875) (lf 140202833862875)) (node (lf 3408215) (lf 7305604284502109274124) (lf 3408215) (lf 3408215))) (node (node (lf 88520954912905) (lf 1080983767537811480) (lf 8191246189211708604484) (lf 88520954912905)) (node (lf 1026932878448541828) (lf 900819986804178998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974473) (lf 93468823470106) (lf 1974473) (lf 1974473)) (node (lf 83571943768088) (lf 6125039689778361270292) (lf 83571943768088) (lf 83571943768088))) (node (node (lf 123705863954585) (lf 1117004865827602460) (lf 123705863954585) (lf 123705863954585)) (node (lf 42336231399437) (lf 139653278367808) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924184) (lf 828743704423596040) (lf 25233924184) (lf 25233924184)) (node (lf 136347495268363) (lf 5903651740395191353366) (lf 136347495268363) (lf 136347495268363))))) (node (node (node (node (lf 1204359) (lf 15703900167) (lf 7231871356900223533078) (lf 1204359)) (node (lf 29140078338083) (lf 131956025983004) (lf 29140078338083) (lf 29140078338083)) (node (lf 5302214727) (lf 139651399188552) (lf 5302214727) (lf 5302214727)) (node (lf 3293443) (lf 8191029983444245594120) (lf 3293443) (lf 3293443))) (node (node (lf 918813498284261508) (lf 131948912214027) (lf 7969786161343779700768) (lf 918813498284261508)) (node (lf 12819226795) (lf 123151745466412) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 1080987063388209236) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473717) (lf 7305793433487435923464) (lf 3473717) (lf 3473717))) (node (node (lf 83417800140907063963435012) (lf 128653061357592) (lf 972878686393663536) (lf 83417800140907063963435012)) (node (lf 12819292319) (lf 126450682986548) (lf 12819292319) (lf 12819292319)) (node (lf 123710025179297) (lf 139653682069604) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359079) (lf 828755799320117260) (lf 3359079) (lf 3359079))) (node (node (lf 14698143899) (lf 125351036813340) (lf 14698143899) (lf 14698143899)) (node (lf 44535120453701) (lf 1117021362663129142) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 108863462883376) (lf 132507192090831) (lf 132507192090831)) (node (lf 2953019403) (lf 828753600833699860) (lf 2953019403) (lf 2953019403)))) (node (node (node (lf 2483200005) (lf 1008906381149601846) (lf 1071957876451164182) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1117024657037197340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 8855446071655795523656) (lf 1712209) (lf 1712209)) (node (lf 3293453) (lf 7674566185375712411656) (lf 3293453) (lf 3293453))) (node (node (lf 1695879) (lf 136354072682616) (lf 7969741127546529169444) (lf 1695879)) (node (lf 16174686353) (lf 1117019159478976556) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 139654620708948) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162439) (lf 5534689831825006821388) (lf 3162439) (lf 3162439))) (node (node (lf 84023517546408279848181766) (lf 819738699360550936) (lf 882809992917844030) (lf 84023517546408279848181766)) (node (lf 13356277955) (lf 15705260084) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 114358336749576) (lf 1876069) (lf 1876069)) (node (lf 3375481) (lf 1071957875780075532) (lf 3375481) (lf 3375481))) (node (node (lf 2080595991) (lf 136347495333916) (lf 2080595991) (lf 2080595991)) (node (lf 14564270279) (lf 5772050496) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 114362497499206) (lf 1974385) (lf 1974385)) (node (lf 131950455947292) (lf 8781442893991406600212) (lf 131950455947292) (lf 131950455947292)))) (node (node (node (lf 581639) (lf 17046757440) (lf 6051252716781923729434) (lf 581639)) (node (lf 1450121) (lf 128655074705452) (lf 1450121) (lf 1450121)) (node (lf 132505178579145) (lf 1080976068271833164) (lf 132505178579145) (lf 132505178579145)) (node (lf 3408153) (lf 7674593206973476683784) (lf 3408153) (lf 3408153))) (node (node (lf 9731940489) (lf 1117018059967332363) (lf 7969885242734605287460) (lf 9731940489)) (node (lf 1396149973036613654) (lf 5637668916) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 120410684874907) (lf 1080990361923141718) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457357) (lf 6493929530858903093260) (lf 3457357) (lf 3457357))) (node (node (lf 48930482233365) (lf 1008889885857841176) (lf 972888582535184458) (lf 48930482233365)) (node (lf 46734143692805) (lf 139653412601908) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076870067985174806694) (lf 12349243412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 109960223064075) (lf 7453160227091591118868) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 8191210140627843104918) (lf 119860189790236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 120410282221763) (lf 123159932829760) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 828739306377019400) (lf 1728691) (lf 1728691)) (node (lf 9060401196) (lf 8781532965983954173972) (lf 9060401196) (lf 9060401196)))) (node (node (node (lf 106507) (lf 139651399606344) (lf 6272631663363885400096) (lf 106507)) (node (lf 1351106279510409228) (lf 139651399090220) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 123151745466452) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227941) (lf 8191147077034557440008) (lf 3227941) (lf 3227941))) (node (node (lf 14161191059) (lf 83566373601304) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 136351858475160) (lf 1080973869248479284) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202699612367) (lf 1117019166055792742) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211615) (lf 6051252709085342334988) (lf 3211615) (lf 3211615))) (node (node (lf 119307280490633) (lf 1144037460855750680) (lf 8781623064364780814404) (lf 119307280490633)) (node (lf 56629748359235) (lf 119858981929014) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962027) (lf 91270202834976) (lf 131407411962027) (lf 131407411962027)) (node (lf 819738704125280280) (lf 7305631310497920057364) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 123156108132504) (lf 123151745450012) (lf 123156108132504) (lf 123156108132504)) (node (lf 1495239061920104460) (lf 1117024657037197376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905708208312) (lf 7674512142180183867400) (lf 136905708208312) (lf 136905708208312)) (node (lf 9060220980) (lf 6125039690877872898070) (lf 9060220980) (lf 9060220980)))))))
set_option maxRecDepth 524288 in
private def p29066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe02d813e8273016c09c43d5810a0f521ebc08507ad025e03f80968e43111c1fd4269810609a21ecc08507b11be63a286f88e2f1d1438b46db8ea21b6a345c7510d1519ae3a8866a8c371cf430d467f8e7a19fa328c73d0ca11c463a692408c271d3430946d18e9a1c8a35dc74d0da11ae635d86b88d471aec35146938d761a4a339c6bb0ce51c3e388870e8de31c4437846e18e221b82367c7110d9d19c638886708e3f1cdc39046df8e6e1b7a366c7370d991c6639b87188e0f1d4c38f46af8d5e1cb2382c6af0e0d1bf635786fc8dcf1abc37347038e0a1caa33ec7290e0519ee394867a8c2f1d3c30b46238e9e19f2009c6230025187e30f80128c3b1874009461b8c36004a30bc6170025184e3098012a46b034c02c92348e6b017439a51fb81ee016c8fd4199836e066235ec08b0d790a76045829ca36b03b48da43e9811a0fa2051c08701450fae04683ea84970194125426f811609ba1cac067072905160318144829b018c0a6407b80c201ea04fc087013d0276043809c8143021c050414780c6051a0d1c08903450e5e03383968733019c1cc51c1868e47021e3c047078d4676032919c82d705ac92e5235a46a01aa0ccc08101ea06940cc525f8a7200b292ec0f90293018c0a4525b8b5e0aa2918c69f0d1f1cdc347521b81aa486a371c1cd0297018c0a546438382017416b9230815b02b420d85110c861d3433a86e303ea0acc22952598a4607fa92bc6ad06350e6e033839aa4ab17f426a52538a3e074428352298b3a183a876c0ed08e11ab638286aca06f43b416b9036a3eb07148fa46d98d5e1b62331c74d0cc51a1e00992290d0d4946079815102710f0e02383c2a49f0a842de423d80ba08f2056c0dd083602b2324c64901594936077842f018d1b1e3638098857b0af4063524b8d7e18ba39dc73b0d761ae419a520785ee0bb2120c24101591cd614587348da71b04361c74f0da50fb604683ec8c8f02b4903813a800b02b432186470e9a1cf431786c3000a0e2a1f7c08d07dd0016002806ea4930b5c8fa524780620262228c6e308a1193632680aca48b02b4321874d0c5e01ba921c05902ae04ea920c643015947b68f6823c8c7f18fc343523f80b248fa039c05900e548fe01a806aa47b055c069828523e9483602c91fca40b0cb415d51f580b2481438286870476003400191f4a40b016431b865b2419090690282408d571ca435546678cae199a8fbc013015a47dc30b46898e0a1a2291dc0c508e948e603181db028d1b2635786c88d8f1b1c05646458c8a02b291bd22d066948d691081f0a46718cc31e523181ee04e2133c08304cd48be344863f8e0a18fa916c7430d65188631086e6a45748ac49b8b21022626ea915d22b02220464502522b92c6046c48452298e0a187a315c62b0de1489e23b85148e871d143a1464b8c9602b2375c7510dd5489623085d2a447468c5c640df8862031a021c0df00851a0e39e8682a44319e4319c73d0c65486e02e921aa43f03b42918202a43b0b348f4d1e90be5470e02291c2a43700cc035463b8e9e18ea34ac695057148169028682a42701749095201836e069c05680970d8f190c3a686388d03033c13b82b88087021c021809c8c4b1b24310c0ad0c4a193230ac6810d0e1854310862f0d8e480290cc64701594806900806ea42f1cf436152158d0e1c143635213841608f2908c33d09220e42907c0f724054836035800102710ade04a82b7241718ec3a78696a41310ac0635203a40602b232bc73d0cad481e32b92058e7a191a901c649042604e234cc6210d314806002838c8ca71d34329461980b618628ffc05b006a034c0ab91fd80d61aa605686a90c5d19a63948668a3e347c434051fb837e04e28fcc74d0d0119963a786648a1310d428446bf8e9a1afa8fbc74f0c891a1633a81f28c3303dc05686450c3219940cd46598cb21ca434251f5827201ac8f9c65323e31d3431751bf811a46fa8f7c6210d0d47b634380ad0c42192a39ac20b04751a5605686950d531d3432146298c521cd22d1c5a30c1518b631686a88c5718ac3a451eb83ce14528f4c7410d371d4434d46278e86189c359832ea3cf0aac19751e5870a124a8f1c0c50a0d478638586ed0905477e387862b0d6e0cc28eec1ed06611a963a986a4a3b71bac3a88708a3b307a4198469d8d3a0cc431386b2a3af04cc16d46ed8e8a1bb28eac5e30c15198631586608dd3124c37486f58ea61bd28e9c66d23a31d1434e51cf804e00a429e46bd84320a84137429d853a09ba1b2c36500261af43a68612a39b0f8c20651cb8be2472628984778e861d14385446d88da02d423b51c7893a12028e2c01900520dc21c9c0670725470e03080e702ee01ea109c7290cb1084610882130bc147060338433072546fe21a83eea37b17f40c384d6a377039c0e6816f03f546e621e80c6878f039c0308185078e01ea102c0af017608020ffc205016207fa8dbc5e30bfd46d629091b3885e11d28d8c0c1040146be07582c0a35b178c2f3857aa3570a6c2dd51a9811a0d048d443c380c203a41e1807aa353101421583e8a34f17cc8d2c5430e821c563a8871488b7116c23480c6a34712b42fa51a1a342327c24f8cd0a34312942588c86a33f0acc2e4519d842a0a74125519b8946110c8ca5199856609e28cbc445089231ba8cac3850765) (ReplayFast.packedGroup 6 0x1dd43c2811b0ef54d4e9a987a102321eba9a9c1130222202a9a8ced50e814d3e2f38608a69b179417c85fe890b12149a5c6f30d460b429a4c35b0a814c7e98f869f05a14d1e1ae8ed4a68b0f8c20846e18a820fec370871aa68701340515341a2a23a441d1915aa67f150c961d2c30e394cf634d82d0a6774744166533989d6145a99bc113261d168e2f385a2a66b0c443054f1f84ee3c7a999c4450b854cc62e58474a64f02340459279010e009400b9326a65f0d842a0532d86c212027b5cf7b1ed6069c763532b89724ca608c9322a64f1044207845d06e94c9608d9323859e1a8c990c74b0be14c7e38c8542a63b1d042f9531b82220b3a98cc423262f165c381864aa62b08948d35313811a021c230840ea623023404484f709c94c3e2508482a61b120c985c2cf26131a8c37953078c52170a982c7190a814c0e31485c6a6030234045928aa5ff0b6c2f8862d0e953be60d581a51df146962ce85d29e1f46942f8421983523c3a10bc21704321782369c6d307b14bf60778472a5f701741038612a5f3108c19e855107210e3e2a8838ea5ef02142108710a5eb0a440e49218a5e7033c06c8dd4a5e303ac977c1cf018d4bb60e880c6a5d73f241d68fc2a5d310ec1cc52e780a649f2442d2e710c20d7444252e786c20d6443752e58b8a4b8e3148746a5c3054c0b090309f570a141448faaa5bf0ec41d6904ca5bb06fc07b819aa5b747fc31e429f81160a7c06352d98c2e18c2323c05b0c8d4b5e029802ca5ab039c0c2807aa5a7482c15c52d183a604040a6437988660de2967d1d10d654b3624d8482825b1c542a14127825a006409352cb86a61202964c43d0b750de61a3839486df0dbc00e8378a58f039404f52c5809a10241a08370a5871a8c1664efd85fa17fa76ac7150a8123be1b08400918f1bac240407d80fa23ba45ec7430be522be24c85249133216424148898a5e160a439c3e309c111de23b85f090b31bc43a485f08fdb1d042f847bb83da146a3c9c3530a810ff625285f08363175c270407d917a1e4c3f688c710b206c42eb86090b3a16942d3860d0ed601f4040808500fe020c23c847b073622bc1fe84e507d6118429581cf2562031c77e8ef703f212440a38ed487fb175c30485a50b4e183426f81d5018e11ac186852b25623c8a0d8c7bb11321e4c3f688c7010a01fc0d8843f08ce1184439888906b20ff436e86ed238e22ba475c5a7018d06c63f688c710b2020403f852b0a4a078424c81b1258619b430687430bc617d447552c38fda231c42c88bd25830c142714d778be2239e916833091c70acc13d485989ee22f23c9c7ed118e22f427b879309c2175c2ed860d11c60c0c2c4479391ce216444488990fda231c27b88e30f26183430485811aed4ae608d81b29aef020404183051aed1e4e3f688c709ee021403f85e3115e23ac24f85f10e821b6c37583ff090610fc222852510e6131c3c981130f7521663f688c709ee4ae442c84e0a5731fb446384f70bae183430482a725720f8c1ed85b8a5731fb446384f709ca234e2eb83050c1921661f188e2903b0c4419847ed90b201fc04192b90cde1fb440e868f04fa09ec11282b311a615bc47352bf841e09ba95ec44707fd4aee040807f256d4ae6040807f0f764ade0f481b0a56b1d0c2f84009a432002411e52b3810a108c38852b1810e038406343b9867e0ee41c952af87da0fbc1a08412a50f03b494352ad871a492c0374317850e0cb418b52ab8a6a160a954c287065a192c3568316a54f4a9489983af22514a961d183a922594a8e9518e3d01963c2a951c0d3019a378a950c29b0b9e10c42dc529f811213ec27b80c7253b007c0d1529b898e149a91ac32d037648d294cc2f702994a5e0e282d70271497e317806ea31b14ec92f5183885e141a8c0d183083610948c05183a31a10648c151438a7a17821a5c29905810d261a583490bc11cd616b80f30e6a196409c5037a06e450a94ac42f079611d2949c48d02754a462d28608a51f081c91f91f1047509e69188278a51b16b430446858ca61a12945c59d0b0d190e32b8642a513032c018806aa50f1484100524d8532077492651b983ba46e2942c33907154a0e2cf80c6a50303e40a6527f83e6025c31d8676a4fb0d0c1ba5273887a49ca8dcc2a7237149ee21c8398a4f314bc2c452778ca218f293ad22103e549ce3039264a4e310b41c9526f859a1a6c358832ea4db04ec109861ca4d70cfc1c952698bfa134a933c7110d0911463888450a4cb0a9c2dd52638276199c0cd526183b2052a928c63300dd491e21d9243867e0e52920c04b247b038404e52158c0e141a908c607054e0caa902c54b06e948063198072a3ff18cc03551fb81ca102c04f51eda3e601aa1a1c345068617823a9c06b23e647ea179c285056f033c01d8277056d0bae17585d905e51d4690a838c815b037405646198386186215bc07f056d1b1e03f86c68e9f01748f6424180ba09023a6c0cd2401185602f86148e8b06e48ff473d850e481239bc42124211cb60dc92508e5706e49214729837248f2391c07f248d01be02c806e80d70164035407180b201c2036c05900d908ee02e823a813301fc04c419b8102066a0cec08103390e3602f838c812b01fc04a438b80be0e2a1c8c05f07210e3e02f838e847f017411f413b80b604ea09ec05b0279)) (q (ReplayFast.packedGroup 6 0x2fc057806700ca459c7e48fc51f3e11d423783a30b7e0fc47e1840526d23f1c7e786d7883e0cf414985510dad459e959916702f64ef28b3d3a9073a02fc057806700ca4c64878915722c20e8c23a846f26d245342df83f122ce101421382930aa2457c9e9c33d0dad4c6609893c2a5670e7409880632566053c25e84d726314ee60ab90a4a63340ec0ab90aaa5674ea41ce8131017e02bc033806500c6018402b93b903261e643aa84bb22ae40ec878916121560e8c0dc847508de034c8a685bf0b9610148b3915f0526154498c42bb87e2019c032806300ae0e8c01b90eb206a429c88d829301a606e4035862f0c6218dc959863b0d32454c15d840703d2025c79a53d18746452a902c023002a48129e7c01f002a04aa9d4d3a900ce4e8c0308e8707624ee48ab53c180624b6c04b4839835620e29d4c39d02624ea49e084cd279d41962fb873f0dea124a784d3d120ca06a478453d18356069477b53cf80c601849e6c20503194f069d493c1075a0ec49d1839d0262019c03184d520a63f940a987990f0e1e149e5c5f70c56471a9d4d3a9279305e49c353a9a7820ec49d193a900ce06046e053c78ade0dca9d4c10927820ec41ce813109aa4ea43cc85f70e821a6c167877aa78b0f8c2c153c38976128c45953c1a7464efe03080671a794ef61ce93baa747112409883a5073e4e8c47a85f70e821bac44e91c711614eee09884d4a7730e749dac1310999489e91385f6a74704c49d193b4a76f060426a53b580c20e7c1d383a51d4a4ece1ce84cca7630cf41ea53af8aa2165a98bc023002a4c5a9d5c657027d4e8e0118015073a4c5e2b78374a32701940308e6100ae3af48c98293262d4df612e85d2a6d71fd4415822511b94ab63a092778d360b32857c2d7240534d60308d349bdb428c6f78dcf034e37b2851d0a31baa06a471150a3835606946e94547844a151a430c0bb015e053c10193909073025c93b81208f2b018403f80850ec2377c2048e888ebf1d94323462585260a1474885cd1ce104c69b787950bfa04c41ce806700c2008c00a86251d0e4dac9c14625873a01840118015074e0e7c9d145f9a7063a1a098c7950bf217f424c936f026215e43c1886d10c621949d7871b0e7221b421f8023002a15d42b8887906ea111c9d5886082631e542fc85fd00ca018c098838f85860bc2098c579017602bc0a782030f2a17f49b7806700ca018c03080570ebe4df441c90a7211a38d480190ad08320b5c06b81310266428c90890af052618941c740038022000c95653af80c60184378870f259a145408481e103154eb61ae8540a60b4c1437753ab90de02fc05d806500c2150c10e8263055617142c6887f10ea18248e68502a74f218c08d87aaa7474dac742539780ce4e5c7eac3a7075a3f529cbc06700c237ec1cf8df8a723018c0309390a71f15d44585383874e0eb48a35381823212223cad3a727064dbc9c79381272e0be43ca538180ce018475d83a723111e5605d80af0406018c03085670aea1e549d193a91c3a39049c0813305ae3a64908919311594ea60338063074e414c0ab90b68f2b1e242248794a71f15e49d39383017602bc0318783271e0be4101937d107240340998864a74f4e0c17e939722c94e6e91f862f04721c429c1d36f274e0bf42bc939727364e0c9cf83b110c54e0e43283a527054e9e2bc93a0a74b019c0328061074a0ec472d539ba736126c2578864a73721b424e88aaa6df4e6c17e936ea327019c0308ebd0aa23aaa8b8c0bb00ce018c82b918505ae15448b8921123254dbe9b7939b017e02ec057806700ca018c03082030af2097412c85670aea11d49d08eb520ae440c8c290e1217644dc0ab937d050a1d543c883830e894e8e032806300c23984811815721294e869d093a3115612f443253a3894e12ac43653a18f121e0c2518786a73f019c03180611d76387c2478eaca73b15e49b4539ba6de01849cb8e8f26de4e5c9cd505980c6019c05f80af08ea464482c91870752123c432539b80c6019c8b29159207a0ea424793998af221929cbc0bf01764e5a9c7c0bb015e018c0a7938f2732056c0b1820320054e669c7814f017602bc031903b02ae080c85553978bfe178c283538f829e02ec0578203271e018c03093959d1a05647095391a7164e446fb806300c24e4e0a88e12a723018c9c5938f80c238d29c6c01f002a04929c5d38b02ae05747ac538b9ef6054c801538985f220e29c3c0bb015e080a9c2c15302ae3e1a701c06300c2387c72181511c054e0e0339158a6df17f49b75381907e07b441a537f8d360b3a9bec86d0f0607b4426537b82ae05747b05379a3a21c2a9aad35326a94dde032806306424dd616182f4a6df15e49b7537380ce018c03090351d0e055c85353718f221e0c1c28786a6df15d405f80af08ea36b29b6c06300c240e4745815721514dae2b88374a6d302fc0579330862f06ec18b51f3a3e604fa3a7c2850e9d185630a823ca6cf081c928c29304791b9622792510dc910ee21d8394a6cb14d42c55093a1220e9c849536386820fa20cdc0f50352066a9b0c5e90c154d7e14480cf24311b5e1ea85930e061b5a9aec1c9052a0c6a9adc34f0bc14d66082814ca4c706fc07b81a502a2498a376c6ed0d654d5e9ab9359120e046450053598222046c4b05357926626e40898b1ca6ab) (ReplayFast.packedGroup 6 0x1940319023220e4254248825905121d943a290bea19303541d183f100c6015c84f900d209a06f412c840b20363bac01a8382a13f109402b81c709221d940004f978746427c12c8f968003035414287110c8e18bc000806a91630e749d08fef094612a417e88ca8043158403392db00ca01844589157074600848a648b180ce019403083af0752451c010c2630a9600822b0d2db0d8a0e7405f80af00ce01940318061263239c47438e551c263a34212848b07420a140e38e851fde158423888b10816377c86483f1017602bc0fd876500ae053c42982b3056a1b1c00086468ac301940308e5500ce3a1c011801508c2172c1b985611d214c6698f86c5073a4e149c793a102f24c642458feea633019c031806126314e3e0308d40a70b1b1498f937789d63fca9b8c8b3096a223a98fd2db0d8a0e7405f80af00ce0194031806100ae37d46fd8df71bd637cc7008425038e124414283a11bf2214c7f7931f08e222c41f8840b056a0acc6e786c704b200ec6f8531f80c201946f980671bf6008c00a84610b960dcc70285618ac24c7a7f7c39d017e02bc23a88ab0b7e12ec9c788b29a7f019c69f8fef1fca0ec47f14fef87520e9c7f74d3f80ce018469f8dfaa5b71b1496d825d21b94dae2878e3ea63f154445653199c2e38ec246850f11554b6e275839d017e02f405785d108ea46bc29450dd80ce43748b0d2db07520e9c8b052dba2ae0ec48aa52b380c601847208eb51c3a144424888aaa54715449b351e984ba4532010c015004208c28bfc225263d459e9e38470a27b213c159889ca27723d4159885aa26b03540338065217a3c6c01a912f84ee4b6c391512da2ca097489d50dd80ce01847438e8d074a3a2a864ce35032639421c1c285040e09dc1c15059815e005404e43838d8e02641c1863d0d0608f27fad1e9059d3fce05d80af0a5205e40fd4893830249a2441c88511060d6c4494ff18bd24dda362d3cf0d893fb612e912e9fd706049c64fe7830204927efc01f002a3f760a781289fb7452c28e914e83fb05e40fe4fd782f24e327e9c7470be13b26033806522024e9487f4d35a1be0ec486e46c58d8a34d403380611bf63b247f18fc507623f942fe8fd3119641944554fd39a6a019c0308dfb1d923f8c1d88fe501ae4e5c7f380631eba01947d186c5073a02bc01180150a3e3dfc0dc8157240a0dd47ca853f006a081c91f86310c6a188c33d822b03e6027476581a704ea3dbc1848fb09f334e5c1ce8fbe9d9301840338d351bf63f9c0318f5d1d9214742908fe5031a056c3c3849d0f093b26362839d017e02bc09888cb08ea15944628ec9095222aa764c131119617c439f86f523ca22aa69acd3507460e9c362839d1f323f4c7648ff09fa702fc057806508ea4da434a8fcf1f3e15442b288c49d930ea41d38fc91fde3b4c12e8ec91f753e661ce8d3507460ea41d38f991aca018c030851d0a423f6c7b18f85031a055c9b88023002a158c1ba4f9980c63fd47f88f651fba148c7c3938501a63efc1f884051fd6107c19e83d50daa4814319923f1f313efe011801506e13eae0d393c09f4b01840328df3050a3d9e12e8df49ca3056424787869a7f38041d28dfe8daf0d4c2a4854111851b161ce80610a161b5c0988e511a7e1334700400b80c601846f581b9017e02bc23a80651be6019c6fd80570ba24da46fa8e051f56036421385510d8a0e44005800f0c8d1b16362921704264864003813a9a7f394428581310dae0e7403380611a7e3a1c9db8eaa9ca3142c98c4d3f82624f0c9c6813127521b5c1ce80bf015e01940308d3f1d16395423a93691ece3a4269fc1811a7e1b5c03082591ca13e6e2fb87989a7f0e7405f80af0dae34fc23a81310ba23e6c9db821d00ca01841314f9b817e02bc1ce86d71a7e11d49b493a902624f0c03280611d7a39847b3c5510aca3d9a7c4c7c303d2216a69fd3a91a7d3da612e8e7a9a7f018469f46d7873a459c36b8f6902624eda7b4d3a91ed20ea48e58f889f2f019403190e7225a44f481890c9080a109c1499135010a1d127c9c29124913e267b483a922ce4ea41ce8131017e02bc0328f8920b211d4881825921c200d4103825d226e03541428f930f3201ac94782f70c5e45c48fc823c9f27018c82b80bb015e053c0ab81fd21753e267b481310aca23a41c288b29f0345e49b4917e9ed304c49e1916727520e7409880bf015e019c8c28475239609642b7936b21bd3d9e8e588e88daf1b5c0338d629ebf101c76546d7a2ce4ea436b4ed384b23e5a764c0651f4e0a1406a820700c63d8405d86971f064dec0dc8729247e492416a862f1fa647e4908823d0aa23fca36bc3a9073a0e8c34a93b51fdd1a5605f80af08de0fc423a85d10b7e4da403286d71f423f7c7da84271da63f5c2038ec900fe081434a827704b23e4a769c0651f4215441498427017e02bc23783f108ea16fc9e946d787e217442df840508161b5a34bc187270d1a56031805701aa0a1434a82b90d2e18ec3918ec103723afa36bc0bb015e0194031805704021b5c7bb8f9d1eaa3e9476180d303723eac042841f00621b1c3a682731ed20c247cd46d780c6015c36b8f671f7e3e247f68ed301aa0a140ab81b9010a107c01891fc8daf018c0308057084e1b5c9518f811ebe3ee47668157037201fc018806b0c664d7a8b3d3a9073a))) (q (q (ReplayFast.packedGroup 6 0x384c248842509e51da615d806700c21da49e78dfa8ed31b1415d87689be3018c0308e151b9f0e7c70d4883873a220a6d4c061272e37fa3b4c06300c21da49e78dea8ed3096424884eb03c214ac212850b002a1da412e92c7080e4f3c0308df51bfa03640428f948ed3114c12e8061279e37d2229c7df00c24f3c6f882771b9d0e0e15d802100ca018400f80151caa3f9c6f942bb80420e74033806500c60e0c22983ad057643ac7d1902121fe060492a85232122055c0c0806500ce096482c825d0eee42f478d827721c90aee22980370706008436280671b520aec2918769037a3e5c2858feb00ce02bc00a809d1d96018c7ae81571f7a034c4499249034e3f441828f6e8ed3019c00f80151efe3f9c85342bb870600841ce82bb0ed2019c8de8e051efd1da61c1802100ce3f14853817b270d0aee05f8da9015e0e7423a85bf08de114c01b838300421b14033805703c2034c0de8ebf26e64da42e8806b22b60aec317842905261da43884ebf837a034c05f80af08de019c03180571c0a3d740ab8fbd26d23fa4214806b0c5e4bdc3888fe100fe3d7a702c18124a936a622983ad0706008436284eb073a019c8aa8fe3030217f426a8fd70a55224e0ab8737a4ea01aa34ac62f00d5188613b809888a700041c180671b6d0e0e1d383a3000236e422983830746000401080630a4618847ad81571ef918867ef838288a70e0c0a783a3000200841ce9255029e018c819938727710e0e1d180011b521b14010800107460e0c032845303023e8412e909f1f69114e362800107460e0c1dbc4910f0d0e0e0318d70800f148c8524001873a008c00a8371000e00841ce8893000102b60318061037a071c70440018d8a02b4010800708a6188434a849106a612642fe8001076e1b343a385f71165000601080070d8a02b422986210d2a12440e3842504ba0e0c000840b1ac9000603280571d9e3b0c76284050a463b34760808502ae00021c1c42507e21a540e3825d0922019402b807f01963814202852304b20e0c7ce8f791f1e1cdc0ab923f273647ca1c1c0cb006201fc03280570706055c000806b1f1618c413b863b01310e0e03280571eee0e0c7ba473780ae3de47dc8f8f02ae1cdc925923e9c0b38147dd469587e2018c7b0840b0a463afc7a881bd0d2a09747ab469580c601846f580cb006201947aa8057070609647a9462188a601840568007073a0d4c36280630c4212446f586951ec1188622986c5015a001c1ce83530c421a546b24e05819600c40328fa700ae0e0c769462180c210940318dff1bd63e64202840b038e37f46e780bf015e11d403080651be6015c9b485d11c0a37d497c921726bd114e36280ad084a001c010839d00c601841d38deb0922114c2858511237a37ba229c0611f323e940318deb038e0fc402b8fa908a603747b344538c42114a7d4c44b1f293e6603f80851b9e10246fe4f9580c23e940318deb038e015c0fec4f30c9902b600380210d8a019c0fe8fa91fc6019c1ce8ff31efe3e6403380631eba01846fd81571f7a071c06b805707e202b476584091fc24bdc3179205247e3e52056c06700c63d740308dfb02ae3ef40e3841b01ae015c03f80310d8e02b47db4ff38bfa0e740c384d29fbb081c11d4fbd80ca019c7d182851f6f09747db4fa9800e3b1e7f5802083fb001c01086c5073a3b1c7f580670a46008c00a8f7f03fa0dc27cfc0bb253907f603080671bf6018c7ae81c707e2101420584611fc23b2c042842103fa3dbc03080671bf6034c0318f5d00ca3e8c05e80af00ae0c141608fd11f6e0b5c95441fd82ae07f2763c021073a001c69fc4cd05fa133a003c0671f2e018400393cf1bed001e9e78007073a008c00a837108160fc403080210d8a02fc057806500c6015c7ac8f9f1d8e071c2488031019648147c883831f66174423a852303164e443c346bf9bee3f141d38fc8800f018401086c5073a019403180571f5210947de8fc91d1640e487781c70922481469f90cf26da42a401a80d300d618bc35f8653027e1cac003800f27360e427decfa900c20e9c69d4fab8cba13ce38284f29f53019c7cbd3cf1f8934fe0bd938c91631d1474383af228d1d161d483a11d0918ae31584808c3307a428d41fd81a63eaa010c6c509d64b6c01090dd1a7e18643a288b10a4a02ec05781fd256522c63a284eb073a01841d2848b0a4a4e84455817926d51d16033806109d6018c7548eab1c2e143424685251155186686e84eb00ce018c30c8745076241440ad848d0f0e0bf40bc88b30a4e12ec455474580ce3b242758063230a44cc829841b050a096469a8525279242dc28887690e8918661d48561874e3722010d2db0d8a13ac03185610042186445883a91f2e3fcc7b14f978d8a22c496d8561004218641d48f97017602bc9bb8fbd213e053c0ab81fb1f093e5e27580651fe63ea2458c6c525b61584010861909d6019c03188b11fe63d72458c6c525b61584010861909d6019c7cb815b11613e5e2b086c525b6008430c84eb1f2e12343c382fd11663fd44084f9780ce22c67f98fe48c330e74033806500c622c49b48f971fca44cc82991012316035414281c708523f5c85b8157249245bc181830520b2445c83d8f490106069c30c4f97873a4da445880bf015e11bc00f801507461a547eb8f97212a3f748645095884a) (ReplayFast.packedGroup 6 0xe4477047358c6a19ec00080630a1614743319003207a06f40f981ab20b23b82331c06100020424031818b0eaa18bc329819901e6198c8568695838e124409d4663800203cc31786530c6200cc0cc806500ae1cac39681b906fa12441c0861721e6164e11a8710884718bc3298199074e0e8c1d4800100c645348a5903301e6108c2918fdb214a1244395442383320e8c03290e9074e452c31786d1073a02fc057806700c211d49b485bf0ba24d0488c8373884e15441448592833302ec0578067277e06641b9873508464e0c8aa85230401108e39a800100c6019c1b99035277e054c0cc8033073a108c8aa80d70d2a0dcc9df800100c6019c81a815301e60e7401981990e6a108c8aa80d71bd6147c8ac81c7083620e405780150cc60c14839809d25ba06a479a4deb873a1cd4011801506ea15c4266483980c6019c81a806521d6015c175914105220b5c3ad92028847018c0339035017e02ec05780570a463b1c237847526d23cd420285d122b601fc065915300d6446c14484230c5e1c440e3928722b11cd69df800100c6019c1b9903502a60664030810922c2455c0c893870a4220e48ac4373a77e00041ce80bf015e019c0318023002a09746f58ec106e64b8489983b12262459c0338ec71e56032c01983f10e6a18c403547358196019c031902d00ca4394019863b012e026412c81a9218e41bc13a873522164a3c18682d722490dce7608deb033200049df80af002a02741b94d3580460054202837086e73b340a980d500660e740338ecf1d92486c31786310ca618ec31182591a6a0dcc7a383b11e910dce1038023002a37f413b83f1045614fc1b94ecf817e02bc011801522ce10141f8815301aa00cc05d806b0c5e18c4329863b04b244d41428dfd250e3b3a6fec067012e02640d4862104e637f4835830d21853b3e03380571e963d140e392f69d9b03540198067073a018c82983b102c2414403586310c6e18ec34c8ec71dca3b341f8809904ee096480b4ecd80c6019c0329021050a02fc0578023002a11c41b985bf0a960ae413b90169d8f00548fd4ec584ee0252760cec103313b0e0e381389bfb019c031901721aa03cc94b4deba77e019c00081991bfa37ac760c1871d7f02ec05781fa9c0b0acc19a4dfd84ba019c03280631bf64a9c6fe90532202054c079921b0c5e194c331929722de08142908305231241ec0e1819c9bfb019c032806302c20ebc82490f701e6486c3178653040a019c031904900ca43dc94b916b0a420c148bb907703864a4a6fdc5230d2d37ae6f583b1075e45ca6f5d175075a46126c2c1c51f2506660cc80671b091b1628586c48e6b019c142829105164494186910a8d53486c14286a883331cd49df800100ce0e740578015033214ac6f58dfd1c0a0eb46fd809d1e11381603390591e8d37f639a81990a164efc00080d30066019c0318dfd20a206e44494dfda77e00040ae81990e6a14ac6f5850b01a600cc1ce806700c60eb46fd806b0c6a19ec0f981b9036e3fe26fdc067004600547cf905909ba3d0c20783709bd71cd40cc852b09d614b49df800102ba06ac24c877509921ec483287c283331cd46fe8deb277e00040ae80d30066019c031806b0c5e198c0cc905120f235ee0d292dc83334efc000815d01a600cc035862f0cc6019c03186c51af606647fc4d7b81a600cc03381b9112606946bd4deba77e00040ae80d300ce019482c8deb037237ec78d825d1e560c1414292491e8137f639a93bf00020574084806700c601848aa818b0d8a1e226fdc001035641646f581b9277e0574069803300ce01946fa86c521fe0c24182911522da0a2c9244df58372034c4494deb8002019c03190511dca1ece36281ab0f651cd603380630e6a06e40db81bb1ff20c148214da9872248cc90d4735873a02fc057873508de0fc423a93bf000241642e885bf02ba034c019806700d618bc31886370cc618ec34c83911e561cf47a0830503323bda39ad3bf0002057406980330e6a47fc33c47358a164efc000815d01a6019c032806303e606ac82c8f1b1e123b9418283091e821cd47904839891a1e1a362c51127510e460d583908417020c105861689ab00e41c8c0cd012d0e0e1ce9268857706ac93f40218072033441c400b894612a409888ca80030e7403380610d8a008415d83831b5200040058e051bf5002e1ce806300c217f48de8e051bd637bc248800b029e1352000c0bf070602bc1ce8da908ea0aec00086c500ce0194031806100ae3a1c72a8e131d0a10940e3849106724da42e893411ce215441c886c91bea37f26d4c2bb0002019c0308da91d0e3a141cf8e8a9b53000415d8da89bff019c0308e391c7e0e7c71d4da99d8e36a26fcc39f1cbd1da66f2839f1bc1114e73a839f1cf50e0e15d800100421b14033806107061da42298e3b1fae37ea229c06108a637e47eb8e3888a701846ff852308a60974719445380c2018c6ff85231c12124412c905908a537fe1cf80611b523f5c71f4df580fe0a14067864c8ed30e0c15d80010042019c0308e871d0a38d41cf85231d150e0e1c1850b05760004362839d00ce01840de87691d0e3a14212839f1d1613cc6fa8dfda0b2377a6fac641017e02bc030805700fe033401e864d0c4a0a4414584711d0639a41f88097034e37ce1868e2489e701840338e8700c6)) (q (ReplayFast.packedGroup 6 0x54c0cc83a30752019487d917d23d2427c952428b800213cc290850b073a066409e815301e634d4763828b0332000401983a9000e01948828f4f231e44b403f833d243618bc97d825921c513ce000813d02a6066400385970c4a124427946258b2e04f400081530212018c0308131279a1e622cbc0bf015e0e7431284750b7e000409e815303320e9c1d183a900ca174433192a521f63e0490d8285084e154431786d10b2d198e1ce80bf015e189498b84748c4b066409e83a707520e8c8bc839d004600543128385092217c43a4870f06ea144c2b188c48c4b000409e815303320e9c1d4810900c6018445587870bee06343a481e10e1e146a279c8b305fa1e1a09ec001027a05540cc848f000e1e1c17e937085e3101c6f0413d80020664084806300c204f4178818d09e60e043c344f3827a0184000810900c60bc40c687551c820194730800703320e7427982d505ae3a64312806100020424031818d1c823ad4362852d0f1118960dc806500c2398407980bf015e015c12e8e7d050a036432486470cf612449cf862508ea4da42df91928c4b02f405d80af00c2142c0f981a506564a7c71544f38eaa06e403080f300ae198c90180d909e50bc609e8007033200041ce806105e23ad41cf84191d4a198c36b86250e8a071439a8e988e8b03cc0308057240601fc0428de71d6210247df473580c206fc1828e2a8daf01840cc82f11d6a081420c80651cc202f405d80af05aa0b5c74c832b0a4a484494f8e2b01021c0c0df86d71cf91c0e12e80068daf018475e80dd0b82464a331c06500c2398414284f28c4b018406e84f384ba39f2178c199017602bc000813d05e208021dbc3350a360dce38786b685e303cc030850b0a423aec145c1c7084a12447d586948427175c2ef82f4827b0184000814f02a23afc7204007800e00040849391029e3afa003c1990002018c03080071c2603cc09e8e8b0832084c0e3849105e239c414584f306e60184003839d0002018c70980f3027a3a2c0cc8419073e3a1410981c709220bc473883b70caa019472a80bd015e015c9028e4b040e185c19e8e890812377c06886470c4a0b02279c061000e0e7409e8e8b03320e7c7df8e8486e7001c0308199027a3a2c1cf8e85073a1e541f88fbe85e301840318e1300ca395414280dd0ebd084e109800700c2066409e8e8b073e3a1486e849900ca395403380631d1e147c9d18373107e0bac46786070c0a3a4417885510bba157c46243738262232c0308e8f00c6384c0328e5500ce0b5c1b98e82876f084c0038061033204f4745839f1d0a437424c800100c6384c07980651caa019c94b8e830d2a3a3c28f93a30262232c1b9c8cf0c0e18147488551118a157c36b82358e323f4a109c00700c204f47458199083200040318e1301e6019472a8109017a02ec0578057031638d43aa81b901b61b143c482130cae4a5c396813b1d060b541be84911d1e08d4324867b03e60694195929f1c4908d63aa806100c6384c07980651caa015c14282351ce2186c145c03f04ae392a109c06100c6384c0dc80651caa015c33c921903e60a4414581a51d0637cc734413d80c2018c0038e130332000408483730e8a3a3409e865b0cba084c38183b7031638d43aa81b90cc6142c28e84f31d1d198e03080631c2606e40cc80651caa0e7405f80af00ce015c23a93690c4a17449a08e71084e036432443b7833201843a28e8d00ca39541ce80bf015e019c291847526d216fc3129341084e4eba09ec19900c20dcc00387451d1a0edc030800703320dcc3a28e8d0002018c70980f302120e740c58e35037204ec248813d27750ede291820486e700040308063000e384c07980651caa06641db83f1080a3a2420f833d0b26195494b83731d0606fc1828e248b271b0c1ea4373800e018400080631c260e740cc8373087e03cc09d848f0922198c7464423807201fc07981b90722033431e86390cae186c388823502710dce09e800703320004084806300c20dca1dbc00703320004084839d017e02bc031806108de04f41b9c5230a423a340c88e8f09161e1a09ec06100c6001c7098199000204240c58e351ca21e1c74684910a3a3a3a003c13d01aa032c0cc83a70746001c88e91191d8e3c9a003c13d01a6032c0cc83a307520e7405f80af06e617442388475076e102c003914c876f3c142918f3a86e704f40658199074e02bc00a809d1e7104f6000803300d618bc3298199074e000403184230b2604f486e903901e6081428f869522c504f621185930c5e1b440cc83a9073a02fc057806500c604f480e903b0a4611d49b485bf0ba240fc1b99028827b0e743178653000206641d480bf015e019403180f3076e148c23784050e6a04ec09e80a9037e20e483a8305206d20e61f8862f0d764ec239ac199074e0e742488663a6de13321dbc06103320004084806303224e1c29083b722c9164e31786530c6200040198199075204241ce806500c6018402b818b0eaa1cd433190ab207643c469a872d037203cc8af841f067a164a39ac06100020424031818b0eaa18bc329863103320e9c019806500ae42a481c90ef0e5a06e4079813b06fa0e042c9c5930c2d198e03080010212018c0c5839d0c6218ec0cc83a700660ea405f80af0e6a11bc3c483f1081620e433184eb26de47247cd4839a006) (ReplayFast.packedGroup 6 0x8c00a80a706ea1d941c285630ed5029e052840907e20e7409e8d350012001c0c38199000201840538e3f1c66375420c80dd03ea071c0df8e431c4613747cf41f5807201840328e2f050a015c36382770e89029e052840907e20e7409e8d350012001c0c3814f000203cc0cc80bb00ca018402b801f0372029c6f28dd91bba106406d86c5050a1cac2a4849103e637a485184dd0345029e0dc8009029e0004079819900ca018402b80390356033426a82bb0c761b1415c8e5f050a39ea052c009027a001c0c3814f000203cc0cc839d017e02bc032806100ae1c0c05386250dae0bc40dc80a508de0fc420381f51cb239d46f0828501b206ac26a863b057107d61ce80bf015e11bc20383f103ea13ac9da41f580820ce4032806100ae07d424883811bd2108c73141f5837203cc03280610276195431d83911bb237746f48285084a1caa052c14f030e189417881f501e6142c28e83170672010422981b900c20fc42038647014a109415d8de88c8f019403080570c8e394c2118ddc8c8f06e4079806500c2036415d8dd90d0a37a2229c015258e1a5218bc1b900ca018472c8e751d4e0a1406c8491084a191a178c0f3073a019403080151c5e38cc1428d3f0a3a390c0e384250922191c9798407258d07d6079839d00c2015c178833908a602ac05480a5084e10941c085490276196c356875f062e07d472287351c850c5e0308e810e6a39fa0fac06500c20cb418b81f51cca142c9b4475f80c23a7474d87358a3a4da218bc2d7062d0bc6079839d017e02bc032806100ae396471c8e751d260a140dc80d9065a15240fa81f10a1606ac178846e8daf066409e8009014e18943818007030e053c00080f300ca018402b86d70e6a107c19e84531cb238e473a8e93050a06e406c90ae88a703cc032806100ae01042298e2f1c6e4a5c32a8617040e1d1612c8e2c88a70104079806500c2015c2298e731ca64a5c32a8617040e0964724445383720104079839d00ca018402b80d90e8a395c2fe832d050e152422981f48e8b03640dc80f300c2015c14292192406186c16b820704b2393239ac39d00ca018402b8e3d1cba39e474a81b901b20a1419682d70a9207d4901850b084e4da475946d7833204f400486250e06001c0c3814f000203cc032806100ae1b5c71e8e5d1d4239e40dc83390082036414282b90cca082c736830d1af6389a36bc007033204f400480a70e06000420f90590c4a061c0a780f3073a02fc057806500c21044237851d0dae396473a8ea7050a124471c872b8372036432346d788221a56182806121461ebc1ac87ac8d0b071c24880d9050a191a312c08100fe020c03090591ba60c246ed42b98caa0ae432240a780c200240cc80a720b21da2229c50b0999029e0cc8009014e01843818453050a04f400381871bfe03640dc814f000203cc02b807f007206ac2a481f303e2142c362832d1d463a5c19c86250e22108c32783590241189603080bf0176109c2128eb9242a3ada2a4c6790cea195c38882b9870204ea053c06500c237e472c4009a0b200240cc83a3000200cc09e8007030e053c1ce8065014e423c78082591f7e032c83e83f104ba44bc84540a7800e09740048549027a001c0c381990002189405380cb01aa3c0a053c39d1f7e10141f88187029e03cc05f80af014e486c31786530d2a1a1415c8f110b7e147423a4685a43618c431d80330d0a0262053c03301e6015c78180a704b2420215cc03301e6486c142862f0c6e1a6415c86851e160964042833d25f63bfa342c0f3243618bc32992970c6218ec0198057014e025c13981a904b2421483f830d20bd1896004819907460004019813d000e061c0a780f300ae3c1c06580a704b2421a004c54903320e8c000814f027a001c1ce80570c4a002434280d3006647b41ce80f30d2a4ed2342c1b901a600cc0a780f300460054285851d0e561b5c1b883f105761a1434a825d1e5d1b5e0dc80f30dae195c33c81f303560974794472b81a63b1c8f686d78d2a3fb2312c0d30a9206641d180010066053c09e80f3000e0e740328d3f0a3a189434286951d8e43f2342c0d323d9189609e851d0a1606e400080f3033201943128f1921fa06ac34286948c4b142c0dc8001073a0194011801506e20fc415d8d488a930664000813d000e152431240098372034c079921b050a18bc319865323f21cac1c28381001118962fe93b2814f01fc10380a7247e0df496c40a7840e01fc065923f0c5e194c8fc92fb02760dfc053823c8a93142c1d381870a92097431246d1911e0e1444b466390220e1440d4625806602bc00a909d01a606e444981ab013a3cb22a4c14f030e096406a803300d618bc8fc865301e601942a483a7074643e485990db050a198a2a4c0f301aa00cc035862f0ca618c431d91f9074e0e740338065004600541b8837507e2152431290930722416478e462581aa0e9c14292970a561b4431282d50e524a3c84446d1874e42c486b86638e56081c1c2823c8c4b02f405d8023003e0cac27b860506020a2e23e85e0827b000407980070332019409e83a9074e054c145910304ba44dc06a921b050a18bc32991f904b24384947820705aa08f434a917123210a2e000828b00c20424031818d26a9165e030810900c606343ba84f38356069477d428b851613cc2908001027a)))) (q (q (q (ReplayFast.packedGroup 6 0x72c06347358002200a396c4af0962311a395c1e712911c8e17585ec8e07000443141af83d206ba372c1ed11fd1b8608d81e91f091b5e2f1860c8da312bc258849b18551b1e257849b12a11b1608d86bda6161222354c4a512b91a560e582008d0b000443a467f8962126c59a40cd81ae1b92053c0cd014d199e03f935e8cc70d6c370465980ba4bd2310c03b0c41082e02e820a851b0a649784267851a099a11ec1d70479191e0718198872300e41c8463f83a24a1a31ec05b0e5918e606587228c6f15fc35e4625a22a44441d18e6e8c4715942bb83948007154400143b988720ee230ad1d3059d184e22385128b6f089413e45b5844a3c3a2cbc08300fe089413e8593a6761a322a4c2c305d9141608c930e89e71b7438b854089ab05740199234892f052c940819488df03940504453886e0a842c085b88007000c30a4383809e04aa1c0c49f092d0866279821920d10df657d8c170236278a1bbc659027d0bc6103829104750a761f983d4842b085414e423d886a137428242298a720f842c1420d841a092a0e1c5b5018a16da0dbc66703390666026809c82bf128425384ad194102b600e8392814b029444884a5111d0296258849f1155002e05f80af00ce018401180150ae615dc1bb847307a100269a885f2800f15449284001817e02bc0328063073a00040cc80070012029400583a900660e8c1d39023209a415c763825d1dd640c406580ad08de4da41f8905d0aa2096480d86210c7e4d9a056c063014a00240cc8001000e002c1d483a720ae0e8c826825d20623b1c7758033015a416c290900d0356057491a8597060a4112056c4eb0a5202ec05781fb00c6019400583a920460e8c82682592036081c1ce83a720ae097481882851a6a415419e8033029e486c11e862e8017018c0308e1d074a0e8470d8e151d8e09746e88e11001602b470f848b04b2382c13b87de815b018c0308e1d021214840c68e0902be06ac3ba400b9fde122c00540a5814a0024003819900020e7405f80af00c6018434b81b706a60e8c0208df108de4da4710842720b2018403180651c1a097470882851c1203641f884d500ae374420881ab0e9a0df470380ad1f3e137470f41b7800e029434b806300c200240cc8001073a02fc05781b71c1238540e18e1b08de3b1c1f884051ba2386401c82f0838701840048063038641646e841c38f6600020dbc69700c6042401983a7036e096480c900b26f6034c91f86310c760e0c03181c320b23ba20e1c1ab1d8906de0198063073a02fc057806508ea11bc6fd85bf07e206dc76381c31ffe3b5c12e8259019640047fe8277050a4b4c31041c3873a3b1c05f80af08de0fc412e825926d2070c0ae80d300660194031806b0c5e18c48fc863b07223b6c9518eee83870574019806500c63b648088da9202906de05f80af08ea16fc0318dfb00ca401c80f80d302ba09749b4902b209e0a1490d85510c5e18dc8fc869924261cf481383032081029600480070332000405283810a3a148c0318229038606dc0dd81bd1ff60c1482341c380c6403c0e181c91fee0c148024229874600cc28e852300c6019402b8453200e3ffc8078ec704ba109476b900100fe032c14286450e2218ec311862f00d609647fe820704ee3b14088822888a70e8c28e839d00c6034c0ae84530a92164c82c8ee28b27018c03280571d8e101476d8eed1dce097421280850d523b7a2a4c063002a4b1c7df8ee288a7057406980330a1606ac39b438180c6018400490590c4a37440318061001202940cc80070a46147470f80ad084a38240008039019a06ac1bec06100c60194706805704ba384414286450c763b1412c8e0a814b00241c0819906fa018c0308e1b000e17f400080a504ba38440328e0d04b2382c10384d501ba106424c90591ba209dc3fa877708a61f7a115c63d0cfe08aa26ac06300c2020c0408e0f0612381a229c3850e9e17c439f87490dea19840b381bd092902961ce806300c2008c00a81871c120dc490283f11c16029412e8e10814b018403180651c1a081c01f828508a647e4052823c88a70184031803f015e005431c8391013a374211ec05723f208f42a783850da21d94309810f0cc5108e20f93b08707097481743818012018c0cc83a71ae50df60318df107460e9c8254317873e3ada15dc5ef09a504f637580ab8e12146a053c039057502961bf823c801304f40038383073a02940118015027a0dc40008199000e002405380ab087e416420742b98c4e17da0fac2d7065d02ae0c3814f073a01940308057004600540fa82b91cbe38fc05583f106e10ae60fa839d030e053c7df83f104ba00e40328061057238bc72e82f18722107c19e86390d760f5215cc08f073a018402b80ab1c6638f49798285083e0cf415c81c71c8614749da42b980ae02ac01c808f00fe03cc030920305720b5c31d820b1c6e025c718830d214502ae01c807f01e606e406680ab072107d60c3814f01e60e74032806100ae07d47638fbf1bc637546ec83f1010a107c19e81b904ba377406c82850b260ae20fac18700c238fc7b4839d03720184757841f010a019472f814f01e6015c06c82850e561524901849105ae3a5c9da850b03e606941828e28814f02941ce8023002a0dc438180a6815718f431d8657057204ec055837d0845029e052839d0332) (ReplayFast.packedGroup 6 0x12844aa4f758c521ad27b4c4b715f13d9e97e8f6181de03141604f5f8ac62f1a7aec10502913d6e2c6831123a93d5e95a87330b853d5624e84b712d53d4e25184bd12b9231622388c48e731c3c39c4f4f888e110c5d64ee785662a32282c1190a091cbe2aa87070e5d0ac60158ee6855b0ac415686489e97087413f4f45816a141a7a1d1e10a253d0621a83ea9e5f0d648e34f2d89d61832794c1ed06693c662578359088612041fd86df0ddd3c4600d802b06e139961598626912700043c146d19cca1b444498f109dcf009c23e8ee69dff39943688eff12ce057c6444e659e52399478c4f2998fe32842548c149e3740ec8788e8d223e3f2c8a2829105ae054c06a91f49e33310424e8cd29e2332242518c1c9e1f111c2248af09e17129c57a4f03894624b2780cf01126212b45954f01897e12944964eff897e129425d895085970b24165802c8a6714cc10d4efba2761fd277bc449233d3bbe20880e508e93bb6159832e9dd70a5c1374ee986820faa773c2c90a661782772c5711a093b8e02d920e9dab111c2218c34918b110c53d468d918a1a3275bc3110c1d3a762438e5782360b3a726c11b13c9200e0f488029c5716342e24e19a64a28f26f8c2b30b89379622491948367024c0d94d35843a487267bc049013933be8bd918707463ada667c1e90a291f7e0f487de836718540d9489181264ada29bc5f1043a2242122c2450a6e086a279c4a519090fb627983ed192531ae16185e50bc12f8e1128c9a97770aac313c6270be51d7e161830e87db15bc2ba8ccf09e60fb43af8e9d0a5614940f08ed5093210dc71e860f05562eec5f18a6d17e2395c4ea4be38fbe2b0c68e8e5714752eee5b18d3f15d11d7e2798be309e634042798ccf07da2cfc3af845f1bc237923afc75f07de0d0467785a7005609bc00e8413013a38642f9874b0d7234d4188860d0bb20c3a3afc4371c7a183c15583110ebe393451343ed999e13cc1f6842b086e183c1888c6b0a56149424c8bbb03c235dc6804bbb97fa2fc47158bba98d713cc1e9857718d533be1f783411be202343078323064a031c23285d301c6104a635ccf719de31ac71b8c329db704642414ed7895e0d742404e9d88563a7276ac3ef255e007491e4ed380a60dd2767c3611da93b3624f8cd49d3b11841f64dfb822624f2279c56f09e522be1c284a9115d13ce6fd84f31d393b260cf832509c63b162eb860c9bf72c84279c56f09e5311624e8dd0915f22bc2f848d58e0e1cfa457c7470e3e154a279c4f31376268c74a8a2e903b078440e44f3999e13cc76283db011a23542ba811b22fe2b0c4578dfa91ab046c76385a7188a2fc446a8d1d059e1b5c34d8311064a1ac4063833108ca07840f4852b1a113b1e30786090bae4b02762cb530aea2d8c004835d0aee2bf2760c57716013afe18891e69bfb37f464d4ccf999e32e275ec4a5162d3ae60f483349ccb127c25a8c22999f28f42798b65199e399272bc2251d7137ee72b8ab4999f046c3a688990932127c6fd8cce988b046c44c8499096a12c46228d0908be149275cc11b05a6121435083530ce2104c04781b48a0b4c2c2824eb388c214aa457c89908c222ba758c57516c50af615f82bc9d5f07a40f289309d43127c5954e738bc61822279c56f09e639cc74eca95194e3a56112933e9ce715bc59084f389e626ec4f989a3145e0d84713c2251bb34b0c2a244f389e6376408d8e271ce63a52713c5751a39376608d8dd91132126471344f387a62c3c5298b5306c2024c27984009d33012c0514e97844a0b3274ac57518ed3a4e1a6935a9d0308941b0848705a539fe04984009cf310dc0634e7386c238b2737c109113139a62eb84e29ccb15d46984e63894a27ea6eccdd9113139862588e5d86c24d442f84e5789622262729c42b0a4939461a7853c9c9b046c197937f0d61391610e82cc9c7b10ac21b85d29c7311ec0d084e29c6f110c331462b8c5617c2719c11b1fe938c621583ea9c5f046c716c2cf090f121c3504e2b86c20022714c3210bd21832713c49f096a14942338c269bf337e46864a0f893e283a711c00110d938660588e189c4307a40f2897a9c3f22442f8472b8e56274a70dc0c3065534d65f18d3519dd38660d180b500520fba707c4490a353836000887e9c17000443d484d800221321b9c3730669381e24f84b1199537fe08482ce9be3008c6f84dfd894a32026fdc4610a4937e624d8cda9be748dc2f84df1817e0fba6f5c3210bd218426f4c6f10e35157e2f3855e9bcb4c9450e4de3893e12d46134de1896212d461e4dd98962375624f8cce9853127c25a8c289ba712746714dd1a612120a6d4c21d06a615326bdc0ed08e935ce10e8d49a55a17da34ec69d059d34fe1888d768ebf1d7c25885f10e961ae469ad1d91439252608d88ff83d206d2243c6f1090d23669a58482919f17f471a48c5a3a20b4a455c11b0232243a363c4b30d8d224e25284bb1821224699e87409073046c41c48758236287241cc1e9107120fe08d8839859e4b3c19a48038c2a06d23efc3350f6748b42f94795892e064a3c4c35d238d04f624d811b03d204f4966477786d215323b5c4af0936309a3b4d30b25991d9608d930c8ebf2ff451d8ce303d2046c19886ed25991d3e24f93248e9b12c4992474591b200042b988788e7b28fc08d8cba8e6f)) (q (ReplayFast.packedGroup 6 0x47dc03f80850ece1dbc3b692bd239a1d823aec7e503e217c43a4870f199e1eba0f8c7730bd61f94427875d0ffe21342f887490e1e1cfc37a87410dd61c540a78057259a21b4240810f0a26046c08e8495092606e419c80db03e215cc33c88550c36214e11085428ee71f942f887490e1e214c66787b08bd717bc2f5877305fe2e744308786973b17ac084932310211dce2f488b48bd702bc05d82030fca02fc033806500c601845ce85eb0bd223b442f850710621dcc3cd81ed0002403c84b90b91c8637cc097838702a603545c68e1e973b1f942f887490e1e02bc05d8203173a1e046678774973b17bc17f801f002a048c9c84751884e081c3a84b9980c61ffc7d587fc96fb4884036400b91d202fc05e806500c6408c2a8905d0aee002c43985b891970d4c21f83d09187178c2bc8e0c90db12c491344898236122240cc06700ca43ac24890f28fcb2df446580010be6206443687410ae61a6c4618e970fc92e4672a85511d0d2e3601a92fb24bd2df62bc8e228d0f0294450849b11950bc6103868705e12dc6275901e8c43033c3104a5f8bca0bec835494180ba4e6a475c1bb25511d462a88751000d21161d6803700d9119e83288eb08ce2e44421c5e30c120a9c36b446788ce2df42308b9d11d6210c4228fbb09fa2dc436b8311087e3e4c52f48eb9282119c5be8461087e2e7c5ce90791719119e47584670b962e625bdc04500f523ae5bd8b9d171a10fc4a0858d11d615e48258b9e91d72e3447583f1087e11c405990750b7141ee79793070ddd41d64a08b9d0b1a412c2b38b9ea097170c97191a297332dec4a0814f0aea134c825907496f741ec2bc8941029e39cc27e814b0a3a2e3447583f120962dec2558b990a9e2e345bd847107320e1407490b71d56055c8294b998ace2e6283dcb9d087e2e7c5c6894120f312b42f887470c5217245b882b314bd23ae27d8431085618242eb88ea92832e445b88941209614a283acb910a5125064a084c920ea2e7a83bc8bd0e6541d6832843f128212642638b8516f62e342f887410e8e1bac3148f2f16fa11845ce919f14bd41968259064a0df178c835c4c90bfd0dc60288370a0cb2e44295505b89fa14aa825c8451086412c5c886090c1a073c1539065173e41a4292905b09922502834c0ed01bd416e0a79065173e412c5c8860d039e182482d9069016a07ea834c2a70ace16e2832d04b172218340e78609054e2dc418881e1108a210c832894103f2031c2188525093235da832cb7103c20cc435987432445417e1598f5b0a8d416e5c8904b03c2211442186090c1a4a441538311039e031c5b880ed0a4a12646bb8575173d412e82f8b9d20b6178c5cf8b85209617c43a086eb20ca2e443075065908a210c4e58483022625040fb81f90b49417e2f18b9f16e207842f9874b0d72381452f505b8bc62e7c5b881e10622416647385f2a0ab0acc1994b9189ee2e42475c4e1172116962d288eaa09f0f6c270504d89ee14aa825cb85093e2e326f0cde1183212ec64e50499f963a340a9903a85e7447c8688f3b05e643c2822c087011a1042821c089011a139a820c5dd0baa0bba81ec0b70a0d40de24f8c2ca05b13ac294502b80a204a2805d00b0ba50b8e17185e0a053168414b85d29fdb3fb424f84b5174d409e9c58e35272637da7b1c43f2329166e2cd85849e3f442478f90c0868302341a04e018a0e139214bc297053616120e9c1d3028d0d061a0802c82a305447c28e0102ae3d8a810c0f3027505460a88e1d02ba40320a8c15102a6390280fc4212301406e1a683e886a3177c2ee83508b7b0a9c2de4e7b9cf644ac1d19130a033449c86c8271221d401e08285e0858b0b148035017809a47ea808c1db0325402e05980b50b79401e163802ca00b39dc2488e109ff743cc7479121207a1ca48564ff98886146a7fbc8a7093622d2611d145223e0cb485546c78d8e308a07ec0fd01fe17827f9c0b50186080a250cff3094212dc24e89729fe7322c4b484ab183d128661684a112b53f9e23c83ea92df10fc0f0852c92c725bc4b149599fce256425b84a11855257625a84c112b924667f9849f097224627f9ca8b095a245a4b1cc85095a258a4b7c49f097225ba7f7cfef096a127c53b4fef951612a453a4de39bc630642548c849fdb2e942548bbe9fd73fac25a849f18413fae63e84a918253fa624e84b712593f9e6448967095630724acc959093a25c270ad04b1c2a0e9c8244235846a4d22195c0b301620caa7f0c21d04c50d461a882ca867f0cfc1cb4fdb86a600227dfc3611f7d38ae15982251d2e49bc34f83110c5238aa7ebcac7044a2d9a7e9c68b04f93f46349827e9f7f0d746064fbd8646169c3054fbb88c6115c0634fb98bc634027dbc1331add3ed625284b115153eae0f6813320053ea62528c8a9f4f1a2c3584fa589d61634308496b8972127c4b54fa386b60022603c36106ba301a7d0c31123ad3d6e38e87150d721cc41978f5b0b893e7e1c290529f3b046416746cf8d9e1c6a7cdc49b26593e663588e048d1b0894346827c8d271a4c38e4f97a33e3e5609687308e771cec2e44f938566467c7ba832e9c5738ac8ea465f8d36197a7c5d1d5087a1b5a41bc4371d260fba16fc05d05be20da7c0c44507f53de608c86bc9eab1c347a9c629233d308e7a98c11094e253a4aacf551846) (ReplayFast.packedGroup 6 0x18820b1d39502c6055c81d415982b2058c0ab903082b338440ac8e7c827703dc09d46f9867a107c1c646cb8162030c23846c188563ba2353c3d309c11a5e53e809318191a1e0ed814a8867020c0408ef083a700ec04b41018202074a1cdc14b029202c400c807a868f10cc1a3839a85bb016c02e82dc8c9f0f8c273463d89ee138a2f5c11926fd167e27a8e5309c1143e152820c88a3014c118434f8bb6138c273834f1e810e2671e859f0b050b861f384e085b3283c4ff423780a60d02101c1cb011203b490441e380b249120d7c1c7091a4082098c40708dd043e850909b0922400204cc52f0b0901f62ce858480730aac7f040238dd61b2a005c00b1022008c45987e50f0e12fc991800b10221e1c08c888e80470264005c03900161f94033806300fa043c0d7813109d618249c38023270e04c400087e5046e14440f181330af21e0a0f1c063273a415a0d7c7e503c606bc3f2807d0266078c08782d5017602bc10182ff0f0242ac0f48774847343c416b914483c712942538798835f043c03e82d500c60bfc81d410f80fa0b5401c800b09a204c4275860d0622043c0d787e5017602bc10187ff173208e40f141af821e04cc005813109d6183418882db0d4e1a6c9a982ce821f04c40008783021e06ba0f8d309259906be3f280bb015e019c03182030f021dd49aa81e91efe12447a8415186223cb203ec0390fca02ec057807d09d604c410184d1035e129c7f882ff106a07b4855407d807207c43f2807d03da3fc441a407d80fa02bc05d8203007207c40a8800100ce018416c84911c764dcc0a98f7f05c23fc417f42e1821e4e2216cc0af0176080c0318d6a84731acc3a191a30bfa20aa0a8c7e5094e02ec057806300c2007c00a82030252054211bc06700c6403424890b683e306bc01c407d807201f40d7cff10efd01f6098803900fa04d67f8884880fb01f43f284a70be21d0434d80bb015e080c6ff813480fb3fc43fe4039906200e403e88b50932229c3f285f10e821bac966811b0f8d043e00f8015099604a203ec07d11660266000939880fb20c404c807d0072018c087813311f2229c08c85fd1eb1043e04c807d021e23e209ac0631c0604d47c381571ec904d60a9815d201d043e42582f910c102667ef807d8f3623e401c84cb1c1900e600587e500c601849e78039032201f404c879b094e412204cc5ff116501f60318061032201f43c384bf209101f6031806103221294824879a80734f3c031806100fa06340f0803905fa23e201cc00110fe22d43f2806700c212942f887410e921bac3878039114d01f645a87e5017602bc03180610f36129c101815080471234245850f2011002e01185e300163fdc3f240238016029400586871165002e05d80af0046002c04c810f040204c43f2807d0bd221240328f890a2a1c2c38986f90d72125419882d71afd043e011800b026223e204cc023001604c4459400b8046002c45985e31169002e011807d0fca02ec0578063118623e42f4884900161e6410182ff1f55002e461802311f217a44158e0b0bce23a445f84eb0bae026409a8491070e002c0a787e500ca018c34b8181114235b4705839d10921dc4031806100ae08dc7c48e091ea2043c08e92d900e104d6011882b0fca007c00a88a1040a04ac0338f890f86046c7bf40998fca019c04c8f89040a429a04cc063092235ba03ec85b0bc6217a011c0230ffe4c8c427811b0f4d00e624088cb0a35008e3f2809903d21ec404c87e503da07a43ba87e500fa13b40118099037a07b40f781e9026a4c8c08485f10e821a6c166803f0a22078433580390e7e1a94000806700c6018402b818b031a1f1c3d585e70f7206bc033806105b24bfc4a0849107923aa20d7c32d06261c44317806f04ba401209ac7a50bd21f1a04cc07d00461f942f8874b0d720cc419a828703921d0433580390e921c3c000806100ae146c20d80dd0e2218bc6a49323007e01bc69b8d3b0d2e350201cd2bb0ead008e03e84eb0fca175c02b8759026a1cd43fe839d0bea1d043a4874b0cd61c3c35c8831102213bc276881503c60c4418987a103d2146c6f980dd0c8a18ec7348197256e06bc01c84e100460fc42288e050131008e05f8023100a0fac2239229104d078e8ec87a0826b17a4418407d8bd602fc05d807d0bd2141c42f82d50be21d2c35c806500c6018409a8331065e07841558ffb05c243d474d8729208d04d603280630622047e17b82ea80fb01f42f380010ad221fa03ec7e50be21d2438785eb0bde018c030807d0e6a4c8c0848515099a07840c6407d8fca17c43a4870f03e21dcc39f86f50e8e1c7c3a086eb0bd601f440d880b0ffa1d64667814f00ae4b3428a8481092a124c0f181ef008204d41c4811f0aee193c41387110b2208e42aa407d8ee61f942f887490e1e1cfc37a87410dd61a6c0008057264618f403e8897059a1204087811d0a26124c19c8419071a15cc36088d10442185a31ec7e50ee617c43a4870f26461cfc37a87410dd61c5402b875d0eb620ec28a8481021e047424a8493067218f432a85730c2e214c420475d8fca1dcc0f885eb0be21d24387932302121cfc37a86a50e821bac34d806500c60184166803f0eba1454240810f0a26124c0f081e303de0d4c19c843f0712062c12e85770ec20b641968d908ec31b6c02b8239046e))) (q (q (ReplayFast.packedGroup 6 0x2c8459886d70622132449b878316c210fc29581e115d226ec089930f0de61ae482a8a52819b2cc41af843f0a5620741da893705762074590839d03c2126428591a30e821cfc3a486eb0dea1984574811715ae04cc0668ecb0ae62d4a08bc5e91a7e1832066c38102ca059c20c811701990aee40e835f087e14ac15d83b5887e1e0c5b08499098e061457e8b21088a17c458787410dd6471c1a983ad073e10348e08d3c86bf207424c835f15ae17a4304858d0be21d1c314885886bf20741af858d076921663c185c316c10ed63c18b6109323d5a1afc78316c2207424c881f1046183c9a78b3116b617c43a3873f0d9a18a435286f510b224dc2638afd16420e148ca83b509260e041af81c70b861724144858f01aa47f242ccfa1166120765748525087e1e0c42c85250a521db441088251d6220747398b62903b1ecc40e4eb18862394a40ec81d0a5121665b086d70c1e2d8c2c68fe08f0740145b2878310b22d8c73985cb0a4921663c1900516ca15dc57e8ae90a5214940f08b310952172c69f860e8f073ac42bb82bb09321e0c587857715fa13245b18b31164221647974783a00a3acc23083ed0f06103c806c04d2479401e1b09305265940165b284f7167d36466c89184a00313dc73944718eda11c42924f7386de0dd4026840e9c1b10c47064edd8a02139427081d50bae18422c5c4e509c2175c2ed8611061a162a4aec5890b06255615085ba92a32544254895c92a3254425684b9182125464a7849f12a11b1e363895518ff30544af84ab18fd35fe7b98d7f1db9197e099865e9ff709b410d4fdfa4721b5a151c2a304953ed67da84b11fbe3fec24d8aa49fef16342e08ff69ff712cc7fd84990af20bf48db8a7e9ff715e448a4fb59fbe29d42bc8fb515313fde99c86109fc341dc2e14fdf895e128c5454fd1844a49da7d5cea50bb6193a7c7d18d0b113e2620b83f507ad0bce61182f29f0f3a9493c836e9eeb044408c89ce9d3714bc7528e43268a083c0258e9a8b63179c27d85b10c111c1e38385529ee7023c6bf901304ee4092727c08f04e63c7a01ec031007600f4727434986920e4a578cafb15e20d845794f6f80a249f27b5c0e101413d96026927c9e83179c3064e038522380a32fc11102ca197c167471786920e5a36ec6dd0e2e4d22420c84116553cb61f1928a9e1314ec7524f0782fe2dea77acfd10a853bce22385c29de316743054edf8b424a0a76cc1f9253539e615990551eea1712354c6a9022604644de46a9940e0444591415f82be1aa425c84bf18fd25c60468065054a39e24b5c08d086a4bb2354c15f19a6057c2598c8882a740e47e481531d150586354897d12ce126c4b8415ba092056c7ac81611c25056e0ad81551bed1aa6354896b12bd1aa625886a89b2337741d68eaa94e714d4297857a918b2314539416382c63642768c58d01313b2e24f932c9d6b07742834ea587c6162274dc09d016603948e6826e9cd3039404e42ed8bba17541764e67883607243884e53854e4bba723c0d91c8d392607982d705e1156e14d85cf05810f062ad92e8869b0f042028470847f0e9c1a6406f847e00d40374e4785124862721c52f0a99037e07780de885f10bc28e85029c7b0b5c11d4e238c1217542c142e3883a0a5490c42c7858e041417140df8536037a03dc01d00f500de01b81e29c230e7c9424e0d8b9e11d21dec3bd0edd380e06b81e283b307640a6433b86760f52700c103200d01be8f8806e9bff05c491c438d86864b5a006c00d04750d3606b806e802310d41a640078aa2109c90b8683071a004400346c1880a1b026fdc0c70b4a4a4421785d29bbb377475283a722f137761cf83a31d69375e5f384b1178923562f988d50aad1d663ac8f6a9b2342ac71a815b200535fe6bf827504e23b7a6bfced904e640526b6cbcd13ae046c5764d6b915625a248bc9171ad6265c08c898c9ad704440898a48922f245c47e811b1221055e0ab813e973f13ec9484b9d80a204aa5ccc1f70a5122ae4558dfb13812dee0748b7a941f006c015837493ff065494c818c92830234045858891f3111c28d47618126046c0da4219893e120a05cc2190ec102de05c80b7011a022470048c384ea09cc7c748bf811a022c9b2475d9e121d7245ac6690339214e42988b51bae09c46ee48b584e609d4724489581160224190875e90bf02e481e48539bb6391c13b8e66909f022c04692788d270434167454584fe1a4c2a2484b886e499231cd2330c7102ae224934701552106599844915e908fe103823e906b101c072842b08e120c625c892c903706f40534815982a046c4f0480f88360332402c11b16251f7608d89e88e5b32ac3968d0c8f7312d43dc47c798761cb460b47b98976326a3d5ca09023226fa1f7c1f90a590d361a684d907dd1e9e15985c5065e163499a47a1843a469a3cdc5a91ce51e0602c805b00be385a15bc32d050e0ada3adce73249a4752374c6e90901166e29a859a8eb31e043ac875a89c703ec07f84e28f071184206478183561d6a001c42700051dce0dd80db0c991dc60e185b9087a18323b7c42d07311db629280ed0a511d9e3b381a9034a3c1a3b3cef50356418a3aec75d1d951d867688f73034e3e123aecf7f034e3dba3adcf05034a3bca3acc1a920c11d5e83b85c88e53203c3ee8225112908ae01d82770456) (ReplayFast.packedGroup 6 0x17c43a586b90e7e1bd428580610926125402b8331065e06e406c81f30cf218cc0368d3a80af1d54285806500c6018402b8311038a1c0c1758e5510321dfc28f851d0626423487780d30832499a0a9c50b073a07ac3cc81530f0d1c0e032806306220b5c175877e82a7018c030849f0be240ec746874b0d72054c0dc80d316fa07ca0a9c06500c601846f9833105560c4478d4135822a00e405e801f002a04d40a9815b0f0e04a424f8fca82b7018c57e4153817a00e408a813500c62bf43cc4135893222644598799098e1da43f24115817a1f3c033806300c2007c00a814f022a04a40ad902710c2147c09a882b116604647ac8fc509223f3209ac06300c200540a7801f0252056c24c8135265201840318015029e007c094902703c20194381413580c6018400a814f003e04a40ad84990bea1d0434d8f9d1f6e204208ac14f00720e743e780bb00ce01940318061003e005409a880b02521d8c0ad902703c2487c0a9888f23461d043a5869b0d720cc418882eb10760b3c0998315022a40d4709901d0832380a381c7fd10220bac8d1831111cd04d645380bd11661c0c09a4239847240ea381c0631f6d00e605e870303c202f470587cf10aa00e439a485b83c24162381ce0b00c6018442d886303261c0c24c8e6e90c7018c030889309a6058a42dc06300c2062c8138892807317c43a0869b00ca018416680391be5215642a84b50952223a42ac865093e218a426c4cb098a002a05ec5710aea15e405e80af00ca0184000886f109a0b04131484d843a150c38e86a3059a1cd23ffc8851106218a3e7c84d10b61ffc2b98855234e08943e7485b8af2216a2afc06700ca14d42d4855e9e0f4f142ed88729e07127c24041eb80c2018c0c8416983d637cc06a81689dc70c8477847378e6e06a40d38f828e6f35140d28f0c81a3022439b40cf819e3ce406e8f26819f033c068911c84e309c47894ed981023b8a26cc4d9086a406a0b0c08300fe0214791415f82be0582764c5e108f711ec23c802c81ff03fc1c141d18a5a074429245ab8a5e16ac4ae4eb18c1a14a442285249d470e0c5ce854c9d3f16342a94e6788d6174a71ed1a11a32339c24d8cba9c230e143ae4e0d975a279c0f48c3e9bbb44e424891308347068c1874823834211ec0834377838a0b5c1bb882294ef02c4061847494b729dc48a8a5b148a197c4c94d91966e127c593490b8d52242c08d89389187230c6a241cd839a05326b5c03301a605740354d6581060a0c90c4d3f81de11d269bcfb5151d06662078199081931c624e91c700460eca5b1c43f20992d862f484f70c19054634d8150938f0be44e34b5b96c22d6c7b48b1a96c3249c781893096b712f478545c9888e1722310c62124161a025a9c60d0e1e13ac66745158b524aaa0a8c7090d6207b48ee81510a292d261b48e42966322ac6b58a0b02222c9a590c029003a04aa57ec015003e018457e45ab8b564aaa57ec12b03212ba68e28b9c94a71db40fd85288f57294c3d5811302222c92529c967121a046c49d49f998e227e43a68c62869f1534721834e93772d1c4dc81e915cd1a760f4811b0d3925668ce824b054a02624a8c59f08e124de5188b5519524c9469048eb82060762422c0ed1d610c660e4831890470a4471e41578372055a1a6c42b0699207e0778e0c88d311a476c455b883238420d7c0ef0ab505560aa81ae87970f2c783443380fe10ca16fc05b05bd207606c88ea8bf325444ac45578a023b2209dc1bf0275003632b8683001a4a5a18cc295063113be26e91be879f0f3c6ee83a9074a0e8475143cf879e13bc1d783ab1d5113be8b983b11d3d0f3e6c8917486f717e48aa433388ba0da420640cd897e11dc8f540ab96ca03345a48ae901562d8c5298b31094a489c275818316c22cfc1f69059062206c4306418381562d8c0668b49164212c4574881f104622642f887410e8e1d2437586290e1e1204529851b0a2a1124220844d15fa26ec089881d16b60ccc0c183cf108a2cc431784ef0e21060e57480cd169202ac5b18b21096217c43a38629103a2d6c19988990e921c3c52987410dd6120428d89bb022624dc2248afd089a110428a881f1046060c0c38185166213bc90c8633108a34ea199c2af0b2217120c1c43f06a617c43a586b90e8e1c7c0c183d11a820dec42285570aa618bc14985c11cce0cca40ec0ab16c603345a48b21096222642f887490e1e294c3a086eb0902146c4dd8113126e112457e854f103a0f3c5a98d410307060c6d74b53830e061469d43cf9a6e0f3c6c34a5395d203345298b48876f07a41db46cf8d9e466a587cf9b15af37a49974a5383d226ea42ccf550a3502ae05580cd03fe24dc5748b49137607a45908127104b044c6ad40ab8aea26ec2b880cd16922ba40f48b6116a602ac5b2878385fa46da055c783019a2d242658afd01562c823c1cb3116ca03345a484a7126e0bf43c14821a60a120240ecb5b075a15a457e4707870a1c1a3c1c0cd1692126425291b716c50ed60f684b30a290e0617e906e86bf051c52f814c85774c143c440cda00a03320b3c58d02cb4b942f9411782262262066cb65103a1e0c5b08821104a03345b184c50dae210c7398afd16421634598811702ca41ec58783251f75059608b881d019a2d8c59084c9126e26ec09381131ac9045e40e80cd16c6)) (q (ReplayFast.packedGroup 6 0x35c409981f282a7000409a886b024a183c27e80c7186a054615f8e66824b000409a811d14f22ea42f18c3710d60c441928e65018e049461a4135986604742ea8a791752178c61b80b509f6183c1888e65186a0e242c189df07ba097460280a10126353208ecc33026a047427d928c826b0c8c2d7860a815302a4702411d823a30dc1c08c2112a62bdc2828c12825f15d461b411d80022ea4619886b023a30d42ce8ef106220c9406381259776399a08ecba90be61d2c35c810f0b1a182c188832f022b0acc53c410f8be61d1c3148ba91be229e2085c2651da102fe36884cd1b9636d46cb8dc11aea124416b8b76817716a49a740af89ee14a2054c6b50c5237c204ac3611b7101be08c84b302a20b3a033d1df0a35019629a85a90b0900ee01d827504120254917826680c738040a34061874643e202bc2251f2900e619c8750803f13ac21f91ca802b38d474785111d15002e1ae82ba8007024c13f40018152000c000800b109a1f0a005c05726aa00043d880570eea468c3a086eb261e1eba000c0570152000c24c800b0fca131400087990f0e1e142f887410dd64d5410c40018152000c05d80af00ae07ec00f8015024a002c3f284c50f9e01bc24c80390002019c032806300c2079405f88970ec62284447810f1ffe38248048f51092a0e1c0858b8d04b23ff2087c7cf23461d24330806f112e1d8c02b801f002a049405d80af03f6000c24c800100ce0194030812f10164d5470f81691bde3ddc7bf8387171902fe3e781e5017602bc02b81fb003e005409288248017015c285800a815300e402b800301520bfc0008ff110fd02a62fe803880df15a408a400380021f3c054811d026a000c438810f017e10fc3ab82b30fa5000e3e78039000202a408e813500ae15e412c85690f2223a405f843f115a468c25687570e8e1d2415782b50c521c3c2e1800302b2054c476400380ce018c03080031d56124470e400380ce019403180032202414c86f813300dd000e032806300061244811415980ce01940308ebb220a000c8c44153887e015c3c887cf09d6054c3f284f71175054e0f68518826b21e42b488e4821f159c2b4887a817f000405480bf0ac615cc43840bf80ce018405f83d106a617cc3a08715015215a408740bf8bde047400080be823b02a400085650aee21c2054c11d0152015c01c87cf00ce018c030815302b21e6446e857704ba23d43fa8efb026905662bc8152826b04d40ac873b0d6210fc38a879307a1054e08e800110de1cd499f82250fa5047605485730ae2382a054c0a9023a1d140a98039000217cc3a586b900ae224c12e81350fa5054e054805702a615cc3c641538ae602a408e8745007217cc3a586b904ba1fa409ac7cf00c6018415981591c09047605480010aee15bc43740a9815217cc3a087150a7e04741f8932f0a8222742bb87fe823b3f6c000811d026a1cd208ec06700c20f442bb888b08ba0472054c0390bde015c17f85bf0a7e17bc2a7857b0f9e02a41598ff10ff10476005805780720bdc01c800100ae047417e887a826b4c543e9411d8002015c39a93a71fe902fe05f857a822b000405fc87f0abe1a1205ec4a5244d015e05f857700ae00e43e7806300c2007c00a82fd0f5e04ac0c680bd098e07a43f2410f8a82234205fc1e10aee015c01c82fd017b22843e785f30e961ae419a913d0fb102a603380610012232c3ab4057817a045402b87b10f9e02a405f883f102102fe24c806300c2007c00a81e1017d02a63e7806300c2007c00a8df303c207a405440bf8256063202bc1150f9e02f42bb849f0bea1d2c35c80570fca3ae4102806100c6127c2fa87410dd61f949668109031a12041a987490e1e02fc05d87bf023a0f240878da70a06184c3de91cd0f59043e033806309d6043c2888ddd205d047612e803880af02f402b849f0bea1d2c35c81150072131c12e87cf00ca018c87381f52061045605e8577022a17cc3a0869b0dd60b3c10c8810822b1f3c08a87bf05661e7208ac7cf0236209c15987c8817b15dc01c82fd0f9e1f0c77d80bd03c220fc41540bd9df61f3c3e1882b00c6018400f8015107202a609587e5098e0632052c311245101b624f862a80af015c263883d00da21242bb88470f9e17cc3a38629014a10fc8cf87cc814b1d04375806700c20f441a98f03107501b617e803880af015c265884910761f943d2874d0ff9015e102806300c20634084883b107a1f9401c849b259a1bc43a485f105fa212201cc11500ae1e1402b87cf00da00e43f2888f014a0ff43a4870f0f5e07a40548cce80db015c05e88a080af02f402b882b00ae04543bd806d0fca00e601c84c702b502a608a87cf00ce01940318061040a400c853908d1c6a427c6f9406d8962015c08a806300c217c43a086eb0906042403681e103161dea036c4b10be21d04375848309020d4c08487490e1e142c01c80bd017602bc033806300c2146c21f83d100da134202bc7cf017a00e408a813500ae02ec057806100c60424005806d8402062a02bc11d023604241ce806500c6142c0a98499098e1e643c385f10e961ae402b84eb03d612540368819203901b603686350cf61d540338063083202a421281f3206a1c0c198449581a603546f9441980da18d4319867b0cb20cc40de81f283d7019c03180611c26124474340578932) (ReplayFast.packedGroup 6 0xec05fcea506da09b41838ec88077000408784ff0a02213c2d780c7019201946da846d1b9247145ce8f112686359c6aa80bf09ba114c11b8d7d1b36363c0d4803a817f49e46e2830907ea35f40d489d880ef0004427852f0a9a08b41178ec905960f9c1a840658c0e0c0c04c403980aa00e46da8dcb006e14bc08780651b9a4f14214807680cb00e4020806480ef043c01b8e3900ee01546e581c90082213c2368f111b92086c017804d008e35546a0807f0196078c70182871b2e093c6d24077909e14bc2a6822d045e086a032c5af25d2043c71c80370aae38a4306814d0bae02fc439820d04963c447214055899a01060008037109e14bc08784f703ea155c7148e3904123a8c0dc814d0072183430785d70b1a16bc2d6887309c2031c1e983e703f2413403b843f01ca062c0ba825900aa0d4c02085f1183a27a458081d30236121a020c7410e8e1b6c31483fb0b86302a01cc06518562774608932515e900de10c810f0da2133401c8109006e14d42d493c506de36ec020810f278a0dbc6dd932315e1010660e8fbf188d00de10c810f00821b442668501007249ec2bd8dc10b7e16749808dcd084e049c0a780371de236d49b085d5052a4a0403e85951aea0c248ce87271afa190c6cb4037800200e40938219021e010426686d11b9a140427f83210646045418283032502031c6d7836f1afa366c6ba80c902fa36ec040828f037e00dc6a0404184321b44097403984321b4410c812f099a359c0ad80390b460c0c2cd40398b3a373498085bf021e140427f927b1b82109c01c801b005e01049458d9b00fa3cb426e828f0bba0dbc1878d7d0b2a36ec19082a301ea1c9419c820b1b2d0106000842700be09ac1848303018e35f46da80c90102070407a8295116a192201cc59d1b9a01042ee85d50a7649f477882311b760c841518d8f0072365a020c0010b3a3734213805f06fa4c04087807d278a09b4135830906060dbc11880c71afa36d46dd8d8f019202040e080f5052a01045788339044247da0adc219099a043c2bd85350b524f141b7846d1b763724578881502b60df42da88c4825f043c09781eb8b3a3b1a097c219021e15ec2f385350b521844097932100ca1a8c0f5421b800211ec170802c8433043c27b80bb040a07d42bd420989ee01cc2eb887312a1081627b85db0baa13842be812483eb13dc2ce860f060601f20dcc4f709a6294a0d2c9af044a278a0c4ca61122a296c0f2899282eb0004165852f02ea208c016826d045a094410d416986a64d42098c0ab2646312a039c00109ee4c44758812480cb0564188806506621ac4359869b0e8617cc0e9406583c2019424c85290da101960328b0102b630746e881d280cb056419083110be21d0c03993210d664bfc032832e80e7270c5ba874f159901960f0832102d20bfc0878065034a12446e58181031213346b48d430a1641340198df5026206ac6ab406581b217c439f86f5064205a417f814f00ca372c6e3849303120cf420f8d4307b201cc31986d480cb06e4248806483a72c040ad82ce834b07848e08dc1030206242668d631a7a142c82680331bea04c40d58d5080cb0c44190862d05be1ae406c816905fe053c08784e500ca0c346e08dbd1b3206242108d65240234f2032c1590622043c27284e106160c342eb847906920e5c03285b113ca476461e416982b20c941908311021e05a424c81a526421ae4351833103c2074c6d884cd209a38e40a68d6f03d612446d591c124e211e427041eb95ea277472b8c1083a7056418893210d720cc4197810f09d6181c27b8db31c1a17046d691cb08da045461e41a582d207ac6d88c2b18960c94190810f13d206946b784911b5647042c585a925d1069694092d1029605c46af8d79034a360a0b4c3250642043c6d78169185607ac0e98db083d7313c625810f0c0e13dc08a8c41181a11b42238dac82d336bc087816909ee1b420e9c48d091635bc6d592d126b2470427441699b5e056418886d110b614a20adc7dd1839056656d815902b60b3c35086f11fea2ebc8db849909062e920accadb02b22ebc7f6932302b72e9408d89cc82b32b6c5d382fd128a14145d24153892207f2097cc41189e4f14606846d088e13343688dc8824b13dc304411d8906476c667411587c60c0c2c3410f9866043c61a8153023a30bc5d481250d661c2c08a82ab0ba610fc0978311065a4ce4914412f824a1acc08e8c2f175205641984125821e30d43a185f3025d045608e8c2f1752056419a410f975204540878ba902a64754188832f0d6e1c3c08785e3023a30bc5d481531ce613ac4ef8ccf093217fc0928c12821f16fc0a9811d185e2ea4619886910ce30dc08785f30e821d1c3a5868b0c521ae45398a790566467c702832f1daa110422681bb03d20a5432285850c7609948cc81d304f5054e619859d186a163408e8c2f02a62ea20acc1e913bd054e53c89df026b07a4054405780ae37c2092c3b505fa254a08ecc33023a178c61b81250b1a16740878c34824b04742ea8c33024a09ac2c24125800230cc08e85d514f22ea42f18c370bd22de42f38c311842142c434886710d604d4092860f09fa031c06481530566399408785f30eae0a5418a858f0e821d2c32687110d161ae43738675066a113c1f885830b0a4d8c1f48265005209ec0a6809307f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe21dace8d1f960574855438d88ca11640634389816a030c10040fda39e03f2194c5e9065213f4306438799061d34509437d81623d121a8c9f916290c7e19380c6863b0c7418f80c68693031c235852a868310347b2840e864b0c9449584ad162d0c9624f883085c707e40e942bd898e0b440ac82bc85c312e408b40a38146305a16fc4610a590aa612382a885a313f45cc42cb83ce129c32f42c58ee2182a15ec3ef018d086e10d86088577079470242b5816646c2157c5e70b52184214fc0b5018607ea146c28d053e0fd41f98f32853f45241fc8f36851b3ce48ae83f7229509fe7ad854081a30f8c28a40a181c60282000c00101a1099e0008ec8846f000423d421b80023ac210cc0011089083600082bc841700047c74209800225aa101c0011dbd07d6000838c83c7000411b40df8002037a0e9c0011ca507060008dfa837300043ad41b38002080a0d8c0010b4906be0008340835300047dd41a580020b120c4c001059505f6000829e82eb0004146415b80024ac2063c001018d0566000845a805b0004016413584ae174a098c1e91c0904be702919f03c22d8a096c4f710e5047627b863d1fce139208ac1b10249044e2ce84f7024a081491485d700fa0c3431e410f87c6139205fc4f700e611c42eb859e8147127c612407780ee175c05f407787c614bc2c483090c9d001e003856f00ed026e000864f034221cc1f1830d1f1e161c8dc8465006f026c20740078002001c6268c39110201dc297803707c616241368e9b06da0d9c23d802d0342193a01cc0a32686012c7214037806e00e203bc007183e312453f89eb1606046c8bf4049800241a40d78d80806f00040038c51189a30e4440807709f213d4024852f1762043c1f185ab12ba3eec53f854f081e4734159864706ce36841c980371b3d043e0038c4d00922ec460f8c51181e27ac53f8b0301260acc08d8e571c5a1a7c1a9868f1e96390a024c0071872307c6288c4d189201245d88a7f13d62c0c159811b044a0b4434f84870d1e0d4c13f808f268901260038c49185a307c607836f06c2043c0038c0f13d629fc0498d4f1ed6028c23780490a5a358426488aa821f001c6298ad71d9501de000800718a2313461c888100ee14bc08783e310e616242eb85df1d3609b41b68ec8821f001c6268c5100ee30e45d8852f1c72307c60789eb1d4629fc581811b0566024c6ae8d4501eb0a5c07182c080ef00040038c39189a2204624807707c621cc27285db08f2067c2c4826b1f763dcc8e64077800e307c607836113d62ec453f8b030566024c112854480ab0154186864e80ab0f8c75285870a6a49ca01cc0390ae20152033c1e910b1019643985db015101560038c49183e310c6288c0f08da0dbc02a4041985a127c60f4039800e307c0038039206e314a01cc00718a62c0c60f80071132046c4f5400780723064003810f00821b5c27b8c3d0ed6010401c810f000e1b5c27b8c3d09d630640328baa808300e460c8bab062202ac0208c3d0d3a2792020c0070bc6043c27b80410249019605580f513c901060008039183221dc00385e31d621324613850512ad00e60038575021e00e400384990412178c2ff82fd0d8d00e60038575000e178c087804109d613dc01c806523aa163403b80bf00ce2eb40898c1a80cf019c08a8ba3139a3d3c5d2811b1e85045608a80f5199e300c53a870d088e0acc98141159326276415984470c261ce42e340bf8002213c29780bf1d35019e60a8815261900e6020810f09ee13ac01c8ba515e6276c60b8c1514ea333c112812d0e1100e6003806723aa1634020810f09ee00e2089cc3f01ea279a04ac2250236150c6f4848280ef2b6c57c89af15fe291466787391be100e603b8765007101de56d8af9135e2bfc09a8a4480cf010408784f709d60c443038159022a019c03b836f08da025407a89e313b20d846dc844713cd03d608d811c812b30ec4f08c07102a3a7202ac4470129010608780070dae010429780a902b20c4402a807700ce1d9423689e713ba27844ec8505088e240417e8dac80cf2be44d78aff1e1e07a403340a987c63a9418684e480ab001c739879b25d2010429786d702b20c942c6810f1c52082471c84c9060a0534751818900aa17f46d58d6f1b62357c6bc849124c602a4485407793b6306c60a8c0303d2111c033404180822bcc60b933f044a29d2020c04100721d9400386d702b20c44739858d15f22bfc0f48e79148900e601c89928083001c36b8325021e38a41048e39099205340208055824e2bcc60889db16ea253c08881331ab101060878007041213240938e2900820f8c1b7818900721d9402a4041821e001c36b82090992049c1028e2909ca0c340cb81891d4a3e1c01c80411d2a0156578892702263582020cc0926ae06cc57d4039935e278c0d2933e800f001c6258de3007100ee0558e4d026100e60038c4b183217d43a086eb090639340554037867a1be420f86d2800f043c01b852f000e00e40fa86d08073001c24c810f04121b42003c0370ade001c2b18036800f00ec0008055021e00dc01c80651b6a49ec6e0805f0a0213fc020884f0a5e222404c8dcd278a1374136826b052a109c2368d7d018e372404081c101920b8c32480070d56365c18d82d5049500ee000810f007249ec02a8041006e213c297860100ee) (ReplayFast.packedGroup 6 0x14bc1bc8353107d1cae2f7872b05fd20e601d8e4306a60f142978379268620e441f85f70e821bac2408c0318aa20ec62d483f8da617dc3a086eb090220f66578c87183620ee1c28daa8da717c43a087470db618a436948398bde0bfc12e872b0043008462f8c6513ea1d3c58840218bee1d2c35c87410dd61a6c2f782ff029e12044f68b051502300c62a8c5b17660b3c0868e05070a0acc0108f2a8e5717dc3a386290e821b6c36985f70e8e1b343a086eb090232546578c8718363d8c3f446d3807620e42c6888907a63e0400343d984a6097c878911f040e08aa1a1c5f10e921c3c23683d90da6097413080070e720d0c13b872a8da711b40038dab1b5a110c36943d9934a2adc53783d914f520e69998006820f09b41848107005920c68ce80988a8b2f3c65e8a9b18c6151460f482b98c2024c54c428b8a5e0a2a413c5cb079d2096427881490470c8c135925a903309ac06342118422450a40ac5af0b5a031a408cdf91955202e552809318cd1ffe6ea8c9c8ffb2f1c5df91e517491fe66868a3303d22fd23fac0a108de174a052cccf03d213ac05283308fd313dc82681870a49126e5148a09093628523f2cca106c231ba1e4c3c909a51d562b484d28e0739ec3aa87028fbb241c4c08e1112d91f660d4840e8c8f1674980838d0c8d0a2e145854c8fa7086c2bd47cf86da15321a5c34b0c1d1f3642185b88f933ed455c47c7991232c41c28c1c8ed71dac00347c399b632ac9668d0c8437131c10d459b898e15ea156c7710b36183a151c24b05460ab23dfc1cf0c191ef6343860c8f733cc478b8ee11b0a377a3d8c48115191e764618f8c8687362c0038d8d074e34e2145c34305150f9e3ce8940841700b41f3820a8f5f03a413147ad8952332216dcc2905b51e660f687988f4f0d4c3d2c43f23991e762ed90428c87190c206479b87920f148e6412d88c24df2054c4f7040a04b40548ec48f3307944ce47918aee001a3c6c48119310de61bc92470b050316062824a8a47147429181df03511cae3958de68f0f0a5c1604785a0221e523bfc3891af519de36186768ef7031470d475182c61d423bac0b3016a16ea3b8c29b05811cb63e387b90e591dae3b58cab06b20d74639476b86b60d746304735a32e1cd23b3c45d08251d9601d8d3087ef03141fb4751984608e449f40b1818202c416043e187c21622395c72b1e99069e3ae8ded07461d9c6a28751034e3db221dc379087622223b1cfd51fb20e8c7f1475b884a106c7544755875a0e9c89447519efa0e8c7bf474580520dd23a1d05725be387239cce7d226e0e9c8994735989e30342238c408e570ec41d38f488e4f470497488888d6738543598dcf1c2d1c96721857a8cf722c433d47118cf6001a386c1af0b111c2e1bd8006862f3a9c18b8eac8197032c0698f048d57378c355406180c2397c72c839f1cb5018603083ad074e43da030c06121fd00c601980311a891c0e73a839f1ced1ace1d683a320a10dee1bd86b327a23a2a37cd27b25d239ca33dc67b22991b962218c788da734446688385187d1ace9c1839f1d0911ce07684728d57312c6e98cb68cf73a341d19156888b111433d46a9888a1a761ac8c708d0b233c720467b86b219d61c28c708cc317a403944ed978a127c5e941d986422d8201dc1d90076272c5cb80ab0e9a2e120ecc03b03b112b625a932488b706ec05342ad854a182a01dc0ab0cc20ab42f9874b0d721d1c31487410d363fd401d8685095a15bc22d811b192604bc65a445b943a04bc51c42ad81563fd44d1811b152900ee34280ab0be61d0434d82cd0cea1cfc35282dd0e961ae43a4870f0cd619ec01d86931cae226c64e91d90fbe1a742b98315033a37843348ccf190a13b4156403b8d0a17bc05585f30cea19ec3a38629144e28142588573007615bc77b845a8d4f111c8cf469d8fbe09dc95b46858be61d0434d80ab0d0a17cc3a0869b262a268c72b8a948d0b28bc72b8ca68cf72ad44d1874d152919e61c28dc08ceb2fac4ea874d179119864ea80ab1fea046c5e4465f86b219362b98006884332b424f8cdc85b7321c2548c1a814710840514137862a04dc16d4647841a174a321c34707a118d627b934e8a1313740eb85088b83079c53545ab92161aa44b245a786b212022a7ceaf0a9d16962c684f71d6d168e2f7857a8abf157c710872b17cd0c2e2ec830a8b370a648d742e585ca23aa002c05f0009165602e8e4885e30174178457d8556393a2afc9d3120e07b4512454f8dca26da2a2c445233d0b6616c84b11cc5150e7978cc08a6b2264649430b8bbe0c2c31e437186860dc2020c041095212d464544b98e961ae43a386290f4d119e65c849f19c907662338ba08327064c25c81d88a33179c03945038a32140c58d451989623af2281c4b11d4113e60f3851a89e732a424f8cd889d32d2c2588b2288b732d422d80aa8973065407c8192896712c427943ef87de12c476644ad99722d9472b8a3c892b0fb427244939c0e37f2245cca71a121d34517448783f2031a23dc1f709a50c2e27b830b0c1911c60938d4488b74c8c08d8a38884312a425a8c80883346fc304410182024dd21fdc29f0a4d0fde05a82c0857b0414177421b857a13ec10d4327864e169c9b04237846e13821fac22f045a00b21f9c4eb0d4d0fbe7d48ca287d301b459b43d983d2)) (q (ReplayFast.packedGroup 6 0x241b0835b06ae0a5c7fa89970fae1f6c48b811100e101e6009807900120d8456f80ab13660c842f48ef116460bc41578b1b03b22c62178c2b31491043698a8ab280f3004c1f4921d1fea0024113822116620d841ad8357052e053c45488a5141601c6086861705ee01e431880711a750abe0f484470e75004e009845b0b1606760ce93151fea0abc4ca874d15010abe4f7811b18ad067656e8b0b162226c40f485f30e961ae47028a46812313ac18882ae8027116c2c58009234e0d8c1b08357002617cc39f86a505ba0bc498a822114ca0e2c4cb85f30e961ae43a4870f0e8e18a43a0869b0cd61a4c3ef81e92576476430f861d0c360c5418986990cd2067495b80910d020fe490c8ef30852145a1c5d315151d0bc62f9874b0d722b7c58d89b303d2119c70284d68027162c22d800906b6001c8d3835706c20d8c5b684691fea004c4e282f103d215a45cd8477094a2e2a178c5691729004e11085f30e821d1c3a5866b0e3e1ae45c089c503d2043495d91d905e223542aa805f084e187c00986ad0d924d7405e838a88d32b6456989ab03d211a423b458b88b6162c2ca931514c627e43c885f30e961ae43a4870f00762a144ca84bb0149165601d8add161626c42f987490e961c3c35c8b15014a129458343e9964e0d841f44469894a2b3a22dc45b08d10b86582800906ba0b8400344698b2a00ec2f980090b4a001c17093151fea11a408d899485c320244d88b1516122c1427b82e10aae24a458384c7093e14946d7815904ba094441145a586ba2c1498a8a808b2b17cc004836106b6001c234d1a7007601042ca93151fea14d43948a8d122e13dc2ab84c708d2149440a81590646183a2cac7470c522b7c5938b2314922c6473285a51be1116e2c5803b0b2a116c08993151505165601d8b1502262c222c5c5771f46001a11ac4bb046915861ad8e268a8b13fc1f2858a8a734c544ca447788ee23e229ad3151fea2a6c08d89a88a3f4c545a243e1966e47945af43498a763fea006c2d70019026e29c83e0811302241a44065807e165202ac09b00aa019226cc1bf1db10036148800c88cf119c58844d7949a291c7308a4888f728c43a68ca888cf2d2c7308b2288b74c545444421946a0f665ac8cad08424c92179d315164d0a5e1ad800685172a445278e57133d090e25a93ca8083158c0204237835e08da0e8c5e91dc5045e1218ffa814f12a454f4041814e01042f7811709a2057c093922b1acd045e053804112c60104053802103a2076451e8cb9022e2622053c573014e17bc26686d100420bdc6d740a7814e00840ec80410bde1aac02081d18a6a2cfc43a8c92814f01042338297008315cc02080210642029c14585ef0ade135c77f846d1c8614bc1bc812703fe00e40e88d871aaa359c129825f04c206ac179428b80420a2c1908040851715cc14543b58b061364308428b8bde029c02080210bd23bc4721852f06f211b417b86d1099a00842a4825303a10106721856f0ae60d4c02040a78ae6029c721835300420c842b78040814f00841618e43238a0d4c2b780410bd22d841454041808217c43a386290e821bac0534343954e2b043838a7e855b2a5c72b89a4852f2d9470c8cb884132ce425d8af683a3001c6a085611b81073627e852b08f607420cac639251100862b1856f004102fe0ca81cd0321008601d8e430a5e008405f820906d2061c115c0f51931082605f80210ae617cc3a386290a8a03d625a8006817f008401d8e43017e0da42f786d109323fb416d85f30e8e1d2c31486b91fde38144b7919e817f00842f785730da2126405f8fea804300ec72183530a5e0084104818701e908262f887410dd61e320c3c3e3278a25743ba8431033103d6010803b1c8615cc2f887470c521d043758353014f12042a24021841200ec2978e43014e0da41bc802106a617dc3a087470dd61b3431480f50902061c6e040f5890200ec297822b052e163404c93c5233a03d214bcdf10b862e942248bc281eb001c6cb8dc118fa03d4648422b951e2a2c53a8de51525082601d8e43014e0da42f780210999029e01085730bde00ec72180a706a617c43a086eb268614bc1bc8f1112b208241a18c0b18ca471c62f42098be21d0437586d3000e12046cb8dc118aa316c07ac551115d029e1e284cc804300ec72185ef0042029c07a8dae830f32bc6438385183503d642782ff04ba09441688823035214b4292900d03f208243ec40a78076390c01080a906a617dc3a086eb052e17dc3a086eb007600842f78e43030e03d41b480a907e20d4c269822b0902029c08482ac81eb390c297804301ea1024131919d24f10ab69918b18814f053c2fb873f0dea00ec29780a704be1e1c077818b0a564b44275875913f6276c8f28a02845706140fb81f90a3e0ab4412883104c5061e01d80a906a617bc17f825d030e17dc0a787410dd608ac14bc481192908ae39f86f50e8e18a43a086eb06d200ec05483f106a6120454680a7202e1024295888909d616346f887fc814f1d0439f874b0d721a9434d850b151a31f45bf8bc1163204dc1678e050566029c6a540218ae620e401d8e432686142c1a9852f0a7e0de47888ae9017e256439585f70e961ae45db802121a23cec8788fcb07b2081c131822b052e46bc1978335076a116a010c25d00411cae1a9872b0076) (ReplayFast.packedGroup 6 0x34a2364c25d1a99082e0d0820a8d5f10141b7416b9c0a293a0aec2d5029e04cc2fe807b0d5e0984371816b1d5642dc0ae8fe480f70e7403d833f072e1dbc01481490e851abe2fe905288ab11543ce46ab8d561abc71f83a51c811abe1d383a921751aae85a8e3b076242da22dc45b14ad05f60ee817c8d4f0c8430546999bb63c841d38f24893703cc76142d985b2126a340c189061d19fe018806a8adb017c042841f24310dae1428fdc810f021c046840e8097117c2b6820f06d6012c209420f841e08c21ddc3bb067d19a67498e3087f749ec1cc876f07f5193e00c87448c873fcc6bd451f9bda147c1d3875c80f70e641cb80b500f518e62f285fe8c3f016402f8e86884f10a421391588c3b256c4c3838512e506e640f81b88c2349ec97486088beb38d40ca8f048b93133c3638dae8b4b10c42dd45999662357a2cac027003208c22c5c12716623f2a29ccfc91f860e7c7e245358f9a39ca28fc73720ce1cdc77c8f70862f33bc18b83a7075a45da23bc4b108ed0af615e85e089f7096c2a644f386a6087472143b58b1a135c1da44ed8e5e170a26bc52f278912ce12782ac894b28d42528b58834b0d9c1b681a4894b046c656447b9476046c65b44699962046c51b44678086190a22dca990236269a22acd45118609dc7d6444f816a0f7422b819887fb0d741fe442186b61b3c9a443fd870a120437486ef09d61c7c74f860887d308947cb43e1809639a21ecc00707174c1476b4363969a19fc59242ad8bd20ab21a8c7351a321b94627434998ce0e1463a42f387c6473422a895d0bb6193c43981d72305045e161811685bf16748d28ef10c1207741c642ad86421522023c04706e908ae12e8dae845312cc3ff420989fe413a06ac0dd01aa3a2a0b4c2290b0a09b4016412f964e4c5454d40a7833a00ec0538209025e08ac2f982ad02d23fd408d9315151905a63a3862902d10ab609785f30e821a6c98a80a7055908ae2f993150e821d1c38a8629134a266c3c98342825f08ac05385f30412067401d82df05e62d042f9874b0d721cfc37a87470c520fc457188171026292c7328df1233e38141898315083a036c0f487730dce1c14357844f09e216640978b2885e71d2438787470c5202a4179816982d20d0e1f191cd268a411421f80e50b8616347838edd0b0e13fc40c42f395d62d2c59981e9094a00243d3851a85bf029c2f987470c52067401d89ad136a26f44c6919f0f4e0022115c22b262a263c98a8ff502362972115c0a7041200ec0ce8acb15b2290c1598ad1135602a43ef8ad28413029c01d819d0a6a2da45778a590be61d1c31487410e2a147c8cf83e3087e1e4c206412d9cae2742053c22b025a08242bb85f3000e0b7c25d80a685bf067401d80550e961ae43a4870f1552266c0528a68841300ec0ce822b025a01542bb93150be61d243d9870f04122b8c59c80a513690156980859d278a176c2ea80551de104b6115819d0076159408982df0aee16740038fef0be21d04375812c85bf044c3c8931500120d7458c422b80760674115845f05be3f6c8e6422b845617cc3a082f315762a6c4d4874d14b10bce179831fa68e001a115c57704550b7e2f987410d36147c54d89a91cae2962115c0070aca00ec0ce82df0be61d04115831f14b22a6c99289a8863f4c549a38b26825b118411485d3025a0e5c12f837b06a61ec216fc46107c64734207819906a6013415f923d1cce0b7c295858d093213ac2fb87410e7e1c5437a83430a8e0f82178d31515890b8671989a8855f0d743c842979a6a004a0cec7a1002504be25491e48027010400980bd161a27c47fa811b18b102f60098041025e02f4157848b0082004c09780bd052e0abc3d982f10be61d2438787470c520c7c1a4874f0926326c0ce82e0869317a451283211de2267c3538a30863f0104009842085e30104009812f017a0c7c157cb2d168e26ec252922708ee13ac5aa8b59015616746f540bd8082004c097803b05e202f41a482af0e9e124c6568c9b264217d40f486b90e921c3c05288f908f50abe0208013025e0bc41a480bd144a0ff43a386290e821bac5008f2f144a1e4423d85c90566267a05ec3490082004c01d812f168e26ec15784a5017a1d245ac8b3b09d61c3c0f588f916a90d260208013025e2cb40208013063f2844665874d19010a5e4e98ae717ce1d345e2412f8082004c0978297063e0d243a783d903b2323a1a4cb5903b22cea18fc36316590a5e51a81d914310a2e1648348825f0c7c1a8804100260e2c3a78c8f05e20104009831f07d20f643d98041002617cc3a386290e821a6c14b812f05150fa618f835107161d3c020801300760f640898c8e8717010400983639fea0d5e08d8c8086a3010400982f100762d641a88b550082004c2f987b30e8e2cec314812f149d0d460898b3a863f0bc40098041007628d400980410be61ecc3a38a190c52044c518812f133d0bc6020801313a62b9c5e284ed26490b8614b84210926029464d42af965a0ff45a342978bde13cc49b419d83d211da03cc38522e901c619485e9102a18249b084fb063d004e0388079002602ac4f98c5d0e9a31b2009c07900e2004c1a885e906423bc40ce407980f201c405589f31fea046c62e407980e201e417093151fea046c54040798a7226c2038c079002648741108227262a))) (q (q (ReplayFast.packedGroup 6 0x7627b801d013f049430785d7060a18f200ec56f086e00742dc809f000215c427b82090ed9000698884f70002074c762863c813f07e40fb8824803b10dc05985bd0bae18f496884f7108616bc01d83470baa176415282a7018215bc229819907d63ba400e809f040614940fd8573029e1fa40c280cf06f61ee434b89e8841315cc26942038ade15cc8764199a62213dc1ef8e390406066436083f50a99080e920900d0a99066698884f708260db411b822d0a6504a6264857a81f313dc0548eb30b7102f61f880bc81c72494101893b033224cc2b980e3124e17dc39f874b0dea1ae44958209126a03e419a81e10a9e24b4269902d0d9903e649e8129057203e44924209927a04a415c818301a224ba101c203041104a609489330407066449d82030b9904a60948571127504a6494892b125a0c942f887410dd63cbc09442098ae224ca101c209033224ec10584c5040624f2105c199127624f449785e300e5080e10582031269082e0cc893b125a249c1fe892a8413066449d89250af2249c49593470d62153c7028910840706642b3893a833302ac497893d033224e415c8113125224c411a8577124d066649285ef12220664159892900121e9c3ab4199927600241b0892a831b110c36e8402825315cc49340f985662442071c927095224b205cc5e309a5023641580931009021e52b8a9908b638b203bc979192e12dc61b404f88d606c2025c5310a9900665048a1513ee0ed434e4011810e00441f1808d00ee012c11880f88023021c2b7823101c604a41ed84ef002215942bb857504ae093412c825b0c4602e42ab84f7055a066410882170c0a083c95f8019009e0ad40a6818c8333001c2ec82c90602182c22884cd104d02e62ba8199010e15bc11880e3025213bc12b85750aee159400883db0422085c18180b883330b0c3b241298ade021c118857701f303e4769840c81c7021c2b7823107da125427085d7060a183407c856501c503e622f8ed301170f8420840878ade022c0468086816f05b407c408d87c60f9c7d58f090b0e082c0cf85a104060e3401b40878116023405b803b010d02de2bb82c3016e155c19385e9112a0e341a040b78aca038c230845908ca17442e580b7063a1d7c0cf82a90719038e071840e810f15940468129081e021c071c19901c6402a043c08d0252103c206804d010e15d42bb85650116155c003833f06ea193c0158479046e082427b923d0086083426686d10ba62ff456186ab0e72181c1969018825315d42bb846102510236045808d07b60f7c1f684dd042e085400d82c9048a1a0421e81dd041a174c230838d0646460a10bc3ed011a176418781dd0c0a08342b2843d0ba611848c142158aca39441f680110bc20b0c01d8575042a13dc6984215807615d42bb81288117141c1f183df07da004418385650116178410b853c8117141c1f183db06120fb40088303011615d42bb8565017218f42f4803b025313343688d8f01562b0c1128d1c81730f6c1f1924f0ba6118431f8407042a460c2f680c103b60bac13784cd05ee006c013812902be02e451e408b8aea159410a808b1dd6083412e82170a02076c391450786060c2427384790cc2103c208846108be11641ba801b0a0d198618483030cc202740cc801b08c21164283c5cb09ce176c2eb84e5278a182c13780c10a0d198618484e70bae0c1c23285770681063636884cd031a1d4230cd2610f7911c63d584708b572d2402044e9968202ac121cb6914aa090c30c84e909ee14bc5918b11008238e44de8e991d46024c6a28b330b56127c03683591aaa131c00344e98c32090c020821d162213a452a866124f209942f889bd0e82024c7e9466187a6090c5a58b2316223c6400385730c31090e30c8b2301563a6c599835306d2090c57f461996822bac5aa8b331646127c2f887410dd64cb458887490e1e26f436783530cc22d2c05587a50c3119865aa8b331646127c2f887410dd61e2400389bd266e24e45a080a7098e19845b4470783d235dc2fb831116a61d2215cc2b9127117362ba893883470c8416181a2857317342f4832705721df416f80aa8b9b15d42e642b98aea0ae42e6c93b014e15bc49942b98b9a0aac383857526c224ec49283111e020ae21b9c373199d1c1e2f4877d06522e7c10643fd8bc63fa41fe43b5942a0e144f4423180560074118427997223a420b3ca8f17861cac6508b1b0e0e327c159816704f24c5464d4279876a328401d809904ca323426b8041043a09e4166470796361c1c394472b8e5615d464f472b8e56095c12e85711b122f8c58d472b856636742fe8da50af20bf463f43b5876a1cac64f82b305f236742598ca28e5715d41dacca10586327465185e906423bc458d8c9f262a0acc64d852f0bc232341da81648e5315bc64d47079d2a2a3a2dec4f7024a0a9c306443d887a181c2de4705803202721d8c173099d048e1d88006808b01140bb812286c7140c1b143af875e001a1d5c3ab000d0e961d2800687530ea400343a18742001a1d6c3ad000d1ba61f8836e81f303e481546e792be07a448246e58bde124c369c5730da11b3e781848916651b3624e91e488d31cf45b3405596ba2afc658846917f228dc6968cff0c2a0b3c69386a10d361bc43588483093201540f081e9015e344a02aca3717f21d847028c7500aa) (ReplayFast.packedGroup 6 0x4c548d3821d002600241a98159008a1ecc2f785f301561d1c314815b01560744046813115c5056e008834301190566004835300262c9c1ae800716ca15a45a2801105e5054e0938598828b27dc5de81e918dd04a688d9141065a429a092c6e30d0e14a2059c0b324750476165850502cd045e25e844909f101ee0a78133070a12ac03d905324ba3f9208ac579000d03161cb839900560312089cad502362722087c2510425041e087822919ca0004083410f8452127c085ccb90002324a083ccc5093e324a07fc2591c8503e627e87bf20b503b60d880c70c160a642e940e781ce23f448981e91239039e3cc85c11321037e3738946819f3bdc32640bb9ae6010205ac2f90af21722057c9230002246a054c53b022d027e2f486a6811b13a45b340898312041a043c64f0e1900d601a920c80e712d42d3406384ee200a02bc4ad02cd013e7788ebf05bd01160278045169a15c457c8b471656002c0b3404f808a15e45a6404581562d3c0228b47014e17a4526804f169617cc25c8ae4809f2d3c0228b4703a2029a022c0ab136e293459c80451616010474c809304b23532022ce9b06a62cac0368166807b17cc3a087470d1618a400ed199021637c200cd1cd01ca4d12002cf9d0d421bc476d4001800213dc05d800503b200ea002c01d007a0fc400c8005000218d42d984f71e8214642d893110a16155c06381a9209a0b8c0ad80e70f56134c7e68df71f920e74018880e803b001400085190eaa00f400086350b664c4400e87e8807b00042d884f7017604741828f408033049c27b80011e82006418284e48033000428c817b209a4c4427b80bb0c6a16cc2f380190bbe19a400ec5570351006600086350b6613dc05d8f41262218f40ea81a9007900162b38001a62213dc000904d00ae01cc00c85e30dae210c00e85cf08d607040ea8004803b006427b86d7060a006427b8001209a015c29a84e5003a4c4442180af098a1b5c02780c701ca03a40d484c9008a178c03185fd204e15c41e986f9087e1abc00387dd034e198c481404f83aa043c36540198aae01cc000904d2622013c9888073000241340578089098e007427b8045010e175c2f484e10c7a4b442bd80df098e006412d80e9069a153200cc453029e062c12c82510a9a20d421f8353080a0d3400980c900aa023400c89e8811b004c04f819908b635b42348d7f10a602341598d851e29027e0098d4508aa0184415867514f9021e022830b262201cc000904d01be007402b843f09ee18342de8311018e06a40728e39013e178423c830506060fd41a7801306a6066422a8086813f0224000859b015d0116000904d00ae175410280448113000482683c9015d01ce27b809e80c3202c50a405789ee10ac2188114803b007402b85af0002413405484f703d60c2c05793110aae056403085d706e2049c26480ff0e49018600e8205061601842f185e080c3015c00e84f70002413498885570b5e05640f5820509c63a8c2bd405789ee00740f58001209a4c4473981250c1e175c31e830d03aa026419181590af50076000904d09ee00747598457008a175c31e8057060a183a02bc001209a007427b8eb308ae117429a80af0796138c95080f9054a134c0c08056808b16f42dc8124803b00048268045024a10c400e811c808b413427b85d709c200f65908e30803b000427b860d0b7a04940ea80890b71001627b81131d660472000c00509ee138c0228557007a175c270863d003a049c292876d02f206cc191860f000225c402bc38304c5007600e8004807b0014039801d82f6049a002c4f71c520074002811309ee0c1424a401d800a044c27b860d0bae0fb42704005803a4c4427b803d0c1a183c2eb863d0396001440a86d70076183c2c68d2f01562b0c68e805717f9001601e84f70c1a175c31e92d10c1e138422983470dae007406780c903f203b407380e105fe15ec1ce80611a8a3f247d78fb31bee3d647e68fc500fe106c14181c709220012030c7ab014e4d5a01ec01d019e078427b850b039e04a405980b5019207e43b680ed01ce03841858e39028a054c2f184c520021be429a80070f0202a4102836f0bc21c0c3598317007a0c342c084e4807b071c01e84df086601840b0875b08361d8c7a3862504e6245a0b0c43309e21bfc33e86650c920a0c836869903363ec2030c1c7084a124427881fd0e020a0c90b86250ab60e9c735403d82c22dc427887010dfe19f431986c30c920a1414180610d3218942878f89007a444c11f8e6c82a712641888175024a175c31e830d09ee04942eb84e1068e1e0417f850b02a600ec05481d282a711c43d5807f1f923ebc7d98f591f9a3f147e7841d02a505d617f8499062213dc28585b90152134c1e283bf0f0205d422981d308e21eac03f8fc91f5e3ecc7ac8fcd1f8a106c0a9c283038e054a0e9c0a7002641649ab853715cd05d617f828d02ea029c82c8bb882eb1eac6af4129839e007498884f702ea0a9c10c86030a4a07ec10d812882eb073c00e832302e906666b684691f26116a0bac4f7024a175c7399311018e167c2cd829e819f4c4427b80eb0002073c0ba8299019e39cc09285d70b3e166c0fd40cf839e4c4430181fb07021f4a000c0eb09ee183430785d70536138421b8000803b13dc2b7801d01d61dc41a5401d89ee007427288d309c1)) (q (ReplayFast.packedGroup 6 0x222404c92c5080a467478e85511e8d088610d8ba50be61d0438a8bb326922f140208d3515bd087e2b18bc50ace029c5e6421b8ae615e45e680a71789085e0008bc0842b15bc5e28bc10aea2f342f987410e2a15dc5d2934900222eca0f3c50b03ce08544a341e78a161e0c0b389cf15be085c0f38946842f132c10b42198ae22f1210bcbbf174a178c17e8567178e184441d421582ce273c56f814f03cf3dd40f3812703fe356a109c7cf008108465b282f11a3d083e25d8166841b06ec20e80db02a30c6c35681f080e3041c2ce930102a201c2031c06324d900d603180348417018c723406580c60192104c0632419081603186588407018c40e41fd80c6185a0fdc0630c8907e6031921883e3018c32541ed80c6186a0f5c0630481039e07381590abd033e5528ce719d6331c0008cd3142a07a470286b10d6a1a6c31482cd044a033c66d41d98aea06c20eac0bd167a286c64881d39cae046c62241cf83ca28320e5c57112e906ce0d8857119f106c60d8810d168206cc67880bd192a0d740e5838112ed072e25b8f78836706c464a81c1017906c60d981b083830d741c541b3821a06cc0e08a4b0566043405e835d04fd070605e810d03660d740e081cb0e361bc405e91c71539072e9d680bc838302f41ae905f021906ce58c8e2b151906c605e8bc100162f420cdc381021902f605e819b0f22045468141ad812625220d5ca8d1c66266a0d3cc8f1c6628620cdc0070ae615dc0b0cb41155e4c5467c41478b56058402085dd0baa14c41998837083102f60868115017a30dc2b981468333164c8cc4147822a2ac40cc8e9519f502f60868199017a4c5400381470b1a15cc5f082b302c9051e04f8101a62a15cc5f08b8f00c60acc98a88b7243a189c7fa85f302ca1d5c10f8295062a1d043a5841d0d161ae470280db0c961a2413488e30356286205eca79017a15cc55540bd821a29a40cd80a70be61d1c38f85e905860c8405e832926c216340d3854905ea481c08081470ebe18dc16341a7846609242aa8aac817b0c842f48a79033248741108227043a15a4556800900c62aa42f987490e1e1d1c38f87410d361f8c0cc899b017a07a4349874d1fee0d9419c855283371ecc19a832f00c606ec3f181650eae0a5420e80db0c961ab418d82d5014d066657181990566292a0ccc11516862bdc0b285f30e961ae42c68ae3065e0c449b080a70ae62cea086c10d03323412086cb45021a33f40cd85731871066e0cd8d05034e33240058c9883372d140cd8c99264a288a0cccc990332069e2b88cfc8337066c67e87ad1dc9066e64c8199833215e45a28c3906ba37641128ab2833332645118b4502363fd468241819e3e15f413a90c482f70c24181852282f307c416941618eee0102070c1ed02cd020e4a5808312f102162798e2c8107259c4c5800112fa038c0af84d1121a07fc09386e080ff2c4c4df809314ad018e031807f26390206722801280ff0214070817b02f201fc0b0868b0106238c040866b00fe15bc41492b90f8105ee070868b02c201fc04187db11c6069a070c68b00fe020c0bd819902f61a2c070816100c601fc04181790b6e238c40388170022090a0bcc7cb010219ac03f817882f71a2c0b0807f01061fac44388e31172004446d40858db61a2c070806302c2021403f808307e206040bd80410fd6238c13d88db07fe0aac21f91a511c105ee34d868b043a05ec16687ca83331f6c2db880c83031b6c0c08063101a4c543ed40e180c6038405593150fe1038646b80e10e821a2c0b0807f0106066447187f0833315bc4784181810a01fc477417b80fe020c13e4179a5721e7a0b0c801010201fc0b087410cd6214495c87a882c317cc03140e180c6041c2fb406380c606cc03188010fa206c403f8083033219ba031c0630f9606c4031816101c21f9c95d86730e2607a42ba85790fe61f54224851b09461f82070c06302c2020403f80e10ef2079408881ad0cda474498d40e180c606c41c087fa80c70584040807f010605e403188e30d2219c495d80452572059a031c1b102f206040b081e90362018c17e8179010201fc6c18d4d1af2038434a4063836205ec03185750f2d018e0d8819b02c207940bc81b1010201fc08881ad0cda19c48e886b705a606040318f28830315d4464417b82f2058403f808311c61a4434786710d6a4aec15d878a82f306c40e0817b0302165c0bc4181870215c42cb88e082f707040b081b100fe020c0f2811102f61a340c041c182c206c40e080e303ca05ec0cd41c1870220ca0b0c7a30f3e06c40b087a300fe1ea43cf8083036215d43e0859311c5058611281608367020403f87a910024ae442841b190ba06c447b87c500fe020c3fb88e30d2219c4040807f036506c646087c510ba06c446692bb0022070446f88f3111a19bc36f868f0f8a021403f80830a5e1fdc13e8da91cfd07063e2885d0362233495d8011111a19bc36f808500fe10041ad857710f906c60d888c08367228c95c882c8363000447d41a78ade227a0ccc68f0b6e06620bdc07f010605ea0cdc575105106662b88856830315d42b888da82f7238c7d38e0482f315c43c741618ae21eda0acc16107de16d40b081591381058698a816082eb170c7d2851282c3140c2fb87470c5205642f789b50012469c1a9821d0156056c0094159814e) (ReplayFast.packedGroup 6 0x404485e700aa0204393825904b6152c05c811b05a61a8437884830932027205cca15147e27dc1da86a913d1026e078857300f203c404485e3000202042f385d50e4e026c04185f9017204640648e4306a61af2064c21d090a0d4c27d8259013b19ec05e409b80f20224078884f019218042d685af01360424295409b811203242d786010c0603c44278079000217540d481f7013a026c93c91a90a9a13ec12c80fb07e9027604480c90b0201e42d780f1109e06a41688463013a390c1b68367035209b40bd814100590276117854b013a1042064c07901e2022400085e90baa161444480c92352153427d82590606183c27e8521085e1e12064c0790002178c66380890baa1614135808901e222241ee814f109e01e4064810983ee121a064c08901e222241ee85d50b0a099403c83f1109e15bc2f180010bce0154040850b0bd2416c29580c709d6032408486cd0179042637b86fb0d161a6c35c862d1726340c5588be51cae466409b8e0511c6088c93f40f18bc6022403c85d5021216742c180f108c20f748148577039a191a078c1090aee178c2f38089021217542ce8583068e03c402a80070ed60dbc1c28db68213089c8d640f18bc601e40008cc6811317a401d807900023ee2040c0790002178c64b80810ade178c2f4803b02ca0224020821d0491022603c80810ade178c2ea85e70bd2059401d80010bae092410e81470e4e32545bf8b19000e02240ea82168113087472182130be61d2c35c873f0d4a1d1c31487410d360b74167803f035604241b3884f1dda38146f8919f03760c4c0f0858d0b1e10fc225852d0b0a22240b481f909a60224184840901e219440a781730a3e0482124c5f30e821d1c3458629047f4874524801d0119020603c80010bc6020464b422780f2000410d40bb8002323a040c079000217a40538c8e80f317a403c803b014e089c05d80810492323a040c23f00f217c43a0869b0102094205dc07904a208fc05d85e900f200ec2b7823f044e05940b38249192a17c43a3862904d309a48cf8a8c84d3112405e4251847e01e42f182270be217a40b28167014e00ec58e856f011a09445828249163109463a38629088e467c52442278bd201e4053823f044e09c42f887490e1e09441348045161a26ec47c4251847e01e413885f10e82089c12882730cbe231a139c041043a17c43a386290e821a2c2f4803b15ba007452342718bd201e4053823f04d217a401d84e9008a15bc57385f10e921d2c38786b9014a26e2134c23f00f2089c2f887410d360202128c23f00f209062f887410baa0912113c5e900f2029c11f82270bc61754120856f011a1fb4122c69b0dd612046d482cc848317a401d824919da2cec3a68a18844f17a403c803b049216fc12082270179090611f80790be21d0437592cb0bd201e401d82490baa15342f480790076179c2f185d5017a0e742668727012b13ec12c867a80f302541288079049209142f182431a29025612880790492178c65b40798bc608fc03c816718de02548038d0c812b178c03c80951a3231bc66981670bce01542b98445188102562f18079012a15bc68640958bc601e46378167048a08fc3f2932d0dde1c642a38ab880f3178c04a807904d2179c63080550aee3074210856f195501e604a856f00f209042f1827106c231da138c245047e178c24086f30d4611ec167424180f209a404a85e70baa16742c183470aee178c2f38055047e13341b780070ed645d4210834880f3178c13480950bce015411f85d51a3a16742c183470aee13341b780070ed601e204ac269048a08fc13882730bc609046398a87012a27da120cb0f048228ca139c5e3048a32ac74a8a9884e308fc2f18573099a11b41a88dc884d309442f1823f1912319c138835904d2001a138c5e319c6178c63385d504e2339c2b7859d19b6160c1e98e370f2109c624085e318ce175c37786eb0dbe1c2439083f30c2509a663383610ae6336a128c5e31a02178c64b85e3198e178c1288cfb0bc608fc2f380550ae61334393826880cf02f45588be51442112403342698cf202f2128c00b017909162f18045166a2c941228b57161e2c4c0558b43049317542eb93c50c0221ca122c5e3048a02342f3823f030615cc59a8055099a1c9c33c8b00848b178c122856f16ad09162f18b25008a0704760424399c611ec3b4424182361da211fc5e3047e1f242f1823f0482204474a83628483178c369423f8bc60d8c36885e9020e029c2498d350b5508de2a88d9283033c7c0c082711e4d08a61f08466844f0e748d6421b873a02f20efc573099903ee0a081df01f6062a10bcb2f19c2085c66f821b19ae2a845ea93151c56015210bc575042d088611282fb1b11086e2b8821799c2085c0008cc2842f01546668387165d085610a8bc70ace085c5e28a65179a4c5456f42179ebe085610b8bc5042a086c56f858d042e2f145e48d350082135c5e0421f81ba106c0f8421b8432086c5e64219842e086210dc217178a15cc5d288af177d085e56f8e9514c9079e0f38217179d079e0b38165179a079c5e742158ae22f320b2cadf179e00ec11080a7178a08545e5852f043605942c693c51781086e01d8221014e2f1410a821b174a2f2c10f8bc7243a08747218a650be61d1c3148277044e112410b8166844f14bc1bc85c30b1a)))) (q (q (q (ReplayFast.packedGroup 6 0x16342e3409d97ca026e0ec857117c10256088811913f902461ae86c4811338cc64a40818ae22cea03cc009021901ce074851d252901c607484312661015e1f88390809f03ac100403d8176015c01e804e80af02ec0048cab007615d4654404f801232ac2b3816717062584652806d190218642538133009e01b400384cf0c223e7a027c0090af232aa01ec009016a32aa01dc009195604540048cab00da3bf40048cab02ce112410c8499152221640f48a00803f4c6c9bc81168013002401d801f1c6602aa00fc03d003e056400489a280770024502803d001208540b3806d020e1c1a00fc009007a007c24580aa803f00242f987490e1e00f42b7801f02ce085465a8a0503d215cc60c8de11c1d007e2b78009003e28e42b7801f007a002451380090ade007c0c1932b121212c4004803b05ee00f42f781df1b5d007e01e8009009e38cc00f8044809f13a40839324803f1d340c140098bde00f42f987410e8e18a40278159003e292476793470012291c05e835302b5007e02b803d009e056400f85f30e8e18a40e880730e9a2a5c00491a700e20d4c10e83430025015e01e804f02b2007c2f987490e1e1d1c31487410e2a0744190806d132e26744d28e61096215040e0899502ea0d4c3d280bc809f007c2f9874b0d721d1c31481d105aa17bc02b804f007a020403c8a2d144a274c3da8a31133e02246f88eed1c0a1134220859103760542040c095011901e6039874d042a32a40988a9080e738cc0b3401f80ae00f403c8057007a029c00f808100e612c46eb8ca914021f7c1598a9080e7015c01e80a70be21d2c35c87470c521d0437585ef003e020449b807301360244500899f090204041a983428137029c04ac9bb02d62b9a048c0910e9a05947028a9081231d340f481648113274c8cf899e80e7015c039408180ae00f42f7806d26023ef42bb82df0e5a1334115401f80ae029c2f7803d00da004c040859d0aee182409a872d003d020605385ef052e2c740468b0d137611da03cc0a7008a059c7198a2480e301c405e4073809e168a02bc06d00e60b0c19080570be61d04375803d0bde15cc03c9207055a3bfc240835301fd01e602b85f30e821bac29f803d0dca12041a9824d1c85015e297805700e6213c0368079043a004c2a681a506ce178419080a9005a041408782bc80f308542f987470c521d0434585ef0ade08fa039c07304da01b429782b11d4a08b400940738ae6001c036803d009e15bc2f78573099a1b442f8807902ca059c3a386290a5e015c393884f00e6152c00983670312099c04440798e4e001c04080738a5e02547214057845e084a027c563007a01b42b4800700f2013c0398091145e00f403c806d00ae1d343838214812301144dc870715cd01ce027803b007a15a4003807900da01cc0b3821500e21c1c2b28a0680e717cc3a08569063d013e2b48007012217cc3a08073268e00f40ac85f30e961ae43a4870f0b5222fc03c806d02ce085411a8071152e0c9c02780a513d901c601e85f30e921c3c3a386290e8201e4190807080e717cc3a586b90e921c3c01e8569000e01e42f7809d00e601144dd89b901362b9a04ec03d00f217bc0b38215140207a404dc0a50a36112449b4073807a02442d488bf0ad2001c03c88990236267c4e9803d144a17cc3a586b90e8e18a43a086eb0bde01e40368ef700e624dc4f88327009d024604880a7007a15a400380791a92087400980d1034d0246053803d0ad2001c03c804513762c745738d77012221b2044c269192902061a9862a80f312d4107407180da4d1c0b3844902e900f6036803d00f217cc3a586b901020c9c9898071042a013c0854071810201e4000807103a22872038c08100f201c4000932503a22cfa040c06d00f20c84305858d0be61d1c3148001010208545468df119290206040857300f238a427585630be61cfc37a800101ea022404d9325017a28343668a1a813717cc00085ef00da023425c8ae28113292c7f793251342266436689928103000404081a71675020603c85f3000202042c6809e81031d1c3149351017a05841ae85c51dce085203cc00104360204053806d0bde00f401d9327089e02240518079126d02262ce8461244a03e415f80ec810300ec2b9852f0ade000403c84e905b617c43a08245192901e6000806d017a17cc3a0869b00f212d404084b914964c944cd4081825a2b8a03cc00100da059425c8a8c807b004c10e80010bde0a5c03c803b010215bc01e808c80f30a5c009808906520004036832100f2182a044c21d000217bc2b7808d007a060a03cc2c300da165411881a308fa18dc2f0403d807a2b8a036c09b00f201b400085e3168501b603c809b000217a40368081814e2cea036c5e300f20204044809b0ade0234000806d15c6087401ec03d149501b6721835300da2ca204dc0b9013a01e404d80810bce1754064849901ea0da43bb82290ecd0326040809b048202e603c809b000217a40538cc10bd201e400080810136029c24f93251431027604d808100f2000404e84b50179027604e809b010201e40008d490be21d0437580b918d2150c05e40b9844a3974541409d813601e404080010436010410e80f51a91026e2f3809b011203c404e8e430ae60d4c2f1856f00aa020471780b8813b03c42b9807901e215bc04d85e3043a) (ReplayFast.packedGroup 6 0x4de709903b075240d2088d1510306456a07fd17f019102ae6fb81831f89028600e811b0149000e918800280930cac3bd8474805b00b401bc001003900b604d804503d2066c09b809d022200740558009031a024404680ff02b2006415985db014216242c182a104da20540248037005904de04d804503d2027408088910ce21adc00e8009026d066e022809d032e00740558009011a0acc0c6810100fe111c010c0211b4611bc6a5418d8122002a09bce05011904d62d68137026a388a003c3b3000d06261bf8006830f0e7c00341838746001a0bdc3a7000d05d61aa800682d712dc00341698892001a0b2c385000d0586251800682bb12bc003400b89ca002a0adc4e7001505660cf800a82a313d400541458a02002a09ac4ff0015048626e800a821b136c00540ff8342002a050c479001501f600482c480e30f340384063807a32b2030c05b00c5013e223810080430024058809b00fe03ac0f480a1009e3d9c7864011820203fc09a80ad059e002434d8f9901f50026005801100c201f400480210f2100262ba856f001101f62ba810080430004030804500160044010857500fd01862b785750002051400580110aee001c04081510aca16fc020859d00fa15143fa839902b2096412e810d1b86367c6c58d951aa20a4c11280610c421084067410d870a04840868061004105666d582371b6505462b2857500a905160e88144828f049c0ff855f26ae3e120a2c5750081050685385fd216d01f62b2919d00fa175429d82a2826f0f94005400980122d5a040c009010101fe004807e826b00240a2406180120182099c009076904c6004846880ab002402a412f80121f1a096c0091fad048600483488233002439e411780121eaa08ac0091ad90446004882e821f0024261410d8012334a085c00917d904260048bfe820f0024630410580122a1a080c009162503fe0048bbc81f7002463c40f9801227da07ac009145103c60048a3e81db00244d340eb80122bb2073c009153103460048ac6819f002455c40cd801229c2064c009159102f60048d188177002460040b9801234ca056c00918f502a60048cbe814f00244eb40a580122902051c009154902760048a56813700244df409580122822025c009197501060048d31001232dc0008d15048602aa010c35b031900760048b6a80270d9c02540098042004c00e8009008215cc00384ad14790106004801d002602546b9800b0a5e15bc2b18187008102560098021096a1932010c01d00122a6c009856f197a229410a80951a6a008204ac2d50be61d1c3a586290d7237c48cf8e051dda0a541064013802602540048cac812b026c04a88988137002400984a4812b0074009849f012a3fd400ec00916ca00240098b590bde00742b7808c803b00240098b5915de296429785f30e821d1c005868b0c5200746f8821d0b1a4f14020409586ae2842048c3e300150066270800a8027026c04a85f30a7e05640489351234e0d4c10e800b01ce07fc0099345003233dc48b8d5a8137025405385f30e961ae43a4870f05aa14fc0ac809101ce268c48f8a6d0fde2ad41988335097e03343dd82870392495c10f40958002024404d8095122e246444c409b812217cc3a08fd1064a2cc444c80948123024404ac009025d02460ce800901224c541704091814e17cc00582f7001214fc9a8821106ba3644003879b1b5d022624e8006810334945198cab16ae046c5fa80011a1a02046398e2f0c2a23fc1fc813d19b5020e30a81ac810300040058d0d002228cc28587f919562d5c08d8d210a162af45fa87c30dda381203cc5590aba178203bca5502362a5a02bc3cf07a2001a01dc05717b215d401d405795c2015c5e98a671fa21cc41128077176a37645eb835317ba0d0c005407780ae2f4c5708077000e158453340778af200ea02bc57100772f6c0048bdc80030004005401f8c76015a005c0bd00f2002c6638a210076074c64b400b8016066c00f403b80f200ec5a1400b801601e40418077039501ee12a8d5c80ef002c03c81d90105019e1ae8006801702f4005806700f22d0a033c067001601e45f28c9703ca17ac358807719f615bc0528d0280ef019c0058079029e0e7403b8091192d019e00589b51442130404a93228017002c0338a0d0956007c1ce814f0ace0fec50d838522ae05744e34067801600ec2b3934d022215d42b881b1171e330403d8cf48017019c040809b03ca27f42b8800b143102060e78bd080cf00ec04a814f024e17f41ce8f7b053e49640338df7078e4b54056853880cf0e7403492eb24d61afa01dc5750101007e01d8575003d00ee00f856f00f233ec55880791d2a2d0a00fc01f00ce02740d88066803f019c04080a300ce043405e81b10366007c04d81e901121a6c72b81cb0ae200ea040c1b101010226358870906620c4408680bd03661b5c224933880cf028c03380a91a06022427440a981522b8c5f28bdf0e9a079a054c0bd021a002467980a908921ad47a98ab0815333cc0f480a59c0a2ac2051c9d1142e287c0518a21117a1ccc4cd8ef70179028e0d880a280cf043403c80670366340a033c07900ce33cc0ec809d8ae233b2033c079013a02f405281e901522d0c03384a3019d02a605e84490642076436b84eb0a2e1c4c35c8e050ae22aaa052ca2103b2028e2b88a18813f)) (q (ReplayFast.packedGroup 6 0x1840c4821680eb01ec042805f022a142c01091b5029e40d48ac848d038e045c12d807502ee094c8668fc51b26081c01f80f302aa018432e83370dfa0dd4087847f228d045e03d81911d0e0ebc0289146822b07dc8dd80eb0c9e040474383af228d04061d083a91d09017e0fb8085004246d403d916522ae045402f91bb01d6193c388405f80be0214011903b038e124410b818902010456042807b238601443884101a076053c0c88fcb04b6094c079902121a2364c32a8207007e07f2015cdaf004602146d6810104a6364c02e825b021205dc0b7807500f6039c1d583a50732451c81a8fc5219a193c079803f040e00ac023836f035e0cdc1f8915303da105c36a83d48217094c1c7410182023a341d6817b229a490c8ab41018756048c1d28e8524863a1a015c02b072a0402084c08501ce12842c5410794ee460c23a81058856006205fc0f507f60e5c0148b21017d0406080805704b601ec129828b00ae09846d680a11b5e0e948a3410180f6283a07cc0ad0f29024e07c812302f6024a07fc4751a7e1eba028c0510c9e04aa001c107000503e6098800281ef41ac00140f58c72000a078c6f9000503b67ef800281d70d7c00140e7a36e000a070cf8b0005037e739800281bb31ac00140d38dae000a068d34d0005033e8ea8002819b132c00140c98992000a05ec5fb000502ee2f28002817317f400140b58bfe000a00ec01d140d02b617e8002815300744e240a7837e04ec07b81b6814b00744d940a381062fba050cd1f00ce32e200fc00301a600cc2b8806b06de007c318409f84a6364a04ec003093217f40a086850306429204ac0451456007408d80951a1e019c7164095823638b404e8353043a025204ec11b11b2022466a40959c86345a049c1410005007600185790006007400482150136059c0f4803d012602545918b87023a259417e85670df220f200ec003013a0bf4049809b02ce02140b0809d164e08540f4801d00c62a6c1128e971b121a846c18daf04621c3c1c4818507263b4c07c851a803b000c10a856b0039027601e8b890136059c049896905962c9a04dc00300022c9c2b8809980c63a5454d403d80060be401e800114be054a01ec0030aea024c10a816703d202642bc803d003b32f400e82b3153500f60018579042a059c2ba82f90ae20ab401e824d012a2a5c1108b22813302d4001401d82d20072049c09302ce000464540938006024c10a81e90af2025604a81270a1607fc0b4873b1ab60acc48b4095800616fc28582fd0af205a46c1877f1b59024e64380091915023e0338820811b3f247e6927b0101022e1518262809f04d402740858af2000a041c06707b102066fb817b1f8901fe2118f3680f715c400140558372000a027ceef08d9012e8d9927b0e15010e112892280833a0c8a283a9075e450419f913e8073283c3854037842a038406f402d82520e8461140238ace000a010c575000500760b083b680270a1c06e856c802303048f140038072000c04680410022020401c8003025a0464009804a8023000c01c811900960044009c8d9017238f2008c00300720464042804a8007000c00e8115014e085402080bb00220334717835300760004011810b010208940bc40038042000c2ca83830026028406482b300f6357a001c037002600b400e8041014a032471782b306a6000c01180ac8043004c016801d0082008400e80130102028407f40378026007401b8081044a032201bc041003a00b4009821d0043390c1a9804e80270104008802d003a008400082d900260b3499f86a101021bc4965802280270044048851500aa000410e80ed1d2a02040098573099a10ec0998dc08043010400e8021005a046c717861506a6046c008809101a20b3c20880e50d42023c37892b9036a120c0cb81e109320634382804319ee05144ff402d803a01040168037043a02a400880e7044a020429787770ac61c9c0978d9f04ba36aa01bc02d003a025405482cd0d3600043588eb902cd00b615980e6803b026c075802d013a13ac159801d00fe00dc022836306e501fe0f48001008900e6004801d00720024054804f9c5e029201cc039001202a201cc56f055e0202011c0910a5e153404580d0800f12040118006804300042688021022e049c6b340218002057a003c165000d004600080090022027404680eb00fe011402782b30041004600880010082020c04c810b01ea033c15980930006089404080390d92066a001c0030599026604180110002002422380a301da029c04c8e95010102661598041017a087416681990d3e0994314809f013102f60208e430ae6158c1dd846d00aa04cc6df40a38022020c22380bd019a028c09e80e6817b020c00880bd0102089408080f08107000400480828203024c1598ef481e303c404040bd8022024c0008041001200e405e8109088e05646a940bd8082000401c8011012600240f480831a9a351c22382b304ba0e242398da2802300040828101017a00420cdcd4b00720102098c6851c7e0e9471d41078586152c02985e524f903ee7b08d3e81f303e4742817b228d03e60c383ad1d0d02ae0558fc281e3033408a8e8104290346048840c817b041c08d80f88143028405440b9800202e2041c0d101f603c405e8109009604c4041404f808a013c046415182a214920acc57308d9) (ReplayFast.packedGroup 6 0x4ba40038e87084a01ec010814f05aa384c0e38491027e085c32a865703121b0c0099265109610c4744870b0dd20f52009c00700423a0c08f8247049e16942dd8e711b5a10dc0098e88805b00b412d802d00323a3c748807b049a095c7388039000e364c142805d1d223a3c214800d019a0b540b88e3501b206f40fd81eb0d8609e48e083bb072e1dbc7448e85066e0a746d6402d800e00840068019019a0b54020825f1c963a3c748824f0852364c02e8207052608ec341802d02e238d40de81f901b603ec6d64041800e003400c814f05aa0104748912322d2434c0b9817f207e3f3c24d865b23de0dac04f404180f6003400c80cd000e02ec16a80291d1e098c7388429051200e40b882e705d238d438b8e8301b206f430f832d03e21ab418c4039800e02ec010800d003203340a78e1300720104024c2c30e2d01060038e85038e016c21482d50e163a1c236833909220fc409f86550cae1b0c33383d51bbe20d47444039838e016c1448429000e0b5419f836f1d0e124409f86570cce07e46ef840b01a900b600380bb071d00a600c800d02e6001c05d810a804f094c08f401b801a03346d68093029e006c0bd8e8f002a206c6ef401ba2b23cd4288881a803302142e44007804201ec01c807b000e003401680cd0046006c01380c9003200a4131814d046229dc769870a80730034003802d019a008c00d8019019202c41fb814d1a7e193c38540278046001c006802d019a0314064801900f6009c0a680c114ee00e4125402780f6003401680cd018a032400c80270c9e092c059870a805b001c7ae814b029203040138103005a01e4125402d800e052c00c80b1000e0524014c07b0b2a098a00cc007001a021400c401b872e0e6401480c3029900660b9839a800f01ec0428019009200240038dad001a015c0598023099e01b43bf802d0316014402780fd02560e0c00d808a800f00640038041008a332c74a8a9e8083001c0248085003205a4004884119b23a545514007810a012401180f10082001a02bc00900e601c406f4049803202140248cdd012a020c6454049809202640248019010a02543b4811b010628d2024c085001a12645ac808f164d001e042800700460064024805f00ae085a02fc04516a2020c58f40578012015c6838ca50ed2046c516405780ae019c0b38caf152605a41f44057801a126471388211525012601180191a3602540418cb28077019c7bc40078076003424c8049000e2fdc02b894c800f008c00c8085000e2fa40518214800f021400c8009001a126410a805f17ce2fcc0b48dad000e0d4c5f8804f801211b4048804e80bf003424c808e80af033404782148093008c7db8b6f16e60214078804182ca36aa016c0ef058100ae033848880330034064800102a5003604280f5001a008c0738bfb001a00ec10a8089005636b4011876f00bd00360158dad00320084073800d009214a40ee802d092e0182016c0e700320084006832b005636b43bd80490a5200b42848835016a175c03d804103ba008c93285d502fa16143b7831100ae01949408f930eb202844cc8165134101960158dad01ce0034195877b003200840248529005a142405a85d700f6010401192650baa05f42c2876f00ca053c03d80e7014201d46d740a18142451a03ac3a1206641c424780a680cb039c00c8021001a00ac6d680490a5200b4284883500461dbc188805716f63e4c3ac891713323f2c7e2848f1eb100b600680b50bae00b2030c0190042039c006802b1b5a012418880570326058c7c980ae80831abc016c30502b500360158dad0032008c3b7800d005a010403083c300c901860158dad008203a401080612366008c3b78019001a00b403d80650c9e01d45ce818e80eb076c0754065a27e446419690a480c300ac6d6804101d2008400c852901ce02d42eb8106808300ac6d68019004201043c280f9173229da020c019001a308c02086870a521b1a020c019005636b4011876f0252039c0b1861c801b097c155802b1b5a008412780611a7e105400c802b1b5a008453b8795092e058c011876f0f02015c0738041026e364c4bf81c5001a0a440fc81ef0e7501860158dad00461dbc00c80e70a521e140928163008204dc6c982d71285017e0b2915680af008c01080e71a5600840738057004200ac6d680230ede039c8ab8ce9011232f202bc16519d100ae042802a807f0044964402b804600ac21f80190046039c01f914d2156061c8ab927b22ca149c2888094807f10fc00c802301ce0eac1d29147073249ec293803e80570eec6d583a51b5d0066068801900560e2201fc3a5228e10e48a7850d012900ae08480e700321dec042807b0056015c0c8803f04b6094c6c9805f228a3f2c81d90d10472019405481750225017e00c808507420eac6d6842d00e9015e00c80c3010a01ec011816f029a02fc32781150e2100fe015814f01ce00643bd80850322096c1298d93007e453481990cb227e0b5c1038377011202a201fc019010a01ec1b7845702a100ae03d808500a2470c05a85d70032008c01080bf00ae46d408240198212021403d8023004200ac6bd839900be045403a801903220144080401980ea01ec042805f022a03dc2eb8021236a053c011825b02ee094c6c9803f0d5e006201fc3a11f86432c819914f01e6081c01f848d038e))) (q (q (ReplayFast.packedGroup 5 0x4c0018dad02f6035c005833f06de40d41f8801522b600fc8ac801b0836071c03582090c5e0a0432986bb0b7604e421b800f07aa454a00ac00d00320334008806900f6004c001800b067e00542758029005e00cc1ba8b21011900a600c8011000e0034066807b0026000c005833f002a36b420e836f07e205ec81a80d7029e0b5403587530c5e41cc35d823d07ae454a00acdad083a001c00680cd02f640d406b814f05aa45640e3801500361d4c1049073051e0c34886401b9b5a01a4017803306ea2c8404040159b5a107406b800d019a05ec0a78007023e45041268295006a4332005c00d019a001c03480bb00921c2a001c013000e003400c80cd002201ec05d8021029e0ef40598a772306169400181110036005441a800b05860c14177401b884e0164034800d01f64a2431786330ca61dfc04e801b206a456488d81c70415006e00382d50306453c819849102ad005679981831e69000e00680cd08da053c507840b080a000c7708f35000e29dc8c18f3d038e0b54014849127561b52001c00d019a11b4202840b07e202cc0a7800701f60654001818104de160c18190408027001c0068019019a0044010814f02da05c400983bd08da0fc400a840b080a032c018867f0c5e18c435d863b003600a407d8195012e000c0c083090eb100a623683f100fd006e7e290a7003e3cd200ac013000e00840068019019a02cc2d2846d07e2050c8c183bd02e205b40088069013a02ac6b5862f0c621aec31d8391002a006c8a38f35106a0cec8a9401b87e2060c79988350846452200ac415084e11d40728f3e8027003400c817102da004403480cd000e02ec6d683ad01ae004c3858fc3214a0e6438b927b1ad6105417382e5229e18cc6c98205227d004e008800d003203346d6817b02e205b4034807b029e0cfc1b7809301020fc46b5801f0c5e3cd435d804d08120dd48a98337082e0f52008c007017600840068019019a004c1be927b007e004421a80291d0e012c744807b06de0fc421186d90c8200540b681711bee38d41c88ddf009a0b0c93e401580f60e2400680cd00a2062a008c00d019a001c010837d236636b442f8011029e031c9298eb50286075c08f8253000e0b547488e351d06384c712841d01b60a5426c4013800e00840068019019a00b43ba81c325d200a4747807b002605b40b88df70036005423a85bb12aa46ac385824704c6283c1768053010d00567478e35037a3a1c212800d019a053c21884371b5a1c2c00a8e8901b60dbc0228167067a0fc408d83d50cee07ca00dc00d02e2033497480070176499417284310e160dbc93e83f1009a006a009c00d019a) (ReplayFast.packedGroup 4 0x2612006c07b00c63a5404d8d3680170024042800701c600340228001164e05ac005400d810a142c0038b5b00f600240a380a5010a020a005c1271662359a001c0bd0005002605c8002800f02b4001c08500f6003c00b800b001a004405b800906de0fc43278003000e02ec00a826305ce0ba493e80d301da01346ff814f0eb2004c8418f050bea09dc84c400f800e02ec004800b0c9e283c00781f503c6177c0ad40178022000c00083b10019005600184b3000d004600180070642001c05d82c305dd0026001800700120c8407040098006001c714810d001600341dc80030002048426780110046001c0058345008e187c05d80030bba49f402692e71ede053c1b783f1141e003c000800905aa14f4207843f00aa35ec07f818b04660ba4067858d0afe06042fa8013002a3f147e08fc71f66107c1014015800e00f40018009023601dc2768a508027002c00980151d06007c7984015802e135400a8e4a802f002c738801f1e4d005626a82b71bbd004e7e08f911a8a3dec15b8fb280230374003400f8016005c012807b06e9002e0038003064200340058003000e033c1e08023001e1c2c0b98026801f000c0008009000e02ec059804f00f9002e00180010b91000e00680030192054a001c023000e0b540068019029e0334010801100f6)) (q (ReplayFast.packedGroup 2 0x4403d80630016004c2858005001d004e03d8007028d004600380110136059c0b480371b0e190c6e4401180ce150438d86f12702019c2a0871b0de200ac00983d90021004e003890e801b0214003800b001a05ac0ae800f00ce150438e86a30022010c1664011800e000474a891c801f01ec003897b0002) (q (ReplayFast.packedGroup 1 0x2fcc0338e2714dd0006000803b003900066548d23000201bc6854007800a0084042807b000e002c4b2898300ce389c4904005801a008404280090016) (ReplayFast.packedGroup 0 0x7000a00340108085000601ec0058001042a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29066 : (runProg 6 (evenMask 217) (s29066,get4 s29066 0) p29066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 34] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [23, 46] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h94 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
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
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s29066 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u90 90) u96 96),Z7191,(R u1 Z5 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z5015 u78 78) u106 106),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5652 u63 63) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3254,Z6744,Z3254,Z3254⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4512 u63 63),Z7400,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5258 u86 86) u106 106),Z1129,Z1129⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R Z5755 u106 106) u107 107),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3498,Z6838,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R Z4739 u78 78),Z7614,(R u65 Z424 65)⟩,⟨(R u94 (R u93 Z1474 93) 94),(R Z5361 u90 90),(R u94 (R u93 Z1474 93) 94),(R u94 (R u93 Z1474 93) 94)⟩,⟨Z2443,(R (R Z5833 u45 45) u53 53),Z2443,Z2443⟩,⟨Z3753,Z6933,Z3753,Z3753⟩⟩,⟨⟨Z588,Z4889,Z7818,Z588⟩,⟨Z1770,(R Z5466 u106 106),Z1770,Z1770⟩,⟨Z2761,(R u61 Z6307 61),Z2761,Z2761⟩,⟨(R Z3998 u96 96),Z7076,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4298 u53 53) u90 90),Z7220,(R u65 Z26 65)⟩,⟨Z873,(R (R Z5034 u45 45) u78 78),Z873,Z873⟩,⟨(R u7 Z1992 7),(R (R Z5672 u45 45) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,Z6763,Z3326,Z3326⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4582 u106 106),Z7441,(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1171 71),(R (R Z5280 u86 86) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z5772 u106 106),Z2246,Z2246⟩,⟨Z3569,Z6857,Z3569,Z3569⟩⟩,⟨⟨Z462,(R Z4781 u86 86),(R Z7694 u28 28),Z462⟩,⟨(R u93 Z1592 93),(R (R (R Z5378 u53 53) u90 90) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2489,Z5860,Z2489,Z2489⟩,⟨Z3789,Z6975,Z3789,Z3789⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4932 u78 78) u86 86),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1820,(R (R Z5505 u53 53) u63 63),Z1820,Z1820⟩,⟨Z2855,(R u61 Z6511 61),Z2855,Z2855⟩,⟨(R (R Z4058 u78 78) u90 90),Z7099,(R (R Z4058 u78 78) u90 90),(R (R Z4058 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4346,Z7257,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R (R Z5056 u63 63) u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2038,Z5691,Z2038,Z2038⟩,⟨Z3380,Z6789,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z330 71),(R Z4643 u45 45),(R Z7502 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5306 u63 63) u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2262,(R (R Z5790 u45 45) u107 107),Z2262,Z2262⟩,⟨Z3644,Z6886,Z3644,Z3644⟩⟩,⟨⟨Z520,(R Z4809 u53 53),(R Z7734 u28 28),Z520⟩,⟨(R u65 Z1692 65),(R (R Z5394 u45 45) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R u61 Z6015 61),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3859,Z7002,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4951 u63 63) u78 78) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 Z1856 116),(R (R (R Z5609 u45 45) u96 96) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2888,(R u61 Z6639 61),Z2888,Z2888⟩,⟨(R Z4111 u78 78),(R Z7128 u28 28),(R Z4111 u78 78),(R Z4111 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4470,(R Z7297 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5235 u86 86) u96 96),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2070,(R Z5715 u106 106),Z2070,Z2070⟩,⟨Z3437,Z6814,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z362 71),(R Z4691 u63 63),Z7557,(R u71 Z362 71)⟩,⟨Z1374,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5810 u63 63) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3677,(R Z6907 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z561,(R Z4862 u106 106),(R Z7759 u28 28),Z561⟩,⟨Z1729,(R (R Z5412 u53 53) u90 90),Z1729,Z1729⟩,⟨(R u116 Z2693 116),(R u61 Z6139 61),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3931,Z7048,Z3931,Z3931⟩⟩,⟨⟨Z758,(R Z4995 u78 78),Z758,Z758⟩,⟨Z1903,(R (R Z5626 u45 45) u96 96),Z1903,Z1903⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6723,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R (R Z4219 u86 86) u107 107),Z7152,(R (R Z4219 u86 86) u107 107),(R (R Z4219 u86 86) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4272 u90 90),Z7195,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5019 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R (R Z3258 u125 125) u128 128),Z6749,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4535,Z7406,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5267 u63 63) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5759 u106 106) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3524,(R Z6842 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z440,(R (R Z4747 u53 53) u78 78),(R Z7633 u28 28),Z440⟩,⟨(R u94 (R u93 Z1481 93) 94),(R (R Z5365 u45 45) u90 90),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R Z2453 u107 107),(R Z5839 u53 53),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3759,Z6939,Z3759,Z3759⟩⟩,⟨⟨Z592,(R (R Z4900 u53 53) u63 63),Z7827,Z592⟩,⟨Z1782,(R (R Z5472 u63 63) u106 106),Z1782,Z1782⟩,⟨(R (R Z2770 u118 118) u125 125),(R u61 (R Z6363 u28 28) 61),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4022,Z7081,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4303 u90 90),(R Z7238 u28 28),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z5040 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5677 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3335,Z6774,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4587 u63 63) u106 106),(R Z7448 u28 28),(R u7 Z315 7)⟩,⟨Z1177,(R (R Z5285 u45 45) u86 86),Z1177,Z1177⟩,⟨Z2250,(R Z5776 u106 106),Z2250,Z2250⟩,⟨Z3579,Z6864,Z3579,Z3579⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4788 u90 90),Z7705,(R (R Z490 u90 90) u106 106)⟩,⟨Z1598,(R (R (R Z5382 u45 45) u90 90) u107 107),Z1598,Z1598⟩,⟨(R (R Z2503 u110 110) u128 128),Z5866,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3823,Z6984,Z3823,Z3823⟩⟩,⟨⟨Z657,(R (R (R Z4936 u63 63) u78 78) u86 86),Z657,Z657⟩,⟨Z1827,(R (R Z5590 u45 45) u96 96),Z1827,Z1827⟩,⟨Z2862,(R u61 (R Z6539 u28 28) 61),Z2862,Z2862⟩,⟨(R (R Z4071 u78 78) u96 96),Z7103,(R (R Z4071 u78 78) u96 96),(R (R Z4071 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4362,Z7265,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5198 u86 86) u90 90) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2047,(R Z5697 u63 63),Z2047,Z2047⟩,⟨Z3386,Z6795,Z3386,Z3386⟩⟩,⟨⟨Z334,Z4663,Z7518,Z334⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5312 u63 63) u86 86),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2287,(R (R (R Z5795 u45 45) u63 63) u107 107),Z2287,Z2287⟩,⟨Z3651,Z6893,Z3651,Z3651⟩⟩,⟨⟨(R Z543 u107 107),(R Z4832 u96 96),(R Z7742 u28 28),(R Z543 u107 107)⟩,⟨(R u65 Z1700 65),(R (R Z5399 u53 53) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),(R u61 Z6051 61),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3863,Z7018,Z3863,Z3863⟩⟩,⟨⟨(R u7 Z725 7),(R Z4960 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1861 116),(R (R (R Z5613 u53 53) u96 96) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R u61 Z6675 61),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4190 u86 86) u90 90),(R Z7132 u28 28),(R (R Z4190 u86 86) u90 90),(R (R Z4190 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4483 u45 45),Z7303,Z141⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R (R Z5239 u45 45) u86 86) u96 96),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2074,(R Z5726 u45 45),Z2074,Z2074⟩,⟨Z3446,(R Z6819 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z367 71),Z4702,(R Z7589 u28 28),(R u71 Z367 71)⟩,⟨Z1384,(R (R (R Z5348 u53 53) u90 90) u96 96),Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R (R Z5815 u63 63) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3707,Z6912,Z3707,Z3707⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4867 u63 63) u106 106),(R Z7767 u28 28),(R Z572 u28 28)⟩,⟨Z1750,(R (R Z5416 u63 63) u90 90),Z1750,Z1750⟩,⟨(R u116 (R u84 Z2702 84) 116),(R u61 Z6159 61),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3947,Z7055,Z3947,Z3947⟩⟩,⟨⟨Z774,(R Z5000 u78 78),Z774,Z774⟩,⟨Z1919,(R Z5633 u96 96),Z1919,Z1919⟩,⟨(R u121 Z3057 121),Z6728,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4230 u86 86),Z7157,(R Z4230 u86 86),(R Z4230 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4278 u90 90) u107 107),Z7202,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z5023 u78 78) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5663 u106 106) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z3263 u125 125),Z6753,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z262,(R Z4562 u106 106),Z7416,Z262⟩,⟨(R u7 Z1146 7),(R (R Z5271 u86 86) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R (R Z5763 u45 45) u106 106),Z2207,Z2207⟩,⟨Z3533,(R Z6847 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z452,(R (R Z4768 u86 86) u90 90),Z7662,Z452⟩,⟨Z1553,(R Z5370 u90 90),Z1553,Z1553⟩,⟨Z2463,Z5844,Z2463,Z2463⟩,⟨Z3763,Z6943,Z3763,Z3763⟩⟩,⟨⟨Z596,(R (R (R Z4924 u78 78) u86 86) u96 96),Z7843,Z596⟩,⟨Z1791,(R (R Z5484 u45 45) u53 53),Z1791,Z1791⟩,⟨Z2832,(R u61 Z6407 61),Z2832,Z2832⟩,⟨Z4030,(R Z7085 u28 28),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4310 u63 63) u90 90),Z7244,(R u1 Z36 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5044 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u71 Z2013 71),(R Z5682 u45 45),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,Z6781,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z320 71),(R Z4610 u107 107),Z7456,(R u71 Z320 71)⟩,⟨Z1196,(R (R Z5290 u45 45) u86 86),Z1196,Z1196⟩,⟨Z2254,(R Z5781 u106 106),Z2254,Z2254⟩,⟨Z3615,Z6870,Z3615,Z3615⟩⟩,⟨⟨Z499,(R Z4792 u90 90),Z7713,Z499⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5386 u53 53) u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5871 u53 53) u63 63),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3827,(R Z6992 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4941 u78 78) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1836,(R (R Z5597 u63 63) u96 96),Z1836,Z1836⟩,⟨Z2868,(R u61 (R Z6559 u28 28) 61),Z2868,Z2868⟩,⟨(R (R Z4086 u78 78) u107 107),Z7111,(R (R Z4086 u78 78) u107 107),(R (R Z4086 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4431 u96 96) u106 106),Z7273,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5203 u86 86) u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2053,(R Z5706 u63 63),Z2053,Z2053⟩,⟨Z3415,Z6802,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z338 7),Z4674,(R Z7527 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5319 u45 45) u90 90),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5799 u107 107),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3661,Z6897,Z3661,Z3661⟩⟩,⟨⟨Z547,(R Z4840 u107 107),(R Z7747 u28 28),Z547⟩,⟨Z1706,(R Z5403 u90 90),Z1706,Z1706⟩,⟨Z2632,(R u61 Z6075 61),Z2632,Z2632⟩,⟨Z3875,Z7038,Z3875,Z3875⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4983 u45 45) u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1866,(R (R (R Z5617 u45 45) u96 96) u107 107),Z1866,Z1866⟩,⟨(R u116 Z2923 116),Z6714,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4203 u86 86) u96 96),Z7138,(R (R Z4203 u86 86) u96 96),(R (R Z4203 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4494,(R Z7354 u28 28),(R Z165 u20 20)⟩,⟨Z1077,(R (R Z5245 u86 86) u96 96),Z1077,Z1077⟩,⟨Z2079,(R Z5737 u63 63),Z2079,Z2079⟩,⟨Z3456,(R Z6829 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z387,(R Z4711 u53 53),(R Z7593 u28 28),Z387⟩,⟨Z1391,(R Z5352 u90 90),Z1391,Z1391⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z5820 u45 45),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3713,Z6920,Z3713,Z3713⟩⟩,⟨⟨Z579,(R Z4874 u107 107),Z7787,Z579⟩,⟨(R Z1760 u106 106),(R (R Z5439 u53 53) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R u61 Z6203 61),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3967,Z7063,Z3967,Z3967⟩⟩,⟨⟨Z779,(R Z5006 u78 78),Z779,Z779⟩,⟨Z1924,(R (R Z5639 u53 53) u96 96),Z1924,Z1924⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6734,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R (R Z4239 u53 53) u86 86),Z7164,(R (R Z4239 u53 53) u86 86),(R (R Z4239 u53 53) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4286 u90 90),Z7210,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z5030 u45 45) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R (R Z5668 u53 53) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3320,Z6758,Z3320,Z3320⟩⟩,⟨⟨Z270,(R Z4571 u106 106),(R Z7434 u28 28),Z270⟩,⟨(R u71 Z1163 71),(R (R Z5275 u86 86) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,(R (R (R Z5767 u45 45) u63 63) u106 106),Z2242,Z2242⟩,⟨Z3550,Z6852,Z3550,Z3550⟩⟩,⟨⟨Z456,(R (R Z4775 u86 86) u107 107),(R Z7689 u28 28),Z456⟩,⟨(R Z1578 u63 63),(R (R (R Z5374 u45 45) u90 90) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2479 u64 64),Z5850,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3780,Z6963,Z3780,Z3780⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4928 u78 78) u86 86) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1816 u107 107),(R Z5499 u53 53),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),(R u61 Z6467 61),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩,⟨Z4042,Z7092,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R Z7252 u28 28),(R u1 Z40 1)⟩,⟨Z935,(R (R Z5051 u53 53) u78 78),Z935,Z935⟩,⟨(R u71 Z2021 71),(R (R Z5686 u45 45) u63 63),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3372,Z6785,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z326 71),(R Z4627 u45 45),Z7471,(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5296 u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,(R (R (R Z5785 u53 53) u63 63) u106 106),Z2258,Z2258⟩,⟨Z3619,Z6877,Z3619,Z3619⟩⟩,⟨⟨Z514,(R Z4796 u90 90),Z7724,Z514⟩,⟨(R u1 Z1663 1),(R (R Z5390 u45 45) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R u61 Z5975 61),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3831,(R Z6996 u28 28),Z3831,Z3831⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4946 u78 78) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1846,(R Z5602 u96 96),Z1846,Z1846⟩,⟨Z2874,(R u61 Z6611 61),Z2874,Z2874⟩,⟨(R Z4102 u78 78),Z7122,(R Z4102 u78 78),(R Z4102 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4451 u96 96),Z7284,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5207 u63 63) u86 86) u90 90),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2059,(R Z5711 u106 106),Z2059,Z2059⟩,⟨Z3427,Z6810,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z342 7),Z4682,Z7535,(R u7 Z342 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5324 u90 90),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2332,(R Z5804 u107 107),Z2332,Z2332⟩,⟨Z3670,Z6903,Z3670,Z3670⟩⟩,⟨⟨Z553,Z4847,(R Z7751 u28 28),Z553⟩,⟨Z1723,(R (R Z5407 u63 63) u90 90),Z1723,Z1723⟩,⟨(R u116 Z2643 116),(R u61 Z6103 61),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z3911 u90 90),(R Z7043 u28 28),(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4991 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R Z5622 u96 96) u107 107),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z2957 121),Z6718,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4214 u86 86) u106 106),Z7147,(R (R Z4214 u86 86) u106 106),(R (R Z4214 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4502,Z7378,(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5250 u45 45) u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z5750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3471,Z6833,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R Z4730 u63 63),Z7607,(R u65 Z415 65)⟩,⟨(R u84 Z1429 84),(R Z5356 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2431,(R Z5825 u45 45),Z2431,Z2431⟩,⟨Z3719,Z6927,Z3719,Z3719⟩⟩,⟨⟨Z584,(R Z4881 u45 45),Z7808,Z584⟩,⟨(R Z1764 u106 106),(R Z5446 u45 45),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R u61 (R Z6255 u28 28) 61),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨(R Z3983 u86 86),Z7071,(R Z3983 u86 86),(R Z3983 u86 86)⟩⟩,⟨⟨Z802,(R (R Z5011 u63 63) u78 78),Z802,Z802⟩,⟨Z1937,(R Z5645 u96 96),Z1937,Z1937⟩,⟨(R u116 Z3105 116),Z6740,(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4250 u63 63) u86 86),Z7181,(R (R Z4250 u63 63) u86 86),(R (R Z4250 u63 63) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4266 u90 90),(R Z7192 u28 28),(R u1 Z6 1)⟩,⟨(R Z809 u96 96),(R (R Z5016 u78 78) u106 106),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5653 u106 106),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3255,Z6745,Z3255,Z3255⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4514 u106 106),(R Z7401 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5260 u45 45) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R Z5756 u106 106) u107 107),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3501,(R Z6839 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z4740 u78 78),Z7623,(R u65 Z427 65)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R (R Z5362 u63 63) u90 90),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨(R Z2449 u107 107),(R Z5835 u45 45),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3754,Z6935,Z3754,Z3754⟩⟩,⟨⟨Z589,Z4891,Z7820,Z589⟩,⟨Z1771,(R Z5467 u106 106),Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R u61 (R Z6311 u28 28) 61),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4002,Z7077,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4299 u53 53) u90 90),Z7223,(R u65 Z27 65)⟩,⟨Z881,(R (R (R Z5035 u45 45) u63 63) u78 78),Z881,Z881⟩,⟨(R u7 Z1993 7),(R Z5673 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3327,Z6764,Z3327,Z3327⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4583 u106 106),(R Z7444 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1172 71),(R (R Z5282 u86 86) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2247,(R (R Z5773 u63 63) u106 106),Z2247,Z2247⟩,⟨Z3570,Z6858,Z3570,Z3570⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4783 u63 63) u86 86),(R Z7696 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨(R u93 Z1594 93),(R (R Z5379 u90 90) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2498,(R Z5861 u63 63),Z2498,Z2498⟩,⟨Z3818,Z6976,Z3818,Z3818⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4933 u53 53) u78 78) u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1822,(R Z5587 u96 96),Z1822,Z1822⟩,⟨Z2856,(R u61 Z6515 61),Z2856,Z2856⟩,⟨(R (R Z4059 u78 78) u90 90),Z7100,(R (R Z4059 u78 78) u90 90),(R (R Z4059 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4354 u53 53),Z7258,(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R (R Z5193 u86 86) u90 90),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2041,(R Z5692 u63 63),Z2041,Z2041⟩,⟨Z3382,Z6790,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z331 71),Z4650,Z7505,(R u71 Z331 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5308 u53 53) u86 86),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2265,(R (R Z5791 u45 45) u107 107),Z2265,Z2265⟩,⟨Z3645,Z6888,Z3645,Z3645⟩⟩,⟨⟨Z525,(R Z4812 u63 63),(R Z7735 u28 28),Z525⟩,⟨(R u65 Z1694 65),(R (R Z5395 u45 45) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 Z6019 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3860,Z7009,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z720 7),(R Z4954 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1857,(R (R Z5610 u96 96) u106 106),Z1857,Z1857⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R u61 Z6651 61),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4114 u78 78),(R Z7129 u28 28),(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4474 u106 106),Z7299,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5236 u86 86) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2071,(R (R Z5716 u63 63) u106 106),Z2071,Z2071⟩,⟨Z3441,Z6815,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z363 71),(R Z4695 u53 53),Z7561,(R u71 Z363 71)⟩,⟨Z1377,(R (R (R Z5344 u45 45) u90 90) u96 96),Z1377,Z1377⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5812 u53 53) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3689,Z6909,Z3689,Z3689⟩⟩,⟨⟨Z564,(R (R Z4864 u53 53) u106 106),(R Z7760 u28 28),Z564⟩,⟨Z1731,(R (R Z5413 u53 53) u90 90),Z1731,Z1731⟩,⟨(R u116 (R u84 Z2696 84) 116),(R u61 Z6143 61),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨(R Z3935 u106 106),Z7049,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩,⟨⟨Z768,(R Z4996 u78 78),Z768,Z768⟩,⟨Z1905,(R (R (R Z5628 u45 45) u53 53) u96 96),Z1905,Z1905⟩,⟨(R u121 Z3045 121),Z6725,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4221 u45 45) u86 86),Z7153,(R (R Z4221 u45 45) u86 86),(R (R Z4221 u45 45) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4274 u90 90) u106 106),Z7197,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5020 u63 63) u78 78) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,Z5660,Z1963,Z1963⟩,⟨(R (R Z3259 u125 125) u128 128),Z6750,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4542,Z7412,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5268 u86 86) u106 106) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R (R (R Z5760 u63 63) u106 106) u107 107),Z2194,Z2194⟩,⟨Z3528,(R Z6843 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z441,(R Z4748 u78 78),Z7636,Z441⟩,⟨(R u93 Z1485 93),(R Z5366 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2454,Z5840,Z2454,Z2454⟩,⟨Z3760,Z6940,Z3760,Z3760⟩⟩,⟨⟨Z593,(R Z4903 u63 63),Z7829,Z593⟩,⟨Z1787,(R Z5476 u107 107),Z1787,Z1787⟩,⟨(R Z2771 u125 125),(R u61 Z6375 61),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z4023,Z7082,Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4306 u90 90),Z7240,(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R (R Z5041 u63 63) u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2007 71),(R Z5678 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3337,Z6775,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z316 7),(R Z4594 u107 107),(R Z7449 u28 28),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5286 u45 45) u86 86),Z1182,Z1182⟩,⟨Z2251,(R Z5777 u106 106),Z2251,Z2251⟩,⟨Z3610,Z6865,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4789 u90 90) u106 106),Z7707,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1604 u96 96),(R (R Z5383 u90 90) u107 107),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5867 u63 63),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3824,Z6985,Z3824,Z3824⟩⟩,⟨⟨Z663,(R (R Z4937 u78 78) u90 90),Z663,Z663⟩,⟨Z1829,(R (R Z5594 u53 53) u96 96),Z1829,Z1829⟩,⟨Z2864,(R u61 (R Z6543 u28 28) 61),Z2864,Z2864⟩,⟨(R Z4074 u78 78),Z7106,(R Z4074 u78 78),(R Z4074 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4366 u63 63),Z7267,(R u65 Z67 65)⟩,⟨Z969,(R (R (R Z5200 u45 45) u86 86) u90 90),Z969,Z969⟩,⟨Z2049,(R Z5703 u53 53),Z2049,Z2049⟩,⟨Z3388,(R Z6796 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z335 7),Z4666,(R Z7523 u28 28),(R u7 Z335 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5314 u90 90) u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2288,(R Z5796 u107 107),Z2288,Z2288⟩,⟨Z3653,Z6894,Z3653,Z3653⟩⟩,⟨⟨(R Z544 u107 107),(R Z4836 u96 96),(R Z7743 u28 28),(R Z544 u107 107)⟩,⟨(R u65 Z1701 65),(R Z5400 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),(R u61 Z6059 61),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3864,Z7019,Z3864,Z3864⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4962 u53 53) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1862,(R (R Z5614 u96 96) u106 106),Z1862,Z1862⟩,⟨(R u116 Z2910 116),(R u61 Z6691 61),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R (R Z4191 u86 86) u90 90),(R Z7133 u28 28),(R (R Z4191 u86 86) u90 90),(R (R Z4191 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4484 u45 45),Z7313,(R Z162 u20 20)⟩,⟨(R u93 Z1064 93),(R (R Z5240 u86 86) u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,(R (R Z5728 u45 45) u53 53),Z2076,Z2076⟩,⟨Z3452,Z6821,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z368 71),Z4703,(R Z7590 u28 28),(R u71 Z368 71)⟩,⟨Z1388,(R (R Z5349 u90 90) u96 96),Z1388,Z1388⟩,⟨Z2401,(R (R Z5816 u63 63) u107 107),Z2401,Z2401⟩,⟨Z3708,Z6913,Z3708,Z3708⟩⟩,⟨⟨Z575,(R Z4869 u107 107),Z7769,Z575⟩,⟨Z1751,(R (R Z5417 u63 63) u90 90),Z1751,Z1751⟩,⟨(R u116 Z2703 116),(R u61 Z6175 61),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3955,(R Z7058 u28 28),Z3955,Z3955⟩⟩,⟨⟨Z775,(R (R Z5001 u63 63) u78 78),Z775,Z775⟩,⟨Z1920,(R (R Z5634 u53 53) u96 96),Z1920,Z1920⟩,⟨(R u121 Z3059 121),Z6731,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4231 u86 86),Z7160,(R Z4231 u86 86),(R Z4231 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4281 u45 45) u90 90),Z7203,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z5024 u78 78) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5664 u45 45) u106 106),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3317,(R Z6754 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z267,(R Z4566 u106 106),Z7418,Z267⟩,⟨(R u7 Z1148 7),(R (R Z5272 u86 86) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R (R Z5764 u45 45) u53 53) u106 106),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3534,Z6848,Z3534,Z3534⟩⟩,⟨⟨Z453,(R (R Z4771 u86 86) u96 96),Z7667,Z453⟩,⟨Z1558,(R Z5371 u90 90),Z1558,Z1558⟩,⟨(R (R Z2475 u46 46) u64 64),Z5845,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3764,(R Z6949 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z597,(R (R Z4925 u78 78) u86 86),Z7845,Z597⟩,⟨(R Z1813 u107 107),(R Z5486 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u53 53),(R u61 (R Z6411 u28 28) 61),(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z4031,Z7087,Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4311 u63 63) u90 90),(R Z7249 u28 28),(R u1 Z37 1)⟩,⟨Z917,(R Z5045 u78 78),Z917,Z917⟩,⟨(R u71 Z2016 71),(R (R Z5683 u45 45) u53 53),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,Z6782,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z321 71),(R Z4614 u107 107),Z7463,(R u71 Z321 71)⟩,⟨Z1197,(R (R (R Z5291 u45 45) u63 63) u86 86),Z1197,Z1197⟩,⟨Z2255,(R (R Z5782 u63 63) u106 106),Z2255,Z2255⟩,⟨Z3616,Z6873,Z3616,Z3616⟩⟩,⟨⟨Z503,(R Z4793 u90 90),Z7714,Z503⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5387 u90 90) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5872 u63 63),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3828,(R Z6993 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4942 u78 78) u90 90) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1839 u52 52),(R (R Z5598 u96 96) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2869,(R u61 (R Z6567 u28 28) 61),Z2869,Z2869⟩,⟨(R Z4094 u78 78),(R Z7118 u28 28),(R Z4094 u78 78),(R Z4094 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4434 u96 96) u107 107),Z7274,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5204 u53 53) u86 86) u90 90),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2054,(R Z5707 u63 63),Z2054,Z2054⟩,⟨Z3422,Z6807,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z339 7),Z4675,(R Z7530 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5320 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u106 106) u107 107),(R Z5800 u107 107),(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3663,Z6900,Z3663,Z3663⟩⟩,⟨⟨Z548,(R Z4841 u45 45),(R Z7748 u28 28),Z548⟩,⟨Z1712,(R (R Z5404 u53 53) u90 90),Z1712,Z1712⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6083 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3881,Z7039,Z3881,Z3881⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4985 u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R (R Z5619 u96 96) u107 107),Z1871,Z1871⟩,⟨(R (R Z2928 u118 118) u128 128),Z6715,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4206 u86 86),Z7140,(R Z4206 u86 86),(R Z4206 u86 86)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4495,(R Z7355 u28 28),(R Z166 u20 20)⟩,⟨Z1079,(R Z5247 u86 86),Z1079,Z1079⟩,⟨Z2080,Z5741,Z2080,Z2080⟩,⟨Z3458,Z6830,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z389 1),(R Z4715 u53 53),(R Z7594 u28 28),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5353 u90 90) u106 106),Z1392,Z1392⟩,⟨(R Z2426 u63 63),(R Z5821 u45 45),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3715,(R Z6922 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z581,(R (R Z4875 u63 63) u107 107),Z7798,Z581⟩,⟨Z1761,(R (R Z5442 u63 63) u96 96),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2708 84) 116),(R u61 Z6215 61),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨(R Z3971 u63 63),Z7064,(R Z3971 u63 63),(R Z3971 u63 63)⟩⟩,⟨⟨Z780,(R (R Z5008 u53 53) u78 78),Z780,Z780⟩,⟨Z1925,(R Z5640 u96 96),Z1925,Z1925⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6735,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z4243 u86 86),Z7166,(R Z4243 u86 86),(R Z4243 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4294 u90 90),Z7211,(R u65 Z22 65)⟩,⟨Z859,(R (R Z5031 u45 45) u78 78),Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z5669 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z6759,Z3321,Z3321⟩⟩,⟨⟨Z286,(R (R Z4575 u53 53) u106 106),Z7437,Z286⟩,⟨(R u71 Z1165 71),(R (R (R Z5276 u63 63) u86 86) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,(R Z5768 u106 106),Z2243,Z2243⟩,⟨Z3564,Z6853,Z3564,Z3564⟩⟩,⟨⟨Z459,(R (R Z4776 u45 45) u86 86),(R Z7690 u28 28),Z459⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5375 u90 90) u106 106),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5856 u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3782,Z6964,Z3782,Z3782⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4929 u45 45) u78 78) u86 86),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1817 u107 107),Z5500,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2852,(R u61 Z6479 61),Z2852,Z2852⟩,⟨(R Z4046 u63 63),Z7095,(R Z4046 u63 63),(R Z4046 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4330 u106 106),(R Z7253 u28 28),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R Z5052 u53 53) u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2022 71),Z5687,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3373,Z6786,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z327 71),(R Z4630 u45 45),Z7479,(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R (R Z5297 u63 63) u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2259,(R Z5786 u106 106),Z2259,Z2259⟩,⟨Z3620,Z6878,Z3620,Z3620⟩⟩,⟨⟨Z515,(R Z4797 u90 90),Z7727,Z515⟩,⟨(R u1 Z1666 1),(R (R Z5391 u45 45) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),(R u61 (R Z5991 u28 28) 61),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3832,(R Z6997 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4948 u53 53) u78 78) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 Z1847 116),(R (R Z5604 u53 53) u96 96),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2876,(R u61 Z6615 61),Z2876,Z2876⟩,⟨(R Z4103 u78 78),Z7123,(R Z4103 u78 78),(R Z4103 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4462 u96 96),Z7287,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5210 u86 86),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2061,(R Z5712 u106 106),Z2061,Z2061⟩,⟨Z3428,Z6811,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z343 7),Z4683,Z7541,(R u7 Z343 7)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5340 u90 90) u96 96),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2334,(R Z5805 u107 107),Z2334,Z2334⟩,⟨Z3672,Z6904,Z3672,Z3672⟩⟩,⟨⟨Z555,(R Z4848 u63 63),(R Z7753 u28 28),Z555⟩,⟨Z1724,(R (R Z5408 u53 53) u90 90),Z1724,Z1724⟩,⟨(R u116 Z2645 116),(R u61 Z6111 61),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3915,Z7045,Z3915,Z3915⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4992 u78 78) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,(R (R Z5623 u96 96) u107 107),Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4215 u86 86) u106 106),Z7148,(R (R Z4215 u86 86) u106 106),(R (R Z4215 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨Z189,Z4506,Z7379,Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5255 u86 86),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5752 u63 63),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,Z6834,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R Z4731 u63 63),Z7608,(R u65 Z418 65)⟩,⟨Z1430,(R Z5357 u90 90),Z1430,Z1430⟩,⟨Z2435,(R Z5826 u45 45),Z2435,Z2435⟩,⟨Z3724,Z6928,Z3724,Z3724⟩⟩,⟨⟨Z585,Z4883,Z7809,Z585⟩,⟨Z1765,(R Z5450 u53 53),Z1765,Z1765⟩,⟨(R u116 Z2713 116),(R u61 Z6267 61),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨(R Z3986 u90 90),(R Z7072 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5012 u78 78) u106 106) u107 107),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5646 u63 63) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z3106 116),Z6741,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4251 u63 63) u86 86),Z7185,(R (R Z4251 u63 63) u86 86),(R (R Z4251 u63 63) u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4270 u90 90),Z7193,(R u1 Z7 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z5017 u53 53) u78 78) u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1951,(R Z5655 u45 45),Z1951,Z1951⟩,⟨Z3256,Z6747,Z3256,Z3256⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4530,Z7402,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5261 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R (R Z5757 u53 53) u106 106) u107 107),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3503,(R Z6840 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4741 u78 78) u106 106),Z7627,(R u65 Z428 65)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R (R Z5363 u90 90) u106 106),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨Z2451,(R (R Z5837 u45 45) u63 63),Z2451,Z2451⟩,⟨Z3756,(R Z6936 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z590,(R Z4893 u63 63),Z7823,Z590⟩,⟨Z1773,(R (R Z5469 u53 53) u106 106),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),(R u61 Z6323 61),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4010 u106 106),Z7078,(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4300 u53 53) u90 90),Z7227,(R u65 Z30 65)⟩,⟨Z882,(R Z5036 u78 78),Z882,Z882⟩,⟨(R u7 Z1995 7),(R Z5674 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,(R Z6769 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4585 u63 63) u106 106),(R Z7445 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R (R Z5283 u86 86) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2248,(R Z5774 u106 106),Z2248,Z2248⟩,⟨Z3572,Z6859,Z3572,Z3572⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4786 u90 90) u96 96),Z7698,(R (R Z488 u78 78) u106 106)⟩,⟨(R u93 Z1595 93),(R (R Z5380 u90 90) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5862 u63 63),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3820,Z6977,Z3820,Z3820⟩⟩,⟨⟨Z653,(R (R Z4934 u78 78) u86 86),Z653,Z653⟩,⟨Z1823,(R (R Z5588 u96 96) u106 106),Z1823,Z1823⟩,⟨Z2859,(R u61 Z6519 61),Z2859,Z2859⟩,⟨(R Z4062 u78 78),Z7101,(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4356 u53 53),Z7261,(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R (R Z5196 u86 86) u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2042,(R Z5694 u53 53),Z2042,Z2042⟩,⟨Z3384,Z6792,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z332 71),Z4654,(R Z7512 u28 28),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5309 u53 53) u63 63) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2285,(R (R (R Z5792 u45 45) u53 53) u107 107),Z2285,Z2285⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩,⟨⟨Z540,(R Z4826 u96 96),(R Z7737 u28 28),Z540⟩,⟨(R u65 Z1695 65),(R (R (R Z5396 u45 45) u63 63) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z6031 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3861,Z7016,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4956 u78 78) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1858 116),(R (R Z5611 u96 96) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R u61 Z6659 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4115 u78 78),(R Z7130 u28 28),(R Z4115 u78 78),(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4478 u107 107),Z7300,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R (R (R Z5237 u86 86) u96 96) u106 106),Z1023,Z1023⟩,⟨Z2072,(R Z5722 u107 107),Z2072,Z2072⟩,⟨Z3443,Z6817,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z364 71),Z4698,Z7581,(R u71 Z364 71)⟩,⟨Z1379,(R (R Z5345 u90 90) u96 96),Z1379,Z1379⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5813 u53 53) u63 63) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3691,Z6910,Z3691,Z3691⟩⟩,⟨⟨(R Z569 u28 28),(R Z4865 u106 106),(R Z7763 u28 28),(R Z569 u28 28)⟩,⟨Z1734,(R (R (R Z5414 u53 53) u63 63) u90 90),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2699 84) 116),(R u61 Z6151 61),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R Z3939 u107 107),Z7050,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z770,(R (R Z4998 u53 53) u78 78),Z770,Z770⟩,⟨Z1911,(R (R Z5630 u45 45) u96 96),Z1911,Z1911⟩,⟨(R u121 Z3048 121),Z6726,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4226 u86 86),Z7154,(R Z4226 u86 86),(R Z4226 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4275 u90 90) u106 106),Z7198,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5021 u45 45) u78 78) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5661,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6751,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4547,(R Z7413 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5269 u45 45) u86 86) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R (R Z5761 u45 45) u106 106),Z2196,Z2196⟩,⟨Z3530,(R Z6844 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z446,(R Z4749 u78 78),(R Z7645 u28 28),Z446⟩,⟨(R u93 Z1487 93),(R Z5367 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2459,Z5841,Z2459,Z2459⟩,⟨Z3761,Z6941,Z3761,Z3761⟩⟩,⟨⟨Z594,(R (R (R Z4921 u78 78) u86 86) u90 90),Z7834,Z594⟩,⟨Z1788,(R (R Z5477 u53 53) u107 107),Z1788,Z1788⟩,⟨Z2825,(R u61 Z6383 61),Z2825,Z2825⟩,⟨Z4026,Z7083,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4307 u90 90),Z7241,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R Z5042 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2010 71),(R (R Z5679 u63 63) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3339,Z6779,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z317 7),(R Z4602 u107 107),(R Z7450 u28 28),(R u7 Z317 7)⟩,⟨Z1184,(R (R Z5287 u45 45) u86 86),Z1184,Z1184⟩,⟨Z2252,(R (R Z5778 u63 63) u106 106),Z2252,Z2252⟩,⟨Z3611,Z6866,Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4790 u90 90) u107 107),Z7708,(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1614,(R (R Z5384 u90 90) u107 107),Z1614,Z1614⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5868 u63 63),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3825,Z6987,Z3825,Z3825⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4939 u78 78) u90 90) u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1831,(R Z5595 u96 96),Z1831,Z1831⟩,⟨Z2865,(R u61 (R Z6551 u28 28) 61),Z2865,Z2865⟩,⟨(R Z4078 u78 78),Z7107,(R Z4078 u78 78),(R Z4078 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4422 u96 96),Z7268,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5201 u86 86) u90 90),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2050,(R (R Z5704 u53 53) u63 63),Z2050,Z2050⟩,⟨Z3390,Z6797,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z336 7),Z4667,(R Z7524 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5315 u90 90),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5797 u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3656,Z6895,Z3656,Z3656⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4837 u63 63) u96 96),(R Z7744 u28 28),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),(R Z5401 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R u61 (R Z6063 u28 28) 61),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3866,Z7027,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4979 u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 Z1863 116),(R (R Z5615 u96 96) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2911 116),(R u61 Z6699 61),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R Z4194 u86 86),(R Z7134 u28 28),(R Z4194 u86 86),(R Z4194 u86 86)⟩⟩⟩,⟨⟨⟨Z163,Z4486,Z7336,Z163⟩,⟨(R u93 Z1067 93),(R (R (R Z5243 u53 53) u86 86) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2077,(R Z5734 u53 53),Z2077,Z2077⟩,⟨Z3454,Z6823,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z369 71),(R Z4706 u63 63),(R Z7591 u28 28),(R u71 Z369 71)⟩,⟨Z1389,(R (R Z5350 u90 90) u96 96),Z1389,Z1389⟩,⟨Z2406,(R Z5817 u45 45),Z2406,Z2406⟩,⟨Z3710,Z6914,Z3710,Z3710⟩⟩,⟨⟨Z576,(R Z4870 u107 107),Z7777,Z576⟩,⟨Z1757,(R (R Z5433 u96 96) u106 106),Z1757,Z1757⟩,⟨(R u116 Z2704 116),(R u61 Z6183 61),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨(R Z3959 u53 53),Z7060,(R Z3959 u53 53),(R Z3959 u53 53)⟩⟩,⟨⟨Z777,(R (R Z5002 u78 78) u106 106),Z777,Z777⟩,⟨Z1921,(R Z5636 u96 96),Z1921,Z1921⟩,⟨(R Z3069 u107 107),Z6732,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R Z4235 u86 86),Z7162,(R Z4235 u86 86),(R Z4235 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4282 u45 45) u90 90),Z7204,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R Z5027 u78 78) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5665 u106 106),Z1977,Z1977⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨Z268,(R Z4568 u106 106),Z7419,Z268⟩,⟨(R u7 Z1149 7),(R (R (R Z5273 u53 53) u86 86) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z5765 u45 45) u106 106),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3545,Z6850,Z3545,Z3545⟩⟩,⟨⟨Z454,(R Z4772 u86 86),Z7668,Z454⟩,⟨Z1559,(R (R Z5372 u63 63) u90 90),Z1559,Z1559⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5848 u53 53),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3776,Z6960,Z3776,Z3776⟩⟩,⟨⟨Z598,(R (R Z4926 u78 78) u86 86),Z598,Z598⟩,⟨Z1814,Z5489,Z1814,Z1814⟩,⟨(R (R Z2849 u53 53) u63 63),(R u61 Z6423 61),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩,⟨Z4038,Z7088,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4318 u96 96),(R Z7250 u28 28),(R u1 Z38 1)⟩,⟨Z928,(R (R Z5046 u63 63) u78 78),Z928,Z928⟩,⟨(R u71 Z2018 71),(R Z5684 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z6783 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4618 u63 63) u107 107),Z7469,(R u71 Z322 71)⟩,⟨Z1202,(R (R Z5294 u53 53) u86 86),Z1202,Z1202⟩,⟨Z2256,(R (R Z5783 u53 53) u106 106),Z2256,Z2256⟩,⟨Z3617,Z6874,Z3617,Z3617⟩⟩,⟨⟨Z509,(R Z4794 u90 90),Z7719,Z509⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5388 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R u61 Z5959 61),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3829,(R Z6994 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4944 u45 45) u78 78) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1843 u52 52),(R (R Z5599 u96 96) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2872,(R u61 Z6587 61),Z2872,Z2872⟩,⟨(R Z4097 u78 78),Z7120,(R Z4097 u78 78),(R Z4097 u78 78)⟩⟩⟩,⟨⟨⟨Z87,(R Z4446 u96 96),Z7279,Z87⟩,⟨(R u84 Z1007 84),(R (R Z5205 u86 86) u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2057,(R (R Z5708 u106 106) u107 107),Z2057,Z2057⟩,⟨Z3424,(R Z6808 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R Z4678 u53 53),Z7532,(R u7 Z340 7)⟩,⟨Z1341,(R Z5321 u90 90),Z1341,Z1341⟩,⟨(R Z2293 u107 107),(R (R Z5801 u63 63) u107 107),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3665,Z6901,Z3665,Z3665⟩⟩,⟨⟨Z550,Z4842,(R Z7749 u28 28),Z550⟩,⟨Z1715,(R Z5405 u90 90),Z1715,Z1715⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R u61 Z6087 61),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3895,Z7040,Z3895,Z3895⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4987 u53 53) u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1893 u45 45),(R (R Z5620 u96 96) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2955 121),Z6716,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4207 u86 86),Z7145,(R Z4207 u86 86),(R Z4207 u86 86)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4498 u53 53),(R Z7356 u28 28),(R u84 Z181 84)⟩,⟨Z1082,(R (R Z5248 u86 86) u106 106),Z1082,Z1082⟩,⟨Z2081,Z5745,Z2081,Z2081⟩,⟨Z3469,Z6831,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),Z4722,Z7602,(R u1 Z392 1)⟩,⟨Z1393,(R (R Z5354 u90 90) u107 107),Z1393,Z1393⟩,⟨Z2429,(R Z5823 u45 45),Z2429,Z2429⟩,⟨Z3716,Z6924,Z3716,Z3716⟩⟩,⟨⟨Z582,(R Z4877 u45 45),Z7799,Z582⟩,⟨(R Z1762 u106 106),(R Z5444 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R u61 Z6219 61),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R Z3974 u78 78),Z7068,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩,⟨⟨Z783,(R Z5009 u78 78),Z783,Z783⟩,⟨Z1928,(R Z5641 u96 96),Z1928,Z1928⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6737,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨(R Z4246 u86 86),Z7167,(R Z4246 u86 86),(R Z4246 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4295 u90 90),(R Z7217 u28 28),(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z5032 u45 45) u53 53) u78 78),Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z5670 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3323,Z6760,Z3323,Z3323⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4578 u106 106),Z7439,(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1167 71),(R (R (R Z5277 u45 45) u86 86) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,(R (R Z5770 u53 53) u106 106),Z2244,Z2244⟩,⟨Z3566,Z6855,Z3566,Z3566⟩⟩,⟨⟨Z460,(R Z4777 u86 86),(R Z7692 u28 28),Z460⟩,⟨(R u93 Z1590 93),(R (R Z5376 u90 90) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2485,(R Z5858 u53 53),Z2485,Z2485⟩,⟨Z3783,Z6966,Z3783,Z3783⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4930 u78 78) u86 86),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1818,(R Z5503 u53 53),Z1818,Z1818⟩,⟨Z2853,(R u61 (R Z6495 u28 28) 61),Z2853,Z2853⟩,⟨(R (R Z4054 u78 78) u86 86),Z7096,(R (R Z4054 u78 78) u86 86),(R (R Z4054 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4334 u107 107),(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5053 u53 53) u63 63) u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2023 71),(R Z5689 u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3375,Z6787,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z328 71),(R Z4631 u45 45),Z7494,(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),(R Z5301 u86 86),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2260,(R (R Z5787 u63 63) u106 106),Z2260,Z2260⟩,⟨Z3632,Z6880,Z3632,Z3632⟩⟩,⟨⟨Z517,(R (R Z4798 u63 63) u90 90),Z7729,Z517⟩,⟨(R u1 Z1672 1),(R (R Z5392 u45 45) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,(R u61 Z6003 61),Z2556,Z2556⟩,⟨Z3854,(R Z6998 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4949 u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1849,(R Z5606 u96 96),Z1849,Z1849⟩,⟨Z2877,(R u61 Z6631 61),Z2877,Z2877⟩,⟨(R (R Z4106 u53 53) u78 78),Z7124,(R (R Z4106 u53 53) u78 78),(R (R Z4106 u53 53) u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4463 u96 96),Z7289,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5212 u86 86) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2067,(R (R Z5713 u53 53) u106 106),Z2067,Z2067⟩,⟨Z3430,Z6812,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z344 7),Z4686,Z7547,(R u7 Z344 7)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z5341 u90 90) u96 96),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2336,(R (R Z5806 u63 63) u107 107),Z2336,Z2336⟩,⟨Z3674,Z6905,Z3674,Z3674⟩⟩,⟨⟨Z557,(R (R Z4859 u106 106) u107 107),(R Z7754 u28 28),Z557⟩,⟨Z1726,(R Z5410 u90 90),Z1726,Z1726⟩,⟨(R u116 Z2648 116),(R u61 Z6127 61),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z3923 u96 96),Z7046,(R Z3923 u96 96),(R Z3923 u96 96)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4993 u78 78) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1900,(R (R (R Z5624 u63 63) u96 96) u107 107),Z1900,Z1900⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4216 u86 86) u106 106),Z7149,(R (R Z4216 u86 86) u106 106),(R (R Z4216 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨Z194,Z4507,Z7398,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5256 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5753 u45 45) u106 106) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4734 u78 78) u86 86),Z7609,(R u65 Z421 65)⟩,⟨(R u84 Z1440 84),(R (R Z5359 u53 53) u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2437,(R (R Z5827 u45 45) u63 63),Z2437,Z2437⟩,⟨Z3732,Z6929,Z3732,Z3732⟩⟩,⟨⟨Z586,Z4887,Z7812,Z586⟩,⟨Z1767,(R Z5460 u53 53),Z1767,Z1767⟩,⟨Z2757,(R u61 Z6279 61),Z2757,Z2757⟩,⟨(R Z3988 u90 90),Z7074,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5013 u45 45) u78 78) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1946 u46 46),(R (R Z5648 u53 53) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z3117 116),Z6742,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4254 u90 90),Z7188,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4271 u90 90),Z7194,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5018 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1954,Z5656,Z1954,Z1954⟩,⟨Z3257,Z6748,Z3257,Z3257⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4531,Z7403,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5266 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R Z5758 u106 106) u107 107),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3505,(R Z6841 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z436,(R Z4745 u78 78),Z7629,Z436⟩,⟨(R u94 (R u93 Z1478 93) 94),(R (R Z5364 u90 90) u107 107),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,⟨(R Z2452 u107 107),Z5838,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3757,Z6938,Z3757,Z3757⟩⟩,⟨⟨Z591,(R Z4897 u63 63),Z7824,Z591⟩,⟨Z1779,(R Z5470 u106 106),Z1779,Z1779⟩,⟨(R (R Z2769 u118 118) u125 125),(R u61 Z6335 61),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4014 u107 107),Z7079,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4302 u90 90),Z7230,(R u65 Z31 65)⟩,⟨Z884,(R (R Z5038 u53 53) u78 78),Z884,Z884⟩,⟨(R u7 Z1996 7),(R (R Z5676 u53 53) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,Z6773,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4586 u63 63) u106 106),(R Z7446 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5284 u63 63) u86 86) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2249,(R (R Z5775 u53 53) u106 106),Z2249,Z2249⟩,⟨Z3574,Z6860,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4787 u90 90),Z7701,(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1597,(R (R (R Z5381 u63 63) u90 90) u106 106),Z1597,Z1597⟩,⟨(R Z2502 u110 110),(R Z5864 u53 53),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3821,(R Z6982 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z654,(R (R Z4935 u78 78) u86 86),Z654,Z654⟩,⟨Z1825,(R (R Z5589 u96 96) u107 107),Z1825,Z1825⟩,⟨Z2860,(R u61 Z6523 61),Z2860,Z2860⟩,⟨(R (R Z4070 u78 78) u96 96),Z7102,(R (R Z4070 u78 78) u96 96),(R (R Z4070 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4358,Z7262,(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R (R Z5197 u86 86) u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2044,Z5696,Z2044,Z2044⟩,⟨Z3385,Z6794,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z333 71),Z4655,Z7515,(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),(R Z5310 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2286,(R (R Z5794 u45 45) u107 107),Z2286,Z2286⟩,⟨Z3649,(R Z6891 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4828 u96 96) u106 106),(R Z7741 u28 28),(R Z541 u107 107)⟩,⟨(R u65 Z1698 65),(R Z5397 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R u61 Z6043 61),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3862,Z7017,Z3862,Z3862⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4958 u45 45) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1859,(R (R Z5612 u96 96) u106 106),Z1859,Z1859⟩,⟨(R (R Z2902 u54 54) u64 64),(R u61 Z6663 61),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R (R Z4118 u63 63) u78 78),(R Z7131 u28 28),(R (R Z4118 u63 63) u78 78),(R (R Z4118 u63 63) u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4481 u45 45),Z7302,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z5238 u86 86) u96 96) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2073,(R Z5723 u107 107),Z2073,Z2073⟩,⟨Z3445,Z6818,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z365 71),Z4699,Z7584,(R u71 Z365 71)⟩,⟨Z1381,(R (R Z5346 u90 90) u96 96),Z1381,Z1381⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5814 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3696,Z6911,Z3696,Z3696⟩⟩,⟨⟨(R Z571 u28 28),(R Z4866 u106 106),(R Z7765 u28 28),(R Z571 u28 28)⟩,⟨Z1744,(R Z5415 u90 90),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2701 84) 116),(R u61 Z6155 61),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R Z3943 u45 45),Z7052,(R Z3943 u45 45),(R Z3943 u45 45)⟩⟩,⟨⟨Z771,(R Z4999 u78 78),Z771,Z771⟩,⟨Z1914,(R Z5632 u96 96),Z1914,Z1914⟩,⟨(R u121 Z3055 121),Z6727,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4227 u86 86),Z7155,(R Z4227 u86 86),(R Z4227 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4276 u90 90) u106 106),Z7199,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z5022 u78 78) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5662 u63 63),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6752,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4554 u106 106) u107 107),Z7415,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5270 u86 86) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R (R Z5762 u45 45) u106 106),Z2198,Z2198⟩,⟨Z3531,(R Z6845 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z450,(R (R Z4750 u63 63) u78 78),Z7656,Z450⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5369 u53 53) u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2461,(R Z5842 u63 63),Z2461,Z2461⟩,⟨Z3762,Z6942,Z3762,Z3762⟩⟩,⟨⟨Z595,(R (R Z4922 u78 78) u86 86),Z7837,Z595⟩,⟨Z1790,(R Z5482 u45 45),Z1790,Z1790⟩,⟨Z2831,(R u61 Z6387 61),Z2831,Z2831⟩,⟨Z4027,Z7084,Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z35,(R Z4308 u90 90),Z7243,Z35⟩,⟨(R u84 Z906 84),(R (R Z5043 u53 53) u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2012 71),(R Z5680 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,Z6780,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z319 71),(R Z4603 u107 107),(R Z7452 u28 28),(R u71 Z319 71)⟩,⟨Z1191,(R (R Z5289 u45 45) u86 86),Z1191,Z1191⟩,⟨Z2253,(R Z5780 u106 106),Z2253,Z2253⟩,⟨Z3613,Z6869,Z3613,Z3613⟩⟩,⟨⟨Z497,(R (R Z4791 u45 45) u90 90),Z7709,Z497⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5385 u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5869 u53 53),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3826,Z6989,Z3826,Z3826⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4940 u78 78) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1833,(R Z5596 u96 96),Z1833,Z1833⟩,⟨Z2866,(R u61 (R Z6555 u28 28) 61),Z2866,Z2866⟩,⟨(R (R Z4082 u78 78) u106 106),(R Z7108 u28 28),(R (R Z4082 u78 78) u106 106),(R (R Z4082 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4430 u96 96) u106 106),Z7271,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5202 u86 86) u90 90),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2052,Z5705,Z2052,Z2052⟩,⟨Z3412,Z6798,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z337 7),(R Z4670 u63 63),(R Z7526 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5318 u90 90) u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z5798 u53 53) u107 107),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3658,Z6896,Z3658,Z3658⟩⟩,⟨⟨Z546,(R Z4839 u106 106),(R Z7745 u28 28),Z546⟩,⟨(R u65 Z1704 65),(R (R Z5402 u63 63) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R u61 Z6071 61),Z2613,Z2613⟩,⟨Z3868,Z7031,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4981 u78 78) u96 96) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1864 116),(R (R (R Z5616 u63 63) u96 96) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2914,Z6713,Z2914,Z2914⟩,⟨(R (R Z4202 u86 86) u96 96),(R Z7136 u28 28),(R (R Z4202 u86 86) u96 96),(R (R Z4202 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4490,Z7346,(R Z164 u20 20)⟩,⟨(R Z1072 u86 86),(R (R Z5244 u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2078,Z5736,Z2078,Z2078⟩,⟨Z3455,Z6824,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z370 71),(R Z4707 u63 63),(R Z7592 u28 28),(R u71 Z370 71)⟩,⟨Z1390,(R (R (R Z5351 u63 63) u90 90) u96 96),Z1390,Z1390⟩,⟨Z2408,(R (R Z5819 u45 45) u53 53),Z2408,Z2408⟩,⟨Z3712,Z6916,Z3712,Z3712⟩⟩,⟨⟨Z577,(R (R Z4872 u53 53) u107 107),Z7778,Z577⟩,⟨(R Z1759 u106 106),(R Z5438 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R u61 (R Z6195 u28 28) 61),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3963,Z7061,Z3963,Z3963⟩⟩,⟨⟨Z778,(R Z5005 u78 78),Z778,Z778⟩,⟨Z1923,(R Z5638 u96 96),Z1923,Z1923⟩,⟨Z3071,Z6733,Z3071,Z3071⟩,⟨(R (R Z4237 u53 53) u86 86),Z7163,(R (R Z4237 u53 53) u86 86),(R (R Z4237 u53 53) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4283 u45 45) u90 90),Z7208,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z5029 u45 45) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z5666 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,Z6757,Z3319,Z3319⟩⟩,⟨⟨Z269,(R Z4570 u106 106),Z7420,Z269⟩,⟨(R u71 Z1158 71),(R (R Z5274 u86 86) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2213 u41 41) u59 59),(R (R Z5766 u45 45) u106 106),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3546,Z6851,Z3546,Z3546⟩⟩,⟨⟨Z455,(R (R Z4774 u86 86) u106 106),Z7669,Z455⟩,⟨(R Z1574 u29 29),(R (R (R Z5373 u90 90) u106 106) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5849 u53 53) u63 63),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3778,(R Z6961 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z599,(R (R (R Z4927 u78 78) u86 86) u106 106),Z599,Z599⟩,⟨(R Z1815 u107 107),(R Z5490 u53 53),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2850 u63 63),(R u61 Z6435 61),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4039,Z7090,Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4321,(R Z7251 u28 28),(R u1 Z39 1)⟩,⟨Z932,(R Z5049 u78 78),Z932,Z932⟩,⟨(R u71 Z2019 71),(R Z5685 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,Z6784,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z324 71),(R Z4625 u45 45),Z7470,(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R Z5295 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2257,(R (R Z5784 u53 53) u106 106),Z2257,Z2257⟩,⟨Z3618,Z6875,Z3618,Z3618⟩⟩,⟨⟨Z512,(R (R Z4795 u53 53) u90 90),Z7723,Z512⟩,⟨Z1659,(R (R (R Z5389 u63 63) u90 90) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R u61 Z5971 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,(R Z6995 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4945 u78 78) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u52 52),(R (R Z5600 u45 45) u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2873,(R u61 Z6603 61),Z2873,Z2873⟩,⟨(R Z4099 u78 78),Z7121,(R Z4099 u78 78),(R Z4099 u78 78)⟩⟩⟩,⟨⟨⟨Z88,(R Z4447 u96 96),Z7283,Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5206 u86 86) u90 90),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2058,(R Z5710 u106 106),Z2058,Z2058⟩,⟨Z3425,Z6809,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),(R Z4679 u53 53),Z7534,(R u7 Z341 7)⟩,⟨Z1358,(R (R Z5323 u53 53) u90 90),Z1358,Z1358⟩,⟨(R Z2294 u106 106),(R Z5802 u107 107),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3668,Z6902,Z3668,Z3668⟩⟩,⟨⟨Z551,(R Z4845 u53 53),(R Z7750 u28 28),Z551⟩,⟨Z1718,(R Z5406 u90 90),Z1718,Z1718⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R u61 Z6091 61),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨(R Z3899 u78 78),Z7042,(R Z3899 u78 78),(R Z3899 u78 78)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4989 u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1895 u45 45) u53 53),(R (R (R Z5621 u53 53) u96 96) u107 107),(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,⟨(R u121 Z2956 121),Z6717,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4213 u86 86) u106 106),Z7146,(R (R Z4213 u86 86) u106 106),(R (R Z4213 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4500 u53 53),Z7370,(R u84 Z184 84)⟩,⟨Z1088,(R (R Z5249 u86 86) u107 107),Z1088,Z1088⟩,⟨Z2082,(R Z5748 u53 53),Z2082,Z2082⟩,⟨Z3470,Z6832,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z398 1),Z4723,Z7605,(R u1 Z398 1)⟩,⟨(R u84 Z1428 84),(R (R Z5355 u45 45) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2430,(R (R Z5824 u45 45) u53 53),Z2430,Z2430⟩,⟨Z3718,Z6925,Z3718,Z3718⟩⟩,⟨⟨Z583,(R Z4880 u45 45),Z7800,Z583⟩,⟨(R Z1763 u106 106),(R Z5445 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R u61 Z6247 61),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨(R Z3982 u86 86),Z7069,(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩,⟨⟨Z791,(R Z5010 u78 78),Z791,Z791⟩,⟨Z1931,(R (R Z5642 u63 63) u96 96),Z1931,Z1931⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6738 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4247 u86 86),Z7173,(R Z4247 u86 86),(R Z4247 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4297 u53 53) u90 90),Z7219,(R u65 Z25 65)⟩,⟨Z869,(R (R Z5033 u45 45) u78 78),Z869,Z869⟩,⟨(R u7 Z1990 7),(R (R Z5671 u63 63) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩,⟨⟨(R Z295 u78 78),(R Z4579 u106 106),Z7440,(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z5278 u86 86) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R Z5771 u106 106),Z2245,Z2245⟩,⟨Z3568,Z6856,Z3568,Z3568⟩⟩,⟨⟨Z461,(R (R Z4780 u53 53) u86 86),(R Z7693 u28 28),Z461⟩,⟨(R u93 Z1591 93),(R (R Z5377 u90 90) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2487,(R (R Z5859 u53 53) u63 63),Z2487,Z2487⟩,⟨Z3784,(R Z6972 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4931 u78 78) u86 86),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1819,(R Z5504 u53 53),Z1819,Z1819⟩,⟨Z2854,(R u61 Z6507 61),Z2854,Z2854⟩,⟨(R (R Z4055 u78 78) u86 86),(R Z7097 u28 28),(R (R Z4055 u78 78) u86 86),(R (R Z4055 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4342,(R Z7256 u28 28),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z5054 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2030,Z5690,Z2030,Z2030⟩,⟨Z3378,Z6788,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z329 71),(R Z4642 u45 45),Z7497,(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),(R Z5305 u86 86),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2261,(R (R Z5788 u63 63) u106 106),Z2261,Z2261⟩,⟨Z3642,Z6884,Z3642,Z3642⟩⟩,⟨⟨Z518,(R Z4800 u96 96),(R Z7733 u28 28),Z518⟩,⟨(R u65 Z1689 65),(R (R (R Z5393 u45 45) u53 53) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R u61 Z6011 61),Z2560,Z2560⟩,⟨Z3858,(R Z7000 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4950 u78 78) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 Z1852 116),(R (R (R Z5608 u96 96) u106 106) u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2878,(R u61 Z6635 61),Z2878,Z2878⟩,⟨(R Z4110 u78 78),Z7127,(R Z4110 u78 78),(R Z4110 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4466 u63 63) u96 96),Z7293,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5218 u53 53) u86 86),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2068,(R Z5714 u106 106),Z2068,Z2068⟩,⟨Z3433,Z6813,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z361 71),Z4687,Z7548,(R u71 Z361 71)⟩,⟨(R (R Z1367 u25 25) u59 59),(R (R (R Z5342 u90 90) u96 96) u106 106),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2339,(R Z5808 u107 107),Z2339,Z2339⟩,⟨Z3675,Z6906,Z3675,Z3675⟩⟩,⟨⟨Z559,(R Z4861 u106 106),(R Z7755 u28 28),Z559⟩,⟨Z1727,(R (R Z5411 u63 63) u90 90),Z1727,Z1727⟩,⟨Z2665,(R u61 (R Z6131 u28 28) 61),Z2665,Z2665⟩,⟨Z3927,Z7047,Z3927,Z3927⟩⟩,⟨⟨Z754,(R (R Z4994 u45 45) u78 78),Z754,Z754⟩,⟨Z1902,(R (R Z5625 u45 45) u96 96),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z6721 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4218 u86 86) u107 107),Z7151,(R (R Z4218 u86 86) u107 107),(R (R Z4218 u86 86) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4510 u63 63),Z7399,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5257 u63 63) u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,(R (R Z5754 u106 106) u107 107),Z2151,Z2151⟩,⟨Z3491,Z6836,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4735 u78 78) u90 90),Z7613,(R u65 Z422 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5360 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2441,(R Z5830 u45 45),Z2441,Z2441⟩,⟨Z3752,Z6932,Z3752,Z3752⟩⟩,⟨⟨Z587,(R Z4888 u63 63),Z7814,Z587⟩,⟨Z1768,(R (R Z5465 u45 45) u106 106),Z1768,Z1768⟩,⟨Z2758,(R u61 Z6299 61),Z2758,Z2758⟩,⟨Z3990,Z7075,Z3990,Z3990⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5014 u78 78) u106 106),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5650 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6743,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,⟨(R (R Z4262 u90 90) u96 96),Z7189,(R (R Z4262 u90 90) u96 96),(R (R Z4262 u90 90) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29066 ok29066)
