import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32234 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195211) (lf 7305649331493499338784) (lf 90117)) (node (lf 106113677893777) (lf 8855247886883911794712) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 136347495530554) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 8781316786604770230280) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 684626317392527492) (lf 3219847) (lf 891809490222497840) (lf 684626317392527492)) (node (lf 11879620745) (lf 1008892084880998428) (lf 11879620745) (lf 11879620745)) (node (lf 8634058124478159274122) (lf 131948912214088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 765686710423339016) (lf 16040911055) (lf 16040911055))) (node (node (lf 7674638256168252833928) (lf 98965106786356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446957) (lf 1080958476085723180) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 1117018059967332436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105589) (lf 7010483400919983849484) (lf 2105589) (lf 2105589))) (node (node (lf 88520954912905) (lf 125353654517836) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581239) (lf 9150566944242804670516) (lf 1581239) (lf 1581239)) (node (lf 123710025195735) (lf 1103472079396962336) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 6493992585651732906004) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3277151) (lf 7010510435711887654948) (lf 1138823)) (node (lf 11476967587) (lf 981868287690899480) (lf 11476967587) (lf 11476967587)) (node (lf 125357547602052) (lf 1080990361923141690) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040712) (lf 6051225685288554807304) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017453136398098442) (lf 83572212318232) (lf 8191291226307494019142) (lf 81000834017453136398098442)) (node (lf 8633859947400709554314) (lf 1035913683047972892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1117024657037197384) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837136) (lf 7453367386077380771848) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 100064886734902) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 9150566939844758159404) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650839) (lf 8855446081551400173658) (lf 16577650839) (lf 16577650839)) (node (lf 140753462083774) (lf 765688909446594572) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 981870491076804746) (lf 136348770959444) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414162721943142426) (lf 864791189650931766) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025113761) (lf 1103490771766001706) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 936838889426518052) (lf 1409392645)) (node (lf 11611185315) (lf 8634112137980363456536) (lf 11611185315) (lf 11611185315)) (node (lf 963883583311200390) (lf 1008911876090396736) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1062978719843958954) (lf 7453205256490795139080) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81605370723245044590002182) (lf 1053925885017407512) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 810742495758942252) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 1117012562409111628) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 810733705035423876) (lf 5100748811) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1482805) (lf 98961684119604) (lf 1482805) (lf 1482805)) (node (lf 16644833432) (lf 9150666049822886068324) (lf 16644833432) (lf 16644833432)) (node (lf 3260675) (lf 5682272796012252938260) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 1035953267681312868) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732412989545260630046) (lf 963870381587464246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 134703731245130) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 6494019608349008805910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3482023) (lf 792726999885283370) (lf 1105927)) (node (lf 10847144912193109417990) (lf 8855247889082935050268) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532526851584983048) (lf 9150639008433912496192) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13503521126143398363182) (lf 6494001586253917896712) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 864785691555921964) (lf 7449468971) (lf 7449468971)) (node (lf 131956429430928) (lf 1080981565829988436) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986667575) (lf 6051207673089068548108) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 9328754760) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292327) (lf 1026919677798481972) (lf 12819292327) (lf 12819292327)) (node (lf 745557) (lf 134699302060040) (lf 745557) (lf 745557)) (node (lf 3260685) (lf 7231817312605183361044) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 8043483061248158040088) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 8855446061760190873654) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 999881587628425238) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7305766425083811184672) (lf 155659)) (node (lf 123708011454609) (lf 83568521330712) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235342531) (lf 125351037141050) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 6124994647185017716744) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 9060319243) (lf 7674737351848366751806) (lf 352267)) (node (lf 1400875) (lf 963856087936237596) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 1053962166686400584) (lf 5167996997) (lf 5167996997)) (node (lf 62129856913489) (lf 7305703361494888349704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 98965106884660) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 1008900880974118956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 1080992560946430036) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007229) (lf 7674566187574735667212) (lf 2007229) (lf 2007229))) (node (node (lf 1253525) (lf 136347495530507) (lf 1253525) (lf 1253525)) (node (lf 1581237) (lf 9150611980239078457396) (lf 1581237) (lf 1581237)) (node (lf 15101321423) (lf 1103475378200330276) (lf 15101321423) (lf 15101321423)) (node (lf 3326235) (lf 747678908983590932) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204363) (lf 3440993) (lf 765702103586127908) (lf 1204363)) (node (lf 12013854883) (lf 1026904284635758616) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1035933474257174592) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 7010456377123196321800) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 702640716170477700) (lf 83567984181259) (lf 999910174930747466) (lf 702640716170477700)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 126450682986572) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011731607728) (lf 8781532959386884407304) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 46732801155093) (lf 100060658843659) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 9150611975841031946284) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 8634112174264247173210) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105569) (lf 7674701295563557027852) (lf 2105569) (lf 2105569))) (node (node (lf 1286173) (lf 1117010363385823243) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1008906378532159542) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564843680) (lf 134701986414640) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244331) (lf 936830093333495828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3441003) (lf 7453250308979743342630) (lf 4630683653)) (node (lf 11611185285) (lf 6641602571436743295004) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 1080969471202066496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726061) (lf 8781370829800298774536) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 810733703893778460) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 8486313016404165951532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 1080987063388209228) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 47832447000599) (lf 125353654517818) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 864790090139303988) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107521051) (lf 1103463281693196296) (lf 6107521051) (lf 6107521051)) (node (lf 3482023) (lf 6493929535256949604372) (lf 3482023) (lf 3482023))) (node (node (lf 103914386137229) (lf 1053968765970890854) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550638) (lf 1035927976699134006) (lf 105565935550638) (lf 105565935550638)) (node (lf 57731139018789) (lf 5460866824533992112136) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 7010555464011580047382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 581639) (lf 3424627) (lf 855777394668585002) (lf 581639)) (node (lf 12282355879) (lf 8264961085922410414108) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 119852807848008) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 7453232278088559411208) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436088337) (lf 864785695783780396) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 94563637723180) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1035947767908483156) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 7305586270103599759372) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768341) (lf 125353386082376) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577388711) (lf 963869282075836468) (lf 16577388711) (lf 16577388711)) (node (lf 794701) (lf 1103478675124649996) (lf 794701) (lf 794701)) (node (lf 3244303) (lf 8781343814799604269076) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 9150287705672744402968) (lf 1318945) (lf 1318945)) (node (lf 106115557105825) (lf 105558753935418) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029808136231) (lf 5534689829625983565832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 882793494874718240) (lf 548883)) (node (lf 1008911880453062800) (lf 83567984574488) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412161093) (lf 1008926169741606970) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 7231799291609604079624) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1400971) (lf 136348770959367) (lf 891820485338775620) (lf 1400971)) (node (lf 58827831894059) (lf 1035913683047907356) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388872717) (lf 1080987063388209224) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138960) (lf 792708308187611144) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013707411) (lf 1008905281637974068) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 1116987273641623596) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104419007622332438) (lf 8634058128869695373398) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248805055) (lf 7305649320498383061004) (lf 17248805055) (lf 17248805055))) (node (node (lf 1253513) (lf 119856096297044) (lf 1253513) (lf 1253513)) (node (lf 2040001) (lf 9150666023434607001652) (lf 2040001) (lf 2040001)) (node (lf 14967038159) (lf 1103490771363348516) (lf 14967038159) (lf 14967038159)) (node (lf 3277089) (lf 7305703368091958116372) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3391845) (lf 7305766427282834440228) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8043744270026546003992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1008911876090331200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245323) (lf 7674539163777948139528) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 253969) (lf 963853892201398296) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 8634058096983858167836) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 981902372551442508) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 891787499989942280) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1008906381149601846) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 9150666019036560490540) (lf 3959857203) (lf 3959857203)) (node (lf 15101255833) (lf 8486529217773582450784) (lf 15101255833) (lf 15101255833)) (node (lf 17248952545) (lf 882782499758440460) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944730714125) (lf 1035947770391609434) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 100061195894838) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 1103492972534120516) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7231844335302459260950) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 8191237165519779430438) (lf 11074084997)) (node (lf 125906229502117) (lf 8486276978811053899804) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 8486484164185122619456) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080994218402152620) (lf 7010501413119470108680) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1695879) (lf 85770967285788) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 819749695282135084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298454544) (lf 1117018059967332428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279848181766) (lf 105562444988480) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 981883680853655604) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1103473177297993736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7674521155976508391444) (lf 3211529) (lf 3211529))) (node (node (lf 846763051944411276) (lf 1117021359777448042) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028272) (lf 8855401025763917086774) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727093284) (lf 6051162634893771505672) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391803) (lf 8191237156723686408214) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3375481) (lf 8781541985277836836906) (lf 1630343)) (node (lf 8486322024707295297670) (lf 981870486714007580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 128649974612040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 8781397851398063046664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 963864887586111532) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1080958476085690412) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 1026943867054456916) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893333) (lf 5637767175) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 1035926877187506228) (lf 105015642742935) (lf 105015642742935)) (node (lf 630813) (lf 134699570495500) (lf 630813) (lf 630813)) (node (lf 3277077) (lf 6493974571253223391252) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293657) (lf 8043555118842196099096) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595480224) (lf 131948912115770) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 6493920521460625080328) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 6272631660065350516762) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 891800694129475616) (lf 1138821)) (node (lf 2885984291) (lf 1035911484024619032) (lf 2885984291) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 1080987063388209210) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 8191029983444245594120) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 810731504870522904) (lf 8781650085962545086532) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 963856087936303132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 1053968763756265544) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107217) (lf 7453340364479616499720) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 1053941278180196404) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 8412697176895033917484) (lf 12953460909) (lf 12953460909)) (node (lf 14967038151) (lf 8855473100950141190230) (lf 14967038151) (lf 14967038151)) (node (lf 16040845503) (lf 7231871351402665394188) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590831888008332066826) (lf 126452897726548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 981884780365168694) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510223393) (lf 134701315325990) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 7674728321559367811092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3539301) (lf 882795693897973796) (lf 872488965)) (node (lf 55528894341157) (lf 9150566928849641881624) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1080969471202000960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207851638955) (lf 6493974564656153624584) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647179) (lf 1026904286984699928) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 8486529180390187106332) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 1026940568519524428) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 936823496263729160) (lf 2023669) (lf 2023669))) (node (node (lf 702645114753925252) (lf 1053942377691824182) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282405043) (lf 8855256909476329340980) (lf 12282405043) (lf 12282405043)) (node (lf 15034138776) (lf 8634112179761805312100) (lf 15034138776) (lf 15034138776)) (node (lf 3187075) (lf 891789699013197836) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211743) (lf 1026920777310109750) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789603) (lf 1103512763743715396) (lf 15369789603) (lf 15369789603)) (node (lf 3260721) (lf 6272631657866327261206) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221601413) (lf 3342703) (lf 936839988938145830) (lf 13221601413)) (node (lf 56628540203047) (lf 8043591149838238384156) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 8855446067257749012544) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 8191093033839028895752) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 963856091493089308) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 94563100737580) (lf 4228259887) (lf 4228259887)) (node (lf 123159329751184) (lf 1117021358502264908) (lf 123159329751184) (lf 123159329751184)) (node (lf 8121147479) (lf 666609717644263436) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 1035933476472012864) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 98961684267060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489179290) (lf 1103489669972656136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326217) (lf 6051225691885624573972) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 7084252369413516525592) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 8634058111277509328950) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099008066820260004) (lf 7010393326728413020168) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244351) (lf 8191246163922941165590) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 3473785) (lf 7305793455477668479024) (lf 79791760533807327459983364)) (node (lf 1450151) (lf 8043645193033766928412) (lf 1450151) (lf 1450151)) (node (lf 981897982089117834) (lf 123151745450056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411994831) (lf 7305676339897124077576) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 1008900880974053420) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 1117015860944044116) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 206716307161192) (lf 7231817308207136849932) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805780631) (lf 117657073008716) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 8043744285419708792884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 134700107366420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 7453205263087864905748) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 810731501447970840) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570601027) (lf 123151745384506) (lf 5570601027) (lf 5570601027)) (node (lf 135805726941351) (lf 7453151213295266594824) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 6494019610548032061466) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 7305658338692754096160) (lf 155653)) (node (lf 123705863938193) (lf 9150395792063801491480) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 117653516222522) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 5682272789415183171592) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1138699) (lf 3416479) (lf 936845486496284720) (lf 1138699)) (node (lf 1351817) (lf 1035913683047874588) (lf 1351817) (lf 1351817)) (node (lf 44535388921925) (lf 136347495596104) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 8781415865796572561416) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 98965375221812) (lf 1204243) (lf 1204243)) (node (lf 62125695672337) (lf 1116987273641558060) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 1053968763756265556) (lf 1761367) (lf 1761367)) (node (lf 2105581) (lf 7231844329804901122060) (lf 2105581) (lf 2105581))) (node (node (lf 10805780629) (lf 126450682920971) (lf 10805780629) (lf 10805780629)) (node (lf 16711688375) (lf 8486511179185817124916) (lf 16711688375) (lf 16711688375)) (node (lf 123710025195727) (lf 1103478676466827296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 7305649324896429572116) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3318163) (lf 7010528450110397169700) (lf 1204359)) (node (lf 12013838499) (lf 1035911484024651800) (lf 12013838499) (lf 12013838499)) (node (lf 125357547602052) (lf 105558217130048) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860028488) (lf 6125012661583527231496) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 95118293082253) (lf 864774700399067160) (lf 936857581124190278) (lf 95118293082253)) (node (lf 1053937981860438154) (lf 1053928081825890332) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6375989319) (lf 119852807913548) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731837104) (lf 7674728314962298044424) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 29139004465171) (lf 864791193073483830) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833297) (lf 8855446056262632734764) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 8634103167064992415834) (lf 122609976631495) (lf 122609976631495)) (node (lf 135255903944894) (lf 7010555458514021908492) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 119857237680266) (lf 981902375571374166) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953559213) (lf 8043645207327418089526) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 134701583761450) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 891794097059708948) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 999889284209819684) (lf 2483134469)) (node (lf 15369281699) (lf 8855473066865280729112) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 1026926274868314176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071985919098699946) (lf 7674566185375712411656) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187979) (lf 1080947482513244184) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 810742496027377708) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 1026943867054456908) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 9328754746) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 1035926877187293236) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 8855491124144743727206) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 5903633724897170210836) (lf 3293443) (lf 3293443))) (node (node (lf 103914386186381) (lf 1035953267949748324) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575607) (lf 981884780365381686) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 134704133898320) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 7453250300183650320406) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3539313) (lf 8781442906086034505770) (lf 73735)) (node (lf 88859811120685952352403462) (lf 9150395794262824747036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530700077006856) (lf 9150666030031676768320) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13503516619794991923246) (lf 7010510420318724866056) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 810742500255236140) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 864785692092792876) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1117010363385823316) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 6272568601973985820684) (lf 2040055) (lf 2040055))) (node (node (lf 963870386017198214) (lf 9060384840) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819292311) (lf 1035926877187440692) (lf 12819292311) (lf 12819292311)) (node (lf 745549) (lf 1103463281961631756) (lf 745549) (lf 745549)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 8412417942723020161048) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744801) (lf 8855464076158700388406) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616135) (lf 8190984947447971807240) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440961) (lf 6051252716781923729434) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3244369) (lf 7305793446681575456800) (lf 286731)) (node (lf 864779649611399312) (lf 981868287690752024) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161633475) (lf 126450682986554) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 6272568599774962565128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 9060384779) (lf 891817186803892286) (lf 614411)) (node (lf 32438747504683) (lf 981870486714155036) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 1080983764853276744) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 7453277314084833198088) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570224147) (lf 98961684070411) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333678096) (lf 1026915279752036396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 65427317907479) (lf 1117024657037197396) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941693) (lf 8191075021639542636556) (lf 1941693) (lf 1941693))) (node (node (lf 10805780617) (lf 136348770959436) (lf 10805780617) (lf 10805780617)) (node (lf 1482905) (lf 8634112153373526245428) (lf 1482905) (lf 1482905)) (node (lf 122610245099727) (lf 1103478676735262756) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 6494019607249497178132) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7010555471708161441828) (lf 1335435)) (node (lf 15235080355) (lf 1035911484024717336) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 105558754033728) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 7231817306008113594376) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 774698310208405636) (lf 83571944095768) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 8265123215508996046876) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 128649974677580) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011597390000) (lf 7453376393276635529224) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 46732801187861) (lf 100064886882358) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 8855473077860397006892) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804116066455) (lf 8855473103149164445786) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105537) (lf 855760901994168332) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236565) (lf 1117010364661170262) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 1035927976699035702) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 1103489673596534846) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 999880488116797460) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3457387) (lf 8781415882289246978086) (lf 4630814725)) (node (lf 15369347237) (lf 774704902915325980) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 1116998268757901376) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177957) (lf 6125057697579801018376) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 810733704162213916) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 8855247897879028072492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 1117015860944044108) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 126453166161978) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148056213) (lf 8043645206227906461748) (lf 12148056213) (lf 12148056213)) (node (lf 52232909840411) (lf 1103464381204840456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 7010438369321756573716) (lf 3547567) (lf 3547567))) (node (node (lf 720662262378037388) (lf 1080990363735162982) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 1053942375477051446) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 5534653800828964536328) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424567) (lf 7305766419586253045782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 3506547) (lf 7453376411968333201450) (lf 1122439)) (node (lf 15503581351) (lf 8486322014807327686684) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 123151745384520) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 7674593206973476683784) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436219409) (lf 94567060308012) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 981879282807144492) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1053962166686400596) (lf 5839151171) (lf 5839151171)) (node (lf 2023639) (lf 675616916899020812) (lf 2023639) (lf 2023639))) (node (node (lf 13745439023113) (lf 126453166161992) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577388695) (lf 981883680853753908) (lf 16577388695) (lf 16577388695)) (node (lf 794653) (lf 1103489670241091596) (lf 794653) (lf 794653)) (node (lf 3260687) (lf 6051252713483388846100) (lf 3260687) (lf 3260687))) (node (node (lf 18143888220177) (lf 6641602569237720039448) (lf 18143888220177) (lf 18143888220177)) (node (lf 12953460897) (lf 5100863546) (lf 12953460897) (lf 12953460897)) (node (lf 108203214782563847118798918) (lf 5682263782215928414216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 7305631313796454940698) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 7453376406470775062560) (lf 548899)) (node (lf 1008911880453030032) (lf 83568521445400) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530505183301) (lf 1053962166686400570) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243913) (lf 7305586267904576503816) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1663115) (lf 702645114081869848) (lf 8191291225207982391364) (lf 1663115)) (node (lf 58827831861283) (lf 1053928081825824796) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 1035953265466703944) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138928) (lf 8781442887394336833544) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161191059) (lf 1026919680415924276) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 8043744281021662281772) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248573974) (lf 8855419057754612645974) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577847519) (lf 7453223273088327909388) (lf 16577847519) (lf 16577847519))) (node (node (lf 1269787) (lf 123154362794068) (lf 1269787) (lf 1269787)) (node (lf 16711688345) (lf 100060390441014) (lf 16711688345) (lf 16711688345)) (node (lf 1008928926708973774) (lf 134701181108260) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195173) (lf 792714905257377812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7453340379872779288612) (lf 1597603)) (node (lf 1351717) (lf 8634040080386325397528) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1026926274868248640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 693629116385280008) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385041) (lf 981868290710913048) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 8855419025868775440412) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 1035945568885194828) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 8781541966586139164680) (lf 811059) (lf 811059))) (node (node (lf 99516339658901) (lf 1026920779927552054) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 819754093060210740) (lf 3557187603) (lf 3557187603)) (node (lf 16711868569) (lf 8855464099248444571744) (lf 16711868569) (lf 16711868569)) (node (lf 17248952513) (lf 8781532961585907662860) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946378261) (lf 1053962168632688730) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244527) (lf 963870381587398710) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 1103496271069052996) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 7305631311597431685142) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3260783) (lf 882796793409601574) (lf 13221568645)) (node (lf 125906229436549) (lf 810733699665920028) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 8634058116775067467840) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 85771235721244) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 819749695819005996) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1080990361923141708) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007221) (lf 7453151215494289850380) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 105562176651328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1026919677798449204) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 1103475376321282056) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 8191029990041315360788) (lf 3227913) (lf 3227913))) (node (node (lf 846764701413179532) (lf 1117024657037197319) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028256) (lf 8265123229802647207990) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307497681093) (lf 6124949611188743929864) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440955) (lf 882787997316579350) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3408249) (lf 7305766433879904206896) (lf 1122313)) (node (lf 11879637157) (lf 1035913683047759900) (lf 11879637157) (lf 11879637157)) (node (lf 120410416439491) (lf 131948912148552) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194319) (lf 6494019600652427411464) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 1035922481624170540) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 94563637755948) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 1035951066443415636) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 6272586616372495335436) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 9060384844) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322663) (lf 1053941275965423668) (lf 135802505322663) (lf 135802505322663)) (node (lf 12839366270349736509468) (lf 1103472078591655956) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162391) (lf 7010483405318030360596) (lf 3162391) (lf 3162391))) (node (node (lf 87045020344130017658339344) (lf 9150359763266782461976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1597507) (lf 5637767226) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 7010429355525432049672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 6493992588950267789338) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 909815092638990368) (lf 1204357)) (node (lf 2886000675) (lf 1053925882802536472) (lf 2886000675) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1035953265466703930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 675614717875765256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 810731505138958360) (lf 1071964470836527172) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 981870486714220572) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1080990361923141704) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 7674701293364533772296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013756563) (lf 1080962875944468532) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 8486484153190006341676) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 8855491115348650704982) (lf 14967038103) (lf 14967038103)) (node (lf 140753999085790) (lf 6494019602851450667020) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 85232590957989897410068490) (lf 126450682986507) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1026920777309962294) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 1103512761730449446) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211559) (lf 882786897804951572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 7674737337554715590692) (lf 1409359877)) (node (lf 55528894275589) (lf 8486529178191163850776) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486173379) (lf 1116998268757835840) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071986469458690250) (lf 7010483398720960593928) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385055) (lf 1026904287253135384) (lf 385055) (lf 385055)) (node (lf 103915460059301) (lf 9150611967044938924060) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1035947767908483148) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 999873891047030792) (lf 2007267) (lf 2007267))) (node (node (lf 810733705035423890) (lf 1080963975456096310) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388643) (lf 864790088797077556) (lf 12282388643) (lf 12282388643)) (node (lf 136354475983000) (lf 8855473108646722584676) (lf 136354475983000) (lf 136354475983000)) (node (lf 3195139) (lf 909804097522712588) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 1080987064931844192) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 1035927976699068470) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772475619) (lf 1103496271203270726) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 6493992586751244533782) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 7010555475006696325162) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 8264952078723155656732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 8486529200181396406336) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995246) (lf 738665112659066888) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2214731789) (lf 981870490002604060) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 94563637608492) (lf 7449485359) (lf 7449485359)) (node (lf 131955422773392) (lf 1117024657037197388) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1035933476740448320) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292339) (lf 963869282075770932) (lf 12819292339) (lf 12819292339)) (node (lf 120410617757850) (lf 1103490769484300296) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178765) (lf 6272586620770541846548) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 702645109585575960) (lf 6375612447) (lf 6375612447)) (node (lf 12953575601) (lf 8855419040162426601526) (lf 12953575601) (lf 12953575601)) (node (lf 1099004218327990436) (lf 7231754255613330292744) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3309887) (lf 891795196571336726) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 7674728336952530599984) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 8486367050803601473564) (lf 11879637129) (lf 11879637129)) (node (lf 1053955576127045770) (lf 125351037141064) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411994799) (lf 7453250292487068925960) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 819754097556504628) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1026915279751970860) (lf 16040583343) (lf 16040583343)) (node (lf 5704933445) (lf 1035953265466703956) (lf 5704933445) (lf 5704933445)) (node (lf 25233924214) (lf 7305604284502109274124) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893321) (lf 119856096297036) (lf 10268893321) (lf 10268893321)) (node (lf 12953510069) (lf 8265123228703135580212) (lf 12953510069) (lf 12953510069)) (node (lf 12913153249393756454942) (lf 1103478675795738646) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293463) (lf 7674566191972782178324) (lf 3293463) (lf 3293463))) (node (node (lf 88521223381137) (lf 8043591147639215128600) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 125351037075514) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 7674512142180183867400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 7010528444612839030810) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 7674593220167616217120) (lf 286725)) (node (lf 123708011454621) (lf 8043600154838469885976) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 119852807913530) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 5903633718300100444168) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 3383707) (lf 7305793463174249873470) (lf 106507)) (node (lf 1450121) (lf 1080949679992668188) (lf 1450121) (lf 1450121)) (node (lf 5436448843) (lf 981902372551442504) (lf 5436448843) (lf 5436448843)) (node (lf 8855513644349823500462) (lf 7010555456314998652936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 98961147199499) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 963864884029325356) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641470535) (lf 1080990361923141716) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105533) (lf 7305631306099873546252) (lf 2105533) (lf 2105533))) (node (node (lf 10268876937) (lf 128652189450316) (lf 10268876937) (lf 10268876937)) (node (lf 1499289) (lf 8486529193584326639668) (lf 1499289) (lf 1499289)) (node (lf 15101321435) (lf 1103489671583268896) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 738671709728833556) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3342687) (lf 7231889378995314442276) (lf 1335431)) (node (lf 15235063971) (lf 1116976278525280280) (lf 15235063971) (lf 15235063971)) (node (lf 125357547602052) (lf 105558754000960) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 6272586614173472079880) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 83572212432920) (lf 999907975907491910) (lf 95118293049477)) (node (lf 1053936882281627786) (lf 1080949679992766492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449731143) (lf 123151745450060) (lf 7449731143) (lf 7449731143)) (node (lf 1085498367919390896) (lf 8191237149027105013768) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29139004497941) (lf 100064618414134) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460881) (lf 8486529189186280128556) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 8855464095949909688410) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 792710507210866700) (lf 2105593) (lf 2105593))) (node (node (lf 981870491076804746) (lf 981902375839809622) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 100060658991158) (lf 12953559197) (lf 12953559197)) (node (lf 15101206689) (lf 1103489672657010736) (lf 15101206689) (lf 15101206689)) (node (lf 3162411) (lf 7674755343157132083220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3359083) (lf 7010528451209908797478) (lf 4630618117)) (node (lf 125905692565667) (lf 9150638986443679940632) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 1035933474257272896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 8191075019440519381000) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 810742496564248620) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1035951066443415628) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 5637619723) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 1080962874132086836) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586635) (lf 9150666050922397696102) (lf 6107586635) (lf 6107586635)) (node (lf 3318163) (lf 6124994653782087483412) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 1117018060974129252) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 1008906378532257846) (lf 12953575599) (lf 12953575599)) (node (lf 8634112179769926238370) (lf 134705073422430) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506485) (lf 8191120063133374562326) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3359091) (lf 7305766430581369323562) (lf 188423)) (node (lf 12282290339) (lf 819740899189112860) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 5637767240) (lf 1663051) (lf 1663051)) (node (lf 132507192090855) (lf 7231871349203642138632) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1008926169741606996) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 6493929530858903093260) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 9328820296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16577454263) (lf 1053941275965358132) (lf 16577454263) (lf 16577454263)) (node (lf 745501) (lf 1103472078054785036) (lf 745501) (lf 745501)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 8486204919017992585240) (lf 6375596055) (lf 6375596055)) (node (lf 12953559217) (lf 8855473083357955145782) (lf 12953559217) (lf 12953559217)) (node (lf 61029942616103) (lf 630578721601978376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473729) (lf 6272613645666841002010) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 7674728328156437577760) (lf 548875)) (node (lf 1008894837687255184) (lf 864774696976515096) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235375299) (lf 128649974677562) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 6493929528659879837704) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 123154362793995) (lf 7674737355146901635140) (lf 1155211)) (node (lf 32438613270563) (lf 1008892084881031196) (lf 32438613270563) (lf 32438613270563)) (node (lf 5167996941) (lf 1035951066443415624) (lf 5167996941) (lf 5167996941)) (node (lf 62129856716849) (lf 7674638242969750470664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10134659219) (lf 98965375320116) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 1035922479140995116) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12618104422856248672326) (lf 8412697199984778100822) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753864851644) (lf 720652913172807692) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10805780617) (lf 117653516222475) (lf 10805780617) (lf 10805780617)) (node (lf 2039989) (lf 8855473082258443518004) (lf 2039989) (lf 2039989)) (node (lf 14967070935) (lf 1103486373316771876) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 7010528441314304147476) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3539297) (lf 7453277329477995986980) (lf 1597579)) (node (lf 12013887651) (lf 1080947480969510936) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 963875879145537600) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 7305604282303086018568) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774704907479523466) (lf 83568521052171) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131661) (lf 8412697168098940895260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 131948912214092) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7674737322161552801800) (lf 974947) (lf 974947))) (node (node (lf 46732801122309) (lf 100064618512438) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855301943827497320592) (lf 9150620983040286703660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9076798001593970114710) (lf 9150639022727563657306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018097) (lf 7305793435686459179020) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888236557) (lf 1026940571136852058) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044384964764) (lf 1053942375476953142) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913040483) (lf 134702925938750) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 6272586621870053474326) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3539307) (lf 7305766428382346068006) (lf 9463472261)) (node (lf 15369412773) (lf 774704903452196892) (lf 15369412773) (lf 15369412773)) (node (lf 57729259987013) (lf 8043744292016778559552) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177901) (lf 6272631650169745866760) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695883) (lf 819740903416971292) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 9150395803058917769260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 1035953265466703948) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1108019663920054450) (lf 7010429357724455305228) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84022336846697872777953286) (lf 131950724382778) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857884217955877012) (lf 98961147363380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 1103469878763061256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 7231799298206673846292) (lf 3383707) (lf 3383707))) (node (node (lf 846764701413228692) (lf 1117019160485757030) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356162593) (lf 1080963973643927606) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339044) (lf 5682227753418909384712) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522871) (lf 7305793441184017317910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3539315) (lf 7674737340853250474026) (lf 1237127)) (node (lf 15503646887) (lf 85767007715356) (lf 15503646887) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 125351037075528) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 8191102041038283653128) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 94567328743468) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 1008900880974020652) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1080983764853276756) (lf 5839151123) (lf 5839151123)) (node (lf 2023607) (lf 5903651734897633214476) (lf 2023607) (lf 2023607))) (node (node (lf 18143619768329) (lf 131950724382792) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 1008905279020630068) (lf 105015642841255) (lf 105015642841255)) (node (lf 696397) (lf 1103490769752735756) (lf 696397) (lf 696397)) (node (lf 3293455) (lf 6125039689778361270292) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732825) (lf 774702703892070424) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559281) (lf 5637734458) (lf 17248559281) (lf 17248559281)) (node (lf 108203214782563847118798886) (lf 5903624711100845686792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 7674566195271317061658) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 7674737335355692335136) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 981868287690866712) (lf 1335331) (lf 1335331)) (node (lf 55531042054213) (lf 1080983764853276730) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 7453160220494521352200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1155085) (lf 774702707851493400) (lf 936856481612562500) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 1080949679992700956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 1080989262411497544) (lf 5436465227) (lf 5436465227)) (node (lf 1657386792661942320) (lf 7231979435594699227144) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 1035926879402246196) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 8855401020266358947884) (lf 16174686383) (lf 16174686383)) (node (lf 14430134471) (lf 9150566962934502342742) (lf 14430134471) (lf 14430134471)) (node (lf 16577847487) (lf 738667311682322444) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738724379) (lf 123154631229524) (lf 50031738724379) (lf 50031738724379)) (node (lf 2039961) (lf 100060658876470) (lf 2039961) (lf 2039961)) (node (lf 1843297) (lf 1103489671985922086) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7305793440084505690132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7305793448880598712356) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 8486484142194890063896) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821732469624815622) (lf 1035933474257207360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407411962027) (lf 6125039683181291503624) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 981868290979348504) (lf 647185) (lf 647185)) (node (lf 1351106279510458380) (lf 9150566931048665137180) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 1080981565829988428) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 8191264170624869285896) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 1035927978913873974) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 819754093328646196) (lf 3959873587) (lf 3959873587)) (node (lf 16711950489) (lf 8855473106447699329120) (lf 16711950489) (lf 16711950489)) (node (lf 17248821441) (lf 7453376395475658784780) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 1053962168901124186) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 981884780365316150) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772459235) (lf 1103503967650562116) (lf 15772459235) (lf 15772459235)) (node (lf 3211569) (lf 7674566193072293806102) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 810733699934355484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 8855419045659984740416) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929895) (lf 7305649318299359805448) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 927837190414745734) (lf 85770967351324) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3288719403) (lf 8043600165833586163756) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 1117019159478976588) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 105558753935371) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 1035926877187407924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 1103478674856214536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 675621314945531924) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1117024658312331376) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8412697182392592056374) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 6272523563778688778248) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 7453376400973216923670) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 7453340386469849055280) (lf 40133852209157)) (node (lf 1368229) (lf 864776895462899740) (lf 1368229) (lf 1368229)) (node (lf 129207314800843) (lf 136347495530568) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 7010528434717234380808) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715081) (lf 1053936877918584843) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 963864884029259820) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1053965465221333076) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 6493947545257412608012) (lf 2039929) (lf 2039929))) (node (node (lf 88520954929289) (lf 5637767179) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 1080962874132299828) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7231844334202947633172) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 810731500642664472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4765294659) (lf 117653516156986) (lf 4765294659) (lf 4765294659)) (node (lf 127008828350631) (lf 7231790284410349322248) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 6272640667264605274138) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3178845) (lf 936836690403262496) (lf 1335429)) (node (lf 6644097059) (lf 83568521478168) (lf 6644097059) (lf 6644097059)) (node (lf 15302435010) (lf 1053967664244621370) (lf 15302435010) (lf 15302435010)) (node (lf 66528037642313) (lf 8781325793804024987656) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 819738704125280280) (lf 7674755370644922777670) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 1008892084881096732) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 1117019159478976584) (lf 5302214727) (lf 5302214727)) (node (lf 132507057660081) (lf 855758702970912776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8634058105779951190060) (lf 16174686381) (lf 16174686381)) (node (lf 16577650887) (lf 8486511200076538052698) (lf 16577650887) (lf 16577650887)) (node (lf 140753999085758) (lf 7010528436916257636364) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 120407060603027) (lf 128652189450324) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 864791188845625398) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321425) (lf 1103478677137915946) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 8191246171619522560036) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 8855464059666025971736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023044291) (lf 963875879145603136) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986469458690218) (lf 7231844327605877866504) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647199) (lf 1035911486239457304) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 8855473069064303984668) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1053962166686400588) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 1071931485487693832) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 1116992772475125814) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388627) (lf 98960878813236) (lf 12282388627) (lf 12282388627)) (node (lf 16644751512) (lf 9150621013826612281444) (lf 16644751512) (lf 16644751512)) (node (lf 3227907) (lf 936825695286984716) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638235) (lf 1117015861950873696) (lf 103914654638235) (lf 103914654638235)) (node (lf 96111964126363120197550110) (lf 1053942375476985910) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 134703462809670) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 738672809240461334) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 7305703380186586021930) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8412526031313100505116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 8855473088855513284672) (lf 57729796874249) (lf 57729796874249)) (node (lf 110620845065368920025317422) (lf 8781388844198808289288) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3288473613) (lf 1026906486276390940) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 981879282807029804) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 981902372551442516) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798679) (lf 5682272791614206427148) (lf 7986798679) (lf 7986798679))) (node (node (lf 819738705199775878) (lf 1116998270033264704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388647) (lf 981883680853688372) (lf 12282388647) (lf 12282388647)) (node (lf 999919527894007962) (lf 1103492968507588616) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 6493947549655459119124) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 702645109854011416) (lf 2080595991) (lf 2080595991)) (node (lf 12953575585) (lf 9150566945342316298294) (lf 12953575585) (lf 12953575585)) (node (lf 9003074083391570215076) (lf 7305541231908302716936) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 909809595080851478) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 3539321) (lf 882802290967740464) (lf 9740205143287027277830)) (node (lf 1368201) (lf 85767007830044) (lf 1368201) (lf 1368201)) (node (lf 1053962173398212746) (lf 126450682986568) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040943823) (lf 7674611221371986198536) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 98965375107124) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 1035922479140929580) (lf 1450033) (lf 1450033)) (node (lf 5704933397) (lf 1053967664244621396) (lf 5704933397) (lf 5704933397)) (node (lf 25233924200) (lf 7674539165976971395084) (lf 25233924200) (lf 25233924200))) (node (node (lf 10268893321) (lf 123154631229516) (lf 10268893321) (lf 10268893321)) (node (lf 1499317) (lf 8486484157588052852788) (lf 1499317) (lf 1499317)) (node (lf 12913153249393488019486) (lf 1103489670912180246) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326231) (lf 720657311219318804) (lf 3326231) (lf 3326231))) (node (node (lf 106113677893785) (lf 8412526029114077249560) (lf 106113677893785) (lf 106113677893785)) (node (lf 13356277955) (lf 128649974612026) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 8191020976244990836744) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490121) (lf 7010555466210603302938) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 7231916398394055458848) (lf 548869)) (node (lf 123705863905425) (lf 83567984459800) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161600707) (lf 123151745450042) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 6051207670890045292552) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 221195) (lf 83571943604235) (lf 882809987549134910) (lf 221195)) (node (lf 96768164659336) (lf 85767544733724) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 1035947767908483144) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 7231916385199915925512) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 98965375254580) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 981879282807242796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907527) (lf 1117019159478976596) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007277) (lf 7453205258689818394636) (lf 2007277) (lf 2007277))) (node (node (lf 10268876937) (lf 131950455947340) (lf 10268876937) (lf 10268876937)) (node (lf 2039991) (lf 8855464075059188760628) (lf 2039991) (lf 2039991)) (node (lf 15101321431) (lf 134700912672800) (lf 15101321431) (lf 15101321431)) (node (lf 3293467) (lf 6272640663966070390804) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3408225) (lf 7453250307880231714852) (lf 1597575)) (node (lf 11476983971) (lf 981868287690965016) (lf 11476983971) (lf 11476983971)) (node (lf 15302434948) (lf 1026926274868215872) (lf 15302434948) (lf 15302434948)) (node (lf 61030076604459) (lf 6493947543058389352456) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 83571944030232) (lf 936859780147445834) (lf 6346382602072256233604)) (node (lf 1053937981793255562) (lf 1116978477548601372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449862223) (lf 125351037141068) (lf 7449862223) (lf 7449862223)) (node (lf 9445818464107209818288) (lf 882780300735184904) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190542357) (lf 100064886849590) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174817457) (lf 8634103141776224976940) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068487) (lf 9150612001129799385178) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105585) (lf 7231979437793722482700) (lf 2105585) (lf 2105585))) (node (node (lf 119857170497674) (lf 1035945571368353878) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 100061195862070) (lf 12685058221) (lf 12685058221)) (node (lf 17248821409) (lf 1103496269726875696) (lf 17248821409) (lf 17248821409)) (node (lf 3195179) (lf 909808495569223700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3391851) (lf 7305676356389798494246) (lf 2483200005)) (node (lf 12148121765) (lf 9150666008041444212760) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575865442438) (lf 1053947873035190336) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726117) (lf 720650714149552136) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 1116976279800709144) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 8043591158634331406380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 1053965465221333068) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 47830836387863) (lf 9328820282) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 864790089333997620) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107586587) (lf 1103458883646619656) (lf 6107586587) (lf 6107586587)) (node (lf 3449251) (lf 6272568606372032331796) (lf 3449251) (lf 3449251))) (node (node (lf 103914654638221) (lf 1117018061242564708) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292335) (lf 1026920777310175286) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 134706147213416) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 765694407004733462) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3391859) (lf 7453340383171314171946) (lf 319495)) (node (lf 15503515811) (lf 819740899725983772) (lf 15503515811) (lf 15503515811)) (node (lf 50033081294923) (lf 117653516157000) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 7305658325498614562824) (lf 16175194347) (lf 16175194347))) (node (node (lf 3288604689) (lf 94567328596012) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 94563100852268) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1026940568519524436) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 7231799293808627335180) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 123154362794056) (lf 1253401) (lf 1253401)) (node (lf 12282290327) (lf 1080962874132234292) (lf 12282290327) (lf 12282290327)) (node (lf 794709) (lf 1103475376589717516) (lf 794709) (lf 794709)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 8855139800492854706200) (lf 6375858207) (lf 6375858207)) (node (lf 12953559201) (lf 8855491097756464660534) (lf 12953559201) (lf 12953559201)) (node (lf 57731273252903) (lf 8781280757807751200776) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 6493974574551758274586) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3277139) (lf 8191237162221244547104) (lf 286739)) (node (lf 1008911880453062808) (lf 8043645190834743672856) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1613893) (lf 131948912214074) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 7010438362724686807048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 126452897726475) (lf 8191246189211708604484) (lf 1269899)) (node (lf 58827831877675) (lf 1026906483658948636) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448837) (lf 1053965465221333064) (lf 5436448837) (lf 5436448837)) (node (lf 62129454063665) (lf 8191147077034557440008) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 981883684142137396) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1080958476085788716) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 8486484176279750525014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248936127) (lf 7010501415318493364236) (lf 17248936127) (lf 17248936127))) (node (node (lf 1319065) (lf 117657073008724) (lf 1319065) (lf 1319065)) (node (lf 1581209) (lf 9150620987438333214772) (lf 1581209) (lf 1581209)) (node (lf 14967070927) (lf 1103489671851704356) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7010555462912068419604) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3375461) (lf 792723701350400036) (lf 1335443)) (node (lf 15235113123) (lf 1116976278525345816) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 981890277923455040) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 7453178234893030866952) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 774704907278172292) (lf 83572212531224) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 24741897609229) (lf 8486484144393913319452) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 136347495596108) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 8191246156226359771144) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 100061195714571) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 16711950551) (lf 9150666044325327929434) (lf 16711950551) (lf 16711950551)) (node (lf 17249018081) (lf 7674728317161321299980) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830107) (lf 1035947770123173978) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 1080963973643829302) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 1103490773510832196) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 6493974572352735019030) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 7453340380972290916390) (lf 10000343173)) (node (lf 15369281669) (lf 8043555121041219354652) (lf 15369281669) (lf 15369281669)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 6493992579054663139336) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 85771235573788) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 819749695013699628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901283135817486237712) (lf 1080989262411497548) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040053) (lf 7231790286609372577804) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 136348770959418) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 98961684234292) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 1103472077786349576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 7305586274501646270484) (lf 3178761) (lf 3178761))) (node (node (lf 846764701413228684) (lf 1117019160754192486) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1441187619047604256) (lf 8043744286519220420662) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 5903588682303826657288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3252619) (lf 891806191687614506) (lf 1368199)) (node (lf 127005875298467) (lf 85767544586268) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 126450682921032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 747672311913824264) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715085) (lf 94567328809004) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1035922479140896812) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 1117012562409111636) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 6051225687487578062860) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619751945) (lf 136348770959432) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642841239) (lf 1026919677798547508) (lf 105015642841239) (lf 105015642841239)) (node (lf 696349) (lf 1103496267310956556) (lf 696349) (lf 696349)) (node (lf 3326223) (lf 6272613642368306118676) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777233) (lf 774702704428941336) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197630113) (lf 126450682888250) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214755541699262988326) (lf 6124985639985762959368) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 720660609754202138) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 8191246169420499304480) (lf 1106053)) (node (lf 2617548835) (lf 1026904284635660312) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1117012562409111610) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 7674521149379438624776) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143932933) (lf 774702708119928856) (lf 999906876395864132) (lf 42333143932933)) (node (lf 90068884478223274941366282) (lf 1116978477548535836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1117018059967332424) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792259289136) (lf 7305766411889671651336) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 12013723795) (lf 1035926879670681652) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 8265123224305089069100) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134423) (lf 8634112172065223917654) (lf 14430134423) (lf 14430134423)) (node (lf 16577716415) (lf 7010510422517748121612) (lf 16577716415) (lf 16577716415))) (node (node (lf 85231410240267290920763402) (lf 125353386082388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1116998272919437464) (lf 100061195747382) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332689952801) (lf 1103490771497566246) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260709) (lf 7453367392674450538516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3506533) (lf 7674728330355460833316) (lf 1089541)) (node (lf 29140078338053) (lf 8634058094784834912280) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768226848774) (lf 1053947873035124800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411765419) (lf 6272613635771236352008) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253963) (lf 1008889888475185176) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8412724189696705167388) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1008926169741606988) (lf 14966972615) (lf 14966972615)) (node (lf 1666396739890462770) (lf 909801898499457032) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6641530511650192507012) (lf 1035927979182309430) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405347) (lf 819754093865517108) (lf 3691405347) (lf 3691405347)) (node (lf 16644833494) (lf 8855491120846208843872) (lf 16644833494) (lf 16644833494)) (node (lf 3162371) (lf 7674737324360576057356) (lf 3162371) (lf 3162371))) (node (node (lf 2214830101) (lf 1117012563684425818) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 1008906378532192310) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789635) (lf 134703328591940) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 720658410730946582) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 891803992664358950) (lf 11074117765)) (node (lf 1368103) (lf 810733700471226396) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9150566950839874437184) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929871) (lf 7453223270889304653832) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 85771235786780) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 8855256905078282829868) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430990) (lf 1080992560946430028) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 105562445086784) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 1080962874132201524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244826) (lf 1103486371437723656) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 5903651739295679725588) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 6346382606463792283672) (lf 2214846487) (lf 2214846487)) (node (lf 12953575613) (lf 8486484158687564480566) (lf 12953575613) (lf 12953575613)) (node (lf 1099008066820260036) (lf 6493884492663606050824) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522875) (lf 7674737329858134196246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 855780693203468336) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 864776895999770652) (lf 11208532105) (lf 11208532105)) (node (lf 129207314768067) (lf 119852807913544) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 7231889363602151653384) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879456905) (lf 1116987274648551468) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 981879282807177260) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1080987063388209236) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161192) (lf 7010456379322219577356) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805780631) (lf 9328820300) (lf 10805780631) (lf 10805780631)) (node (lf 135801968320663) (lf 1116991671688134708) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001951) (lf 1103489670777962516) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227927) (lf 7305631310497920057364) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 810731500911099928) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 119852807847994) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 7305577260705321746440) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293511) (lf 7010510430214329516058) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 999887085186564128) (lf 1597573)) (node (lf 11208532131) (lf 963853888912982040) (lf 11208532131) (lf 11208532131)) (node (lf 13222035588) (lf 1080989262411497530) (lf 13222035588) (lf 13222035588)) (node (lf 13282196226605860044900) (lf 5903651732698609958920) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81000834017446539126980612) (lf 819738704393715736) (lf 909835983359918150) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 1026906483659014172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1080992560946430024) (lf 6375989323) (lf 6375989323)) (node (lf 141303419117745) (lf 7305793433487435923464) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7748434236364146507923) (lf 1116991672963498036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 8855419034664868462636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430036119) (lf 8634085152666482901082) (lf 14430036119) (lf 14430036119)) (node (lf 140753998954686) (lf 7305676342096147333132) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 85772310036618) (lf 136347495596043) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414164371814629402) (lf 864791189114060854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321377) (lf 1103489672254357546) (lf 15101321377) (lf 15101321377)) (node (lf 3260711) (lf 7674737328758622568468) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 891802893152731172) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 9150611964845915668504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023109831) (lf 981890277923520576) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071986469458493610) (lf 7305631303900850290696) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 647215) (lf 1035911486507892760) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 9150638988642703196188) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1080983764853276748) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219))) (node (node (lf 810733704834072708) (lf 9328721978) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 819754100241744018) (lf 98961147248692) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136354475983000) (lf 9150639028225121796196) (lf 136354475983000) (lf 136354475983000)) (node (lf 3252619) (lf 999876090070286348) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1117015862219309152) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 1080963973643862070) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 1103512763877933126) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7010510428015306260502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 7453277332776530870314) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 8486313007608072929308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532530700077023300) (lf 8855491103254022799424) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13503521126143666798638) (lf 6272640657369000624136) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 5435957261) (lf 1053928084040663068) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1053936877918699564) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 1026938369496236116) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 5903633720499123699724) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 9060319304) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282388631) (lf 1008905279020564532) (lf 12282388631) (lf 12282388631)) (node (lf 794715) (lf 1103496267042521096) (lf 794715) (lf 794715)) (node (lf 3244301) (lf 7010456383720266088468) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 702645110390882328) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 8486511180285328752694) (lf 17248559295) (lf 17248559295)) (node (lf 1099008066820014244) (lf 7453115184498247565320) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3375425) (lf 936831192845123606) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907717) (lf 3187075) (lf 7674737344151785357360) (lf 9731907717)) (node (lf 1450149) (lf 85767544700956) (lf 1450149) (lf 1450149)) (node (lf 1053962173196812426) (lf 128649974677576) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 8191120055436793167880) (lf 16040943791) (lf 16040943791))) (node (node (lf 14027202705) (lf 864790093561856052) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 1053936877918847020) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 1080989262411497556) (lf 5704818709) (lf 5704818709)) (node (lf 2040055) (lf 6272613637970259607564) (lf 2040055) (lf 2040055))) (node (node (lf 1253527) (lf 125353386082380) (lf 1253527) (lf 1253527)) (node (lf 12282405017) (lf 8855419039062914973748) (lf 12282405017) (lf 12282405017)) (node (lf 12913148743045081579550) (lf 134700241584150) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162395) (lf 6272631656766815633428) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938201) (lf 8486313005409049673752) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 131948912148538) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 666607518621007880) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162443) (lf 7674737332057157451802) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p32234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11223edc6670e4e1c823c2d1930f091e8641187da8f3b466c3d043c185c6077c1cd912307821e7443787d8900f1f74403477f90fe1dfa8ffd123051e44fa8fec08501ba0ac4021809aa1d3005487487a0a3f704140b4814ca2ff023c8f9415582aa047a861d17f053142ee04890ba8ed7014c861425d80ce0972060c76b018147e602680ed228947de07f91f5895603528f9c0ff23e312b406a47998f32027a8f7c31301a947b618a80d48ee321543b851eb8d1a133a8f4c0f303a5479e0449172a3cb1fbc3a7486390c61fa43f383d4a2af03f48ab51e3818e136a8f0c5eb107b219c41e51b787f646da8a5d14b0181477e16e9122a3bb03fc8ec51db8fe220064408800a3b3024417480d4a29b03ec06a476580c603043b2887f0e9e01ec002912486470c8c06a47f3818245340a7476981821d943b4887f10de1d3c3f98079000e10c28e9c0c10eca1da443f886f0e9e1fcc8e984308903024c24051d780de0bac06a51d588b213328e6c1df010e47328e9c00700f547461a99130a39f146430251cd8212472e1a99172a2af05dc8ab51c98ea61ea28e3c0e3093a46ca8e1c49500c60fec8e151c580c6470e2298432a383038c25185e7236546fe40484cea37b169426c476f8ede03028ddc0c10eca21fc3a7807aa373018c0b6814ea36f189c23851b58ea6202a8d9c4550e7f018c39f519582da46528d8c76501814496892825c90cf220c43386b6a357018c8d551af8ea61eda8d6c59509b101f6031807ca35700f403b51a982da038416b9130a34f018c42f51a5879a0c2a8d1c59709a144c6031915510461e8412d800f000a44c28aac0630eae1dec8aa514ba29609828d0c7770f0544d600a80c1226a1cea3d6c8230f59467e036851b02bd467608691808ff31f743fc519b90461e1a3ccc79901811d9e3b380c0a26f0e6c0609137032d07ce8bb81f2a3331d4c3af429587360a528cbc08905291f4644187d0a32b018c07081d703e605343bb878ea32721543d547638f5a208c3b1519190ea1f8a874c8230e8521d643b88748edb1db406047cf86620d123d2c7a521d20c1a3a6c3d10e9a1f3a888d1110685463e10283f0a31b0cc41a1518b8f8e1fa443e90b0a3130d0c8c3c7c70fd221f437d51858c1a42da8c1c4af01a94606036836302b945c61989170a2ff030489a87a6a2fb21fc3d2517b843617a4131517990de1e728bbc78f0ea721bc3a9516980ce45a28bac16d03e545ce03280c1229a054a8b8c343220f441c1cf516f910a1f3a8b6d1110df145ae3d387b5061106060278180a2d300ec03b5113a2261be23aec8810eb9447e88f830881570234055512b8d6e44ac417515d8112019c10d915d052e1e6c8b3c8810f4d452e8a5879ca2cb023402b80ab81e602aa8a3c06722b911f6049847c8f331d9443f875a8e8b294452f823915711ce63cc87a10e721d143a787f7228d458e3b480c08e7f03043b287690e721cfc3a787f3228f451c03d516190de1fca8afc7a110461fda8aec21b04b9456e1fd85090871456607e91578b4a084a8aac077000605328a9c09b060e1d743dac8810f694546049914f895203528a4d14901811dde4378776a29b1ddc8a5c86f0ed145263b590dd02991eee3a287baa28f001c2195145811a02aa3b9c87f0ee5450e032803d01c205b442fc0770182217c3a7514190aa1e1289fd0eb060d02a604680a8a25b44b43cc513d83ba053289dc87f0f311e0644087808fdf21fc3f75139818244de3c0913591021d9a899c78b03e9068e04781a28ef31de442a879ea263053403b912f8ee644b643f874ea257221443250d78126435a894c7450f41449e10285a8908f220c42351258f4203043a2876ca247086c12d5121860e447e06087b310bf21fc3b247498e92217a88ec5750b51069e04781a68f9b1c9c336871c8e971d2c3e65107a20e1f3a88dc22904561b3288cc6d70c2a1bda87ed0fd0f9d445e19891158df6444e1a2911190e61efe44187be8e8f21d43a387e307a1143636e842f0a19443e11280348e9b1d343ef510d83e20f4a885c3d306ae44263ef87c9910a1f223e0c7c107a61d1c3f15107910a1ef2882c32f0689440e0a4835690d321a435b51018dc61c7287fc11d02361b3287ec88510e1205e4428816a1f7171436650f990ee1f0218bc32b062e03522e2c02f0062171287bc6bb21791cde179829e89c30bc41504419883200543f5887f0e6d135e26b80c909c143d600d8031083d0aee11082bb053d43c625b90f0a1e714a4291811ea193101486450f18a32164a877c093096210142404cdba1de336c305861719a9336e66d860d19a543be6688ccf0c223332876c30921d71e64874c87f0f65439e39590e587461c32871c0c90419438603884430dde11020c0c06b01ea060404050df8fea437642a8778a1b703340688034844b088c11286cca1b301c42588440a1af12cc24050d5831e1502869c4bb01a9434607a806b031a0202867c5a1219b12b426f50cb81f60cb2864c093096211e2860c09307fe4302863c4ab218b01c41fe8442a18701ac07c8080a18312a423c50bf8956110285ec3a50e1942ee17a82a2a173089c14f50b78df2173485ac8731063220c41850b38bf642aa0d0c11d034142c636d86faa15f0c0434b50ad866a0ec41ce50ab844e0bc413842b386020aca22fc42f08bd) (ReplayFast.packedGroup 6 0x1c8a958c0670fee458489492afa2c6002c12e52ad87fa110241ec83d0bd94aae07980590151494e07e9252a5530fec22a92a7886647968f2807a834312dc29181a10a9e080c2c952a581fa47c2434c0650a1221a486f8152a54706d404d52a1807e038c22d807aa53f16ec31d43bd85b20f343b687a107794a7601f844f08664a6e8f280789e0f4a6c72080d91e0d4a6e07080db1bbd4a66177869b252f12bc3424175822a05d22c5c58b252b13c42aa5293822a067a0d0c54f03414a4634485e30cb9490604d924103e94a3e08d819ea51b0f340ec81f2a517057c1c28164a513078c1a9814ca50f13c42c08554a473191c91c5285833e068c08e8554a2d70aac10c916aa50701648a2435f8a3e05841af90bea50300f403d52038b86480a93fc5f10bee1b3293ec2ed065949ee376871a86d726d42b1898486bf0d7c1b592798812101c36652778ff210c289bc08905be44da861c08905be0e6c8615275a25a0972939c18f04250fbe8e2841e87d30fbc1f4870ca4e312ac221526f8ce61c6a936d12d04b549ae25b8448a4d31d3c24c882aa4cf168410943e587ca1c32932c6eb0e52161c38f526382ee082a884d10907a1498633e871aa4bf0f6c1e4525d802e02a2899c7732265496e2da85d6a4b3191492bc6670c7d495603680d48d3f1a7c34e870ca4a7168410852518e561c72927c39b03be065a926c2ed23e546c610c8297236208fa925c5bb0c8119a633480d4a4931f743d1524780da4812922c15f00621102921c1f5013a49063ae878ca47f0974009843286eb0dd41b786cca47b0b5c2f2868b0cb9434e17d90d2a47712dc2948446a47316d432052378ef209828bbd17703e948d625b8440a46715a40fa523186620e72917c3430f7e1f841e842c589561362161c2c505861c321efc3df0e1948b628c8440a457001c21850ed85ae179434590ed04b948a62848152a44f20ac89951bf905646fa912c02f04a91c46388870ca343053c8d08198a42348441e452238a36058a910c12f0ee21d0290fc6410b6a170c12a521d87fa112290dc34f0791486606783c8a42f1d4c03d50c58972431290ac6d30d9e0e5a8afc5e722be451a909c3c90dd6484617d871aa41f1bac38d520d85f60b2e25c80d4858f0b2c38582c6a2d70b548b58296a41703bc8a251ff85f6035240dc2fb0791203e40d880ea27b1dcc89e51fb87960f228fbc75300ed47561fe8422a39b192416647a581120aac10c87a4a39344bc03b51c7a39201ea8e2c40308021b328e0c077225e44f28dcc3c905f646de39486eb0b0e1c6a8d8c7950f51469602d91a4a2a7037402182b122a546a60b6913ca34b0d2c09e51a38a3e11028bdc26122bf457c219515d80ce47fa3d2c2d50f49454e04291528f3302143cc512580ce44928a5c0672295456e04591c6a2870b5c8e0473980d21ce2442c1d722850f0603383c0852b022414a488381ca4752440c499234521fe16c91a490ef022c8db486f894e15fa436c2e3239921ae034917a90d3127c8ad486583ae47ea430c07123ed21660eb91b890af075c8d44855892e4712427c2dd22b901ee031807a80ef018c03b407980c601e20cbc087032d096e033825a813f021404f429781120a5a0ccc0870331066e043819a886b01a421a443380d210ca04dc085013511be045846e886301a4218443980d210e221bc069086d097e033825e84c7019c131426180ce09820a9c06502a5053e032814e82a301940a8414d80ca0532236c08b08d90276042809c81430214050429981120a62238c08b08e1212e43b88688f9721dc3e5483390ee20ca3d8c8830f611cf6437873c8f2b21bc3ca482b90fe46c23ffc87f109d1fa643f87fe8fcf1fa43f347d78fd21f5a3e3c7e90f8d206e415881a902720ac40947fd90561ff2422c861109520fe430883e8ff721843fd483590c220d23a1c8850e85210e44288449077221441d47dd8fba2162420c7dd108520963ee8824901b1f7440648239046215a410c823108113be42a84ee903b2154410479190aa1e4239dc8810e751fb644087ec8f2722043c946b790da1ada407c86b0d6d1d0e43286b68ae720742b944ef901e13ba00ac74300291d063a080148e7b1cf400a473b8e7600520f9c0e100c607ca8efc39b03be0b7c1de519d80ce477a89ec10900ca44f2270c09109c11cde0488736a1e3167c87842bb81220aea85fc071217d433e07e90ce88f3024c23c40af811a02ba2ecc6d10bb10d36369834ca16701bc859447b812611ea23fc09308fd09c60378270854f0244153429f81220a7a150c09105410a8e04882a2a173024485c42a581220a92221c0710885058e036816282cb01b40b2408180d60202053c08d014d02b604680ac82c301b40b0415f80da057a2ebc6d10bad177e36885de8bb71b442ed45dd8da217720d0c08f0341067e047819e834b023c0d2444580e21112223c071088d1106038844082e305c48ce50d9880a4362904c05321a142ae03790aaa40f1ca4386520585f6460a3d2c7a5052d0576036815c83e707cc03b415d82ee0572901c5c100694806036815ca2d3038c8b4417580da05d40ae4f799ef206b40d58ed29ef33c1c0d88f788f6b0b643da417b80da05ec0ae47b581ce0f3418347a78f6a1e9a8cdc04d01da02a28c9c5a509bd448e2cf820c841f167c107444980e2)) (q (ReplayFast.packedGroup 6 0x15c42b2897a86430c841d1808d01220b3416386490c9e08cc46e893b071222ec48d48dd84660e2446e86fb10e620c43df918d12324d7c48948dd8d5a1b6c47d8933231a185c46cc5cd119b20d43e1434791360e449b9808d0122248447386db064225341a388730df2185c18c89491197092c16343479136239c1c8937312420d1c46787bf11950c861d1808d01220c849b348cb871e0e2445088fd065e04941a24347a6da08cc4658121069623f4197918b068d232e1d188b5811a023c0e8489b87224dcc44d88b5124123061d2808d011e4dd245ac38f0712228447e832f116a233c092918b068922d647e832f011a023c1d290b110e61efc7a1834491374dbc44d489f89421984411876c91370e241c782a926ba024c046802900320244015808f026e226c1f583dd116a2304147889f11963bd47f9827504aa3bc491c80991309232e0148019026e02341cd88af1d9a0ab47c7489f851e0aa4049808d0032024401588fb113e24e409292391dee0954499839b047240aa460c3dd07d600a400c8137011a024446088fb113e04947648099125523060148019026e0234048808f11824e044578ec905623d047c68f7f06a609d47c348c19de63eb47fc8ffb06a60ac47fa82751fe122d60468091011e23344658335116a23041d08ef31ff21f4c15890f923192306154809300320244015828f1dea237c7f9923904a922d644980c3041a024c048926511b20524460828f0736237c91c88b49183030c0498091011e3f0c89185591f8a152c46d48b591960aa40468019012200ac12a88dd047240ac811489b871e0e241c89373113622d446648bba316463245ac8cb115e462c3e7489b80520e3c00c8389026e0aa49ae8093011a0244015808f1eb60a3c45a8ef71eb23b7477681691182226c91c8255117608e477748b5871e0e240148019026e3d6c147808d0736065478083db07ae267445a890e933b4df42b7899c916b06540148019026e3d6c14782a901260234048802b26c622d491c812504aa26b411c8f6b035a3b127acc2ad055e06d47f3827f1fc53bde046808f1d820ab41578f5d04fe3d62778cedd1de20d4c77b5381811a024478d81b11f154dfe15782ab1e454df60498091011e156c2ac86c70c861cac38c83f0a6f721cc3df918c9deb023404782af05563bd2815cf0f055a40aa9bcc5af0b994dde049808f0b0a15627adc0911eb64ddc0d681b11edd4dde7ad808d01223b240d58efea6c74d8c46f5375840a073a4bec97d0ace25da7a1c12103a13d069ba8f4107ba3d2a457cf4326ee226c09588aea6ef049c092890c9e87224c465812911ad3d067a08ebf035a3d0a9bacf4707363d02881c6e122054dce9b7937191c215bc4d0536f874a02340148019011e0e3c1c4813d03a13fce0468091011e3bbc7f882ad1fe54db61d2808d0122023c16383eb039d4dae16388f8a6d31cac38f5361874602340489360a6cf19341665365851e0e843168fe5908a1f527adc08d0122023c7798fe5036a3d6a954c49d25514d5e1ab93570df14d8e0ca89b4a4af024c0489256a6c30c64166535f8b5e185c2e6535d80524d6e0bf9200a6b31b6c9ac4f01a69a3dcc0d88f00a6b30d5c37d93578e9621f29aac56111ad4d4e049808f26a313c42ad41fd874a07f40e7534f811a023c0ff81ce9dfb06d40d58efca69b06ac0d68ecca69744bc0a6422d845a08bc366534981120b543b6534781560eac05451db893a0fec21c91db08e14d1625083fb0bd210e29a1c1090fe54d069778480a67f022c24f882aa67b0b8c0f39162a67703740738dcea67312e422342b785d20adc99bc221053d4cd6176933387c20f22998c05101014cbe30d86171935325630886150c1a3252697c5611a5d42de2d790b69a4f158469350b5a16a1be2996d1b9042525fe2d785ce92d325a44af841512fd25a620b841112d1121e24384831d9d4cae2b18caaa653158469653278ada3302992c69326471d2443c5321a32242c294dd29b08614c7e25c871aa63b03f40778ed4a3cb125c22991e5086d4c6e34693198c4e45aa98bc54b08d91d8e1568762a62b016c09e476381361d8c8cb53138bf609c2988c2ed079146668cc809aa61f189c32f530d81220bcc06a530b820a042476053098e761d42983ce1d0c4e38523f9c0650fe54c1602f8034a6071ca438d47a785aa0c1c3d39196a6030b5410c82ab052d4bfe25285e308654bf608a8164a5f7146497cc4b7088d4ba625892e89ea73d4c28c8f4ea5ef0bcc1e442c1858203c48a252f5a1f21f8a979c4db0b514bc62d685cca5df13c42ab4141821e067a09dc141003604ea976c2f505754bae322870ca5d3101422152e78e5a1c32972c3470d66173a213c64b0d55107620e801f084d4b8e1ff841ea5c31f1c1a1499b810a02244cd52df82b24b76379852ca5b71ccc19386a2a5b31cc438652d78d8e17642eb805f0802107a96ac7d321f21f3a969c5b50c754b4643986faa59f1ccc38652cba5960d12966c5b90b6e00d2965c6af0df50c8e361855486230c4419152c9a58216a2963c6750ce6035496092c589aa16a2961c67501a946468c883d2a583080c06a52bf83d216a24cdc3010569260e4cd8982a57b0bec342499b8ada266a95dc33107414ae604580890c5d4ade43a8848a56b12b426a80d48c5f16bc31752b38dd6) (ReplayFast.packedGroup 6 0xfec23649c583ba4d0a48ec023034d23de47b891d0472271290bc5ad0b950d1e1a386fc9bdb0d4c8a44deb9e8a37b46e481ad1bd53d167a28dcf0362387a7a2c1b5035637322e8c2390ba1209e322847a8b370e442cd8827249603140b382130046005c7a28df31ea605a4414918f80e201ac6ff84511bed3f8e0098005254d3d4e038806d00d6386c2288e129e8b01c4036845d08a63f6c0b690189be701c40358e4708a238fa4ccc64b0bad264e272850c92cf22dc4acc4c3114d254e038895308a611647ca495380e201ac6fb844b1be924c6038806b1262429422e8eae9263114c2288eba925b193c3864925a3561d3c12c882a92470cbc917491587ea4a72488d1af06112426011801702720ea409e490184c61de40a948ff9c2e05a46fd48a3818a227610983a50419226606880c509b120b61c8821290530e3409e4827872a485a2cdc395242e209c2cd83870dc60e441c6839500e201bc0358023002e20a444c81f11222228c09e9257113a20b409489151bfa1c6430348a380de01b40358023002e38240b4813d1bdd22661c888270b360e341ca806f00d6008c00b88ff1132256409e925724de2276038806b0046005c09e9257025237dc2f38dfe91330e34371839111fe0e1c41388290b360e54038806f00d6008c00b8607027a495c0948dfd1bde1c64416c06d00d6008c00b813d24ae04a46f483531be520a649881f11245209e2cd8395018a1b8c1c88213070e0344038806f00d638d47238e431c7e179c413893524ea137a413c6e3072a0e1c06283910426166c0358e4500e238fc723806f1c6a179c0368e05071a0d4c71d87190c0e24522cdc38707220e341ca806f00d63d1441388b7114622742cd8898904f0e341c883871e8a209c4cc8967124a20a4480482780de01ac4848993125a254c2cdc59b065e209c41687bf0fce0d0c1ea823305fa0a1a7a2c023072a005c1c6813d018a1b8c1c8838701a201b492b8f45122a49d48c784dd1ea13d168c7807100de01b40b6816f1e8a3d3c2f38f549333008c1ca8017071a04f406286e30722084c1c3806d0a72266448a8fe324ae3d4c8c7c567116d3d4e0b6816f1eaa11547a94fe381a2031426c807100de3f8c80a85e72039266606880c500da009c00b918f24ea108c26f921713323d460b6816f1ea12666806845b203924564dc88bd12b2245449a899903e220a619781290b360d1487c8828a4eb01c4037866d0c0d49be0948deea4af22ac4c981f112a5492e4b1856712cd485e45b91a18ace22aa8c7c07100de462e2d98604901f1b74407850ca2171d543fa84530862001c03c50e58c6e18e42ff500585ae449239cc73904b93fee0ee81df22153fe628f817d02bd3fd610b8ff385ca0972266c4cd01db485c405404d809a03b40404ff18972110a7f3c5bb0c853f8e801845320091e1e393926e8ec70ffc23c47618dda1c722a7c73d0f520a5a0cbc54f034d026e1cd82ad0136065c001800f0ec5026e3c391410f5a1d8414a800501353f162a5819a8ec70b543b14fc383ba04240a94d1b80ca07943b64d19881a1b32689c5512191326e16e82628d53017421246a58d4a1c0c3544525823214940b241bf837e05025f2c1e302a528a60ee8109035605a48d043038116189c10d912504ba213c3d183030fba19724fed1910df90dbe1b78c0f0ada2ffa422c0d5258203cc419c3ab0fab073c357c1d3021e069a1b7cbe524ca0ebc2c387290dae1b6436d86af0daa1ab462f854325de064c1cf87d30faa1f4441988450fc227f4514836f257e0f4a1b7cbe50daa4ddc278858725de46dc94384b50a6216941b7852d1e86101433b847a86df2f948db84b524ca0bec36b86d50d5a0454949836f24aa03cc65a86cd0da61c2436881d3027a007c23d86771936334c7a08d3a996b12d4319840d08f5317e62785630ac232b2627cced17cf15b465f4be58db233842b68cb497a3210c3de4a5d83260e7a4fec9fd17a2313c68c8f590786161438e8d130ca619dc68d862b08d232d24fed1b70b0e194c4fe8a5d1eb22f9433b8be70c5611a45df4a5d93fa46dc3298c5d0cee317c3158469187127f68db865324ca28a41e18c5d18aa19dc94389fd18bd28a68db865317ca2f6c33b928717ce27f6232862a93c727f451489e302522a7a514c125025628a24fec9fd14ba049c5b748c99f86232409488d49f87049c09289089f5b01b40af802901a93e3e43988310b953e363368f878dd21c6a40ac6d70ded204637986cc8d631cd487245cf882a204428086b10d6a173c46683449023204440a88350f8e4b927b5c4151ebb16bc2e5415982b21bcc7a14f598dda0f0c9b44f4389e21554974852c9e83104c30d85ca9def1c2c381918e9deb16d491c92ed0c753bce2d985d69de317642eb805f25c53bbe32a85b10c553bb602c80ae9dbb024c048924a935b0bf4349499d8b5e17344c2d2e11071094604680910c9e0944167497d811a024418c8247058d24e693a807a925726fc2b389a08f9b1ba43e64919875e1c72487c4c50d2123f6049808f0ab1236e9aa88da91f715bc2b8897691a7235c2b688d291df191492b48e38ada25f246fc64b0e1907f6046808f03f9226e33286a2868f21cc3df87ce86430e449b9889b068e0c84472838911c60e3c44b83350db623bc46ec12922290c8618c83209177))) (q (q (ReplayFast.packedGroup 6 0x31429f859b11323ab434f882d1c7d1a7e0b48597116d0c0e06880c50606136434f49978bce0b5c07392b10872003400990048d3f463c34f890980e201ac26189091d3d130e9178ea708963ae2181c69f231e01c4035830309863a7c71f85a512133ab422b8eb0898701ac2618e3d0b4a48bc75344c380d6113426185a51c8d130e226844b132d0c0e9b4869f231e130c038806b26de242474f8df706063ac24e6c5a3139a1c32181c06b00e2115c75685a30312076c7d080cf00e201ac012903d0d3a1914326869924963a241508eb31d560b5c73c84a70bca0c0a4e6c70301a203147d484da9213130c2ba81e9231e1a7c48487030b5201ac4e693751be927369b4918f098615d40118017031204f41a5937d0bce0e3429e92e10bb62734038806f0dde18129bed18f0d3e01ac75384c30aea07a448487030b524dd606880c509b6192c4b4537380da01ac708844b1c2d48be228922e9213463c34f936f1212481a9b7c06b0046005c3698d49031204f29b6c06d00d638442268e1a92132424035844d26d9242603589091bfd4db66fa8909831224229b4c69f231e01c4037806b1cce39942268e6ea6bf0d4c42b517782da37ce8bb8076917b4b646f9469f917a116c34f935f00e23e8a9b1c74f00ed4d7e45e803f08b6116434f84c300e201b4011801703123f6c85181e511323e542ca901901c205b403b87550f2207d40d48138813f0ac404f4f958b4a226245ec69f231e01c445e88c3a11a117484848bd913201c48c7869f1f2a06240368fcd0046005c2d2900b02da4d7c45c8829118922e630a861d0c3622f446188b90c963bca9afd18f0d3e01c4848535590f21bf29a1c579104a1df2976c34f22951a7e22a8453089e130c251918f01a20314037806d00c23e6c84a8db71fa6414c0c484d909b6079428485a5202205b4443929d20fa242434f43ed80da01ac0ed81e51c090f961f683e4a5cb085c12d52e3851e42b2970c07100da1b1c360852ca57f1df4412857ca54f1b2c362852ca53b038c16b882b0fe61d3c0018076a3a3086c892514785ba451a849c0d1018a28a426d503d818a034426d500f83c647427e8c19f1c593ea60628017268e02ac3ccc64d0e1910b616b821705621e6404f842d0ebe45e412e4efb87923a5a751c6db12a745b48824607804e005c368842289873bec038806b004e005c26186070b3a3abc75d844d083e3a92303c4c30c0e254c751844b00d6463c7534fa192121c32751c4c30c0e254c4cbc06b1d7125a64b489730826265a4a9c06b08a211348c78ea28c0f130c038806b004e005c756860708ae107c74f460780d6130c0388eb089873bec4a986070986113c22d845900e23e842ce90a49f4301c40368023002e42847eb81890b3e04f409c9015069606a4070816d03ae3e7c81d44c392a606244a98efb0c0e3e842ce859f1f52130c070807100da008c00b813d02720d2c0d4918f201e114c7e68fd12069403e070806d1f9e40dc7e8c1d71f3d3ea60388027002e107c805845320193e8601380171f423ea4229841f212616948074fa980e2009c00b841f211d3e86261807100da008c00b80e11f423f640c481d7027a04e41a581a91f3e40f27d0c455231e425a7cfd1772355130e0138017083e01c40368f9f08a6423c7e6859f09853e7e7cf90931f9e167c0b6900c9f3f16742d28fd102da403a77dcefb12a537ee43987bf2209254e6fd80711f423e7c8c789529f43181c6fd80711f4203440628fa30b3a166c4de84df1373185492b89b89bf703440628dfb08a611547d48fab24eb167426c518f804e005c20f4dfb80d637f4035918f00d622646fd526f8dee1d0c438518f8b3a37ee8c78dfa8c0f0344062806b0b2a06e4303926f09b237ea4e6c87b139949be2ca8efaa4bb2264756522f889a3a8a75ecebd089a3aa24e0c5b30bb121ee30a861b13811ff63fe887aa34320043cd4feb85c6474277dc59b245d37ce4c388a3259d181e2cd922f03720344062860708aa13647d443498f7e0d22303c1b901a203140388df28c07181c36086029be713647cf4987818a49ca4b3c03910bd25660068438923b031492e41b98372203e2cd85368b3316647f581b11e0916660da81ab1df5132e3b9814c898705b480541b98372059c2cd8540837306e448e84cb09862564281845d00e201b47ed8fa3031e00ec082901923922162261c189234106e626484c3123a01ac0388eaf111201bc733806d1c2612fc26580d100c2009c0dc81670312063c6fb8e3f020a075c4b385030b26150c2cc91490ece1dbc1a8835310021f7474b87191d66197c33086250b62203c275846d08f63aaa2ccc06f00e201ac2cc8e6692cf01ac038806d1c26075c082806f1cce1fcc2ccc2e505c63acc38c8e96837301c448e806b00de399c0368e13097e132c2cd80c50a7e140c2cc8e3f041a084c1ee8e9703c60d4c171886d1c5a06ec0dc8ddd1bee021408291729263085c802491d899224742618986923b112c2298451097e130c26584bd0b3601bc03589311ea639bc75385370a0628a42a0816712ce1c9c350891d0e3238cc4368e9c9453009c00b864b0841259e228845300d6166c9178dff1ea624c45148df3031e259a917c1890a8128a60eb8543020a28a40a78e330eea1544400922f1d6d495e3749274a49703440138826a45f) (ReplayFast.packedGroup 6 0xf5c384896911a216d490c855306ca0d6c366488b820a01ac03089bd089a235405f80bd016a223c4e68a291116391a514c06b1d2127360358e9c9117034406283cd111526f608280d1018a01bc03580611cca38f47438e9505ae075c07383cd111e222e8d681f88857029c4518909111221ec0c7816706060414037806b00c210ac445849d11aa399471e8e871d2a0b5c0eb80e71bd92356035844d1c8e11340358e91089a01bc0358e6f01ce075c082806b00c20b5c8a483531d39222e0358ea1089a3ada215c0a711462424444887b031e059c1818105019e01bc0358061004a222c7208e691d423a2c0eb83f50092039c16b842b0eba1cec41682171cf6395c14f82a9057a4a8c6ef488b91aa222a4ddc1d701ce1fca46ac3d7070a4862468c12100d63d140e588d508222342445c0a71146242443d80d1018a13640c7806b0b3a168c44581d703ca3912445c88b0e1a1274037806b26ea399471e8e871d4a3a9c2848996911701ac36889691ab122264dd89b901a2031403584d91112273444584111ab126ee042806b1bb611346f249b9810e021404480cf00d6008c012891d1b9a375414f83ab033d24760628017268d10ae3ba842b0ecd2426451890891ef465c3d6934891870d3c97b488f8f1e1e2c3bb882b085710ac0a7487b9146029c181890900d640f434d8ebd00de01c4301869d072a01ac082806f00c20c7413f838b0bbe21ec7378ea71cb617a41fa8049042e223c8748ff490f701ac226887b11ee394a45ec06b1c7a113472348a3a31e228c0538455089e063c80848a39146029c22a844f0606034406284d901c200ec0b38105004e005c2ca859d0ffa107c45bc1d7020a22dc3bb878f03ea06d479847fd81c21ff48e488b78372425a3fec6070ff9228e053845508a6113c45148a783ae0384082916905ae1d3c3a9877322762164217842b255d228e8c79094912b1044453488d8e4e1c323fed09301a2031400b84d909b64d1c96c44bf8a1222c20dcc1e50a12053a053c303014e06e47ca84be8f1b07940a644bf831e12fc067807100de1e340b588870ffa0f744c3859f111a117482a907f21420b5c07181e5243644c2446c16b00e201bc03090572146420485282d701ca45a40f292688ffb1e34038806f0ffa415c851908121160b5c072900e8ffb01c4037845d20aa41fc84482d701c6403a3c6c07100da3f5c22e8fda87ab0c041ea44bf8ffa1e3425f47fd87d601c47ca87fd10cb230c22c845b21451ff606780c5004e005c514832d0c9e10822d3c27f0bb112fe25f83eb00e2033c062806d004a063c4c3820b0b4a169c38683ab053e09fc432845d1fae40ec79b87fd20d92196038806d1fb640fc8378f390ffb05ac1578894838f071c386478d80e2181c6de850b88b636ba25fc0c500e2005c05482c1228a0eac25f86d10c0e25a46d744bf87d61c342d38986841b078c7f541b9814e06e4038918f2016116c80c41b9841a06e4053845d0a160c0c070803b097e1e320dcc59503711e36038806d1fb50836285820d014e0c0c03680711fae075c082816f01c200ec03b91770e9e16543b988590a0614e41ca85368a1708341818071004606a40d5850b033e3ffa285c3030352029c22e81b500e2247479c44bf83ae45da230c1d701c245da106c20d03ae01b403881db1fb2167444c420d81a2031426c80a7060605bc070803b041a47dc3c7420d8b2a029c181816f01c201c401181f5035208340cf85988573168c386420d83522472053c07100d60c0c062806d002e356c709810508c2083471f816903ae053c3bb878f014e0ae475684bf01b637749a389cc897f1654035807100da384c0eb81691ab607d43fe81b5139a377215cc59500d601c40368e1303ae04140b4814f0eee1e3c062801701d2142a053c06b00e201b4709830308c2083471f81d7020a05a40a787770f1e226475680e9037207d40d481b5014e37720dcc5970371029e074806b00e201b470981d7020a05a40a7877b0f7643740378e67018a018400b80a7097e39e443282b909921304744888d05ae030225fc0e900d601c40368e1303ae04140b4814f0eee1e3c0378e670046022416e87f3097e1e340fa4865818a005c05382a900de01c40358e6705723a2416b80e70611203e0da880e905b022410d873a901f036c04e420d80e201ac0368e13020a203c92e898700d601c40368e1307ba3a5c0f1806f1cce0fac74482d706a60834075882d22e621b40428e2d03763772416c18f114601ac0388d5b097e12542608eab1376492c45e480f8b4a203a106c18f00de01c40358e6700da384c06280232246082c1068eaf07d60f742d28e891d2e3ab4075849910da3f42230c461101d1ff6035807100da384c0eb810500de399c06780610ffa07d43c7877710ca4a241a78e9707ae0f22407c027002e107c48447fd80e201ac01181a90f1b06ac7e8469f836a490a230c4610b2a01ac038806d1c26356c18180d1004e005c2d28e3f02d2075c2d1903d083e3ea474f8ddd00924dd44b481b501b6175c0fa85b50f1a11ec3ae8eab09160272285c1f5035206d40548ddc88c32264181869f072a01ac0388ead06061a7c0368e13031e38fc40785970a1626f4230840f121111863fe8461137226ea407c503101d1ff630e84618dee1ff4230469f8a0601ac038806d1c26)) (q (ReplayFast.packedGroup 6 0x3452555c56f15554df62b0856d19714dbe2b6936ea6eb208c3fb53738ac215b465e4aab8ac2159c555536f8ac22bda9b6c561268d4da602f8422a5a30cbc43392d0a68f15b45ae4cb78ac215b42b38cb6a6871ae435d85fea67b15c4579533b96b215c452b532f8ada2a5a996c56d16052a4e2b68a92a62720843fb52e78ade292a970c56d15f54b4e2b6856f14a92d862b68b6094d3159c53452af907621c28c2c5ad0dae4612951c32f0dbe1d0a948c3290d5546b62d986f12359276e09489daa51308e4885d10b216146261979188a3db0ca48f6527b8c363daa937c6e30e3549a62b88ca6a4bb15b454740af80ae02ba928c23924970cbc1a14d1988163462921c2790d4549063618556951b2a349178a870ad22a72917c56b0ae23292546c56d0ace15bc546521980ae02a28fbcaa70ae232ba8f2cc2b0ae229da8e4c2fd059120563068814a35b09b43025137863a44da8ccc0f30151463e254847aa2ef0c743555169880a12c423d513784960b22888c4e709ca3432885c32f2221440637586cc9d7b0e8c75e434986921bea216c0dd085943a63928e44a1c7064c95d50c38062007c09e50b9805e069a850c6cf0e5e1c3284dc31d05a1424e07e81cea1131ca47c346a786221a9a837c4bd0d214156395871aa07b16c436b926ea0571ba4304500f881a0ffc2eb4fff8c2220527f9c11503493f8e07e84de9fa3444437e4fc58c2e1a4a743c3191d0d3ea637285fe86930d244394fa189e61b327cac4f302b64b724ecc12b025227627c7c0eb237d3e3636792e69ea71cc42d44f458d721c3277ac31f05a13b9e21785ea9d7b0c641684dfb9bf642c2698c6151a613a9612585de9d23092c2ec4e8784960b424b1c01712c5396e30c8f6a9caf0bd43514e53844e0bc41534e458dc61c7a70cc3950a71381e35a8344899b0394266409b85b2026a702c0db24810d7e0bf835e9beb077c89b4df383be430a231c4b508c5029e30680a68d3f036c34f4ded81ca442a6f2d37f2055376e033933c9b9703948f2486983ca21a269ec4a525211e6636c87988d6f12f435b409f8086027a416c0671059327622a922e99371c2c77a4c9583c23f12649c60d265d2206176914c852b0b7c14a487f81d2220243bc0e710fd21be24e887690d7079c437480f85c221aa020c041101d2a2e071933a94530be498949cd81e64d1a4dec64725a50aee17982ba84a30e9c12849b98e4e3e324cbc725220125a617890b8923b05e487149098bd21ce246ac08701124aea468c4bb11930bd406a48c5896e146495648bd8c0217fc25b8519255a09d42ed48b9920a15b448547698ed20004006929a916f1bac92848b38b6a191c2ec48b1a6461bf2455c0e30e71229e1ee932c914705bc01d928c8f6b0aac3da4899896a0bd431b86848e733f8c39c48958436326a447c58d25dd221e394871e8ffb016c09f47958ac21e523ccc4e50a211e562b7856d15151d7e3af85610ada28823afca270aca277a3a5c6190c26187469e46b788a62192303c60b0b47186430b8c9c89c3325c64a8c9287db00e41f64197823a065a261c3fd217d118e31b93408837089c27043ed81b2466403b43378096115c2e4841a860749ec1e4421d822a46020fbc3ab0e621e62068c21f04e1033e043810903ba44d2053c6d70b5a3e3c37c40618c1a49ba013c5e91fe5005e00b806d00d6009c05380d1018a018406784d91c2d033e0138f5280c301b4229845511323f7a00bc027014e0c0c2318061089e115400b80cf0b4601b438690931fa5033e03686071af9005e22a859d0b4a01b400b80cf03b63f82067c06d1f6d005e22a85a500da3edc22780cf018a01b400b9347231e3b9a067c16f01c200ec2ca81b51be50186231806d00d6009c0538d4b09860ae448e89b91b9601b4035802708c6352c05384c3057216942ce8e1907da38142ca83030082036c0da8e1b00c20aa41d583a711924902030c06b004e01b40378e09014e179c2518d4b019e03140308e07042e24c48928e0d05ca0f94196869b1c390186035802700da01bc70480a70bce128c030827f1c1a265c16b90050a0e1414060914b066e087435b87910e9607dc1e683568987424c9b644bf8ebe1e5411f4463814e009c8c7806d26e6113c2298fce804f029c231844f08a611548c790951f2a009c181846302d6221c0538455089e463c08280d1018a01bc03084c3097e137c28185410b36404482981e50946038445387f320fa0b9434d909a89870c0c231816b014e1154227803b231e04142ca859d202203843fe88b688c70c0c053918f08c605a426148898d7a1ae429644c380d6130c25e8f951112113471e4463a31e029c231806b1132130a25fc4bf0a7d118e8c78027014e01ac23188c50a5e130c458859d0a123a942268eba88c7009c37a853d004e463c1818105014e22ac231844b092e1584281859500d622cc2c08ea503ca4d0c0dc4463804e463c45c86fd10f21fec455889508c5222e2ab8480911301ac75c8f951c8d12fe25f859a8d3f010434f487b8f360972215c59d0a86164a013d18f11460c0c05380d1018a21ec484842b004e13621b2c52d0a6d009e0b3818f111222f444581050b3a0d944b480270da24dd415c4027818a005c9a3802686cb075c037806b1cca3a1c75282d701ce142425187f2804f0344013847b08f2) (q (ReplayFast.packedGroup 6 0x5ac0b48e46a8ef0cc43a15309a61201eaa3ac5091bd951ce3938760a8e30cd41d88354a8df01c4037806d0de250f43648378a8db0bd4a35c22d054d3a1e1d18e86a76f05a4a35522f8c964eda09ac3a90269449e39a9126955715bc9174a9d95562a7204fc0dd013d39163928e44848b193c122492580ce2492216c06908594b1e39392c6913f022c44f514980ca45227fdc1d51ff50ef60ec83bca2bb0a448ae4f9f81c23e7a45ec6e5117951ae0eb9424a537116401f8078a21f1e7c3aa8077000a09726f6c16d1bda114c86e88590022000c94d49c5810e2712028c051221d0c3e18f830f01a9515e39494569c8b1b8c38d82fb1c8951a60278080a8cf1ba4341871ca8cb4fb43e64bcb81f2136a5decbcb0ada2ef2a31c05d083d518607e91828ba30c0434985d0a8bf0824a2d5191a3221be2961c67325855176177914ca8b70f1406a54598e520f1438e82ef1ded515e2c285a8a8ab0b44167830f054d3bd60518ef4a8a7016402e81caa8a3023c049855aa89f09d41bc544d8d861b1408f538da71a512e617856d187d5126147923092f715842b6897aa88f177c2ec85b7083d09960b781691c1908c61328230a88b262c2b189b6a88717e43665441874a08140e9543f96da2e0a816c0d305f240b263ccc790ace15b4635543d8de21812122c5b9048a1762a1dc1d3039e043c98a543980ba04f2816c4d90d4904c61d481d3039e04c4816538d8ac24e325e8cbd10c5950de5a0856d167d50d615583d0982350d4608856317f150d62af856917ed40b60478034a04f1c140e94f139e2640b41569026a173192c2ec5023a1720a7a6f2cde520b63c741589022a84f024ca1354338e0a1a8aa18cb490ac22d2aa17c5670ad230aaa03c603280e4362a06c19d281950b617482a2a75f501c9d7542b80be175aa14c1152401509e1ff8034a84b04140a7542385e60a9a205c40b08f11f063e08342902314244e2433986722042a10d2711fe21a929c0c4f7033a4e049e3855aa70315542ab847b033a436a671cce3270233baa0ec6ab283a1a8aa0dc6f128361b32421c8430c59507e08c86cc9f431bcc7d0434d8bb21b242db85b9069a04c401a541b8676506aa0ec4af09b1506e19e8034a83312b426c54179c361424758529d80ce4a72a0ac6f309e60cf43665413834e074296fc54125be14da3b4c0690ed1504602e841f027a0ce48e241118222044c366540f8192084a0fdc1fb01a9060e0e8818326293a462da86491d2137ce10d8df290674b0406a80a31065503627b85568d631924358540b89ea11eaa04c02927ed501e377860095d72b9c2b18aea991331c42b18c889e8316bc7a054058c1a185c5c6528381e64a0aa01c3fd088950062d7862a9a8b183c6a2536f84724dba9ffc561176b15b45da4fd1847226167e886b313094ff6583856315e54fee27384e518994fce20b93f2a7f3161c4dc4b738ac22e025b2cb650ada2dca9c1d36d27054fde00c813d11694fd62b18b6a9dcf1954773532b966208e45c84cbd997a15849954cbd997a15b4675538599ba15b46585327a64e15849c25327a64e33ba9f9c41518e94fc639492c70e35338e27384e919c52ede5e2856d176d4d562b38569176126169aa85cc92ff26144bf53e5a7ca33c29f7c567194d4fb6393866d13721a8c92686a08eb71fa43ad5355906a4d529f5c5910e3523de16a88f6a7d303ac34682db223d4b4636d92d0a7cf128423653e58ada330a40cc3451032143a9f1c0c1103a15e22e7c1290b9d1a4e41c88310fce21741e882530d25060e0e88183039d4f86197812906894f7e2b38ceaa7bb064c0e6522580b648929edc7e107a94f662b38b06a7af16bc31648cda49623349bc53d5865e267611c899c90c7218c34b53d385ea265a886d10d25ea0d12165c071059513e601984f8994f15a465353d18c1e4bc29e7d27908914f3602a813c917b16cc45e53cb8dd21c72129c653075e265a09ac13504a60d329e4c575075e43a2905d20b00b2074267cc3010d2533262b68cc896db159c2b48b5896bf2db42b68b5e9997332c2b38569195d332e67c856d19954f1e259847aa78b15a465553c38b66176a9e0c5750e3d4efe1978356a77b192c4e053bb8c96177a905c1cd241607429dcc01d0066107a65bc053050d329665b8ca498f331942b48c78a76f093c2ef53b58db61b5c5e453b3865e1b6c1aa53b18bd240129d7c4410c0511f623e84b3096a49ba5bdc5b10caa18b2519ca3316f52d7630e8b54946715a42af8b5c943f28cc2348a1ea75b07340e880ef04254eae1d7871ea75315a42af8bb4a74f0ba415053a58e061c72446c6d10c9622329d1c3ff08f5403e807847aa7431bc413685b30c014e7e3258f8ca73b1814300939b897211029ccc40d0bad20663df881888ff0ffc23f526f8e4a49ba9cbc3010472248a296d2010a594e5632986a2a72715a4638539184f6180a5bdcb5f0ac62dea88ac32f22292ade2dc82430bb1296e52d85690ad62a3a52dccc30ae22ada52aca5516be15c452d4a558ad215ac52a500f8c96403a9c7c563150d33965d8856317852a76672855f0aca2a72672cce50ad62a6a3a3c7470df14e362b18c2aa71733a42b18ca8a713339c2b18ca6a70f42d47ae53858ac632ba652d3850ac6157c6525385994615a4672538396d6158c5ac538189ca) (ReplayFast.packedGroup 6 0x23c606583870791027e44b85e1052a024c04680830122023c4e389d10b5e23c432987190cda275430c809f1c5e377c73d862b1d6a211c0f084a310ba258473482dd0436449406e80df0d292586049808d012209d413c8f1326d5027e44b89d111e21c6447e89b70bc2023424e83fb08661fc43fb875d225225848a384691302152c6f18e6d04ea09e472c809f1d1d2606046808f1c46373413a82791c42027c7134961812602440478e251cfe152c4c048f1811a0244301827504f20b1c47c88f112c2189c6f3cdd51c9a0ac473949619bce3a4c1588e5c91e3024c04680911bbe3c4c73d48978dd216eca72429592c20a5473386e9112e1c644784eaf87363a5a733c08f1c5a024c75749818ab226da478c08f1c5a024473c8e970736253a44bc0911cf2024c7558eb30bfe189c2dd89d0852b024473c808d07220e541c68387052a09e413a88f11d120b1c72a82ab112d0a562f0808f1c5a024473c80cb003200ac733821b228e1e6c8b389811caa095415482949303024473c821b011e38b40468ddd01960abc14ac2951df523c60148387072a4804709838d012239e4061808d04f209d474482c71caa0aac472814911e214bc4c082131c7d258601680192a5610844b04981805200640b4813d1bed25860468ddd01263aac74f848b1302183c4b04425805a00642124eaf8ab23abc4db552b939e032c014802b070e09c449b8e6707220e549008e1306a63bea907c03300620cfa85ac61b21690d16048809324710cce2c6920e82470ccc0918344a80b3584a028dc2aa3f114c22c951eaa531c0438386aaaa3f547c6de540588a636f25c2d405170a18445c34b818a962e0297ac5510b25369e07280e31b4d45b68eb8600879f4bd41e7425f842e097a359c6db22da492a1a1c6b30685549e07984a909b554960758306a25744ac2e55523883a36daa90c3ff0849547e6db805f23a9547616b825caa3710746d74abb8da21b3c3698b8902562aeaa8cc0e52535545e1109498aa2b1b4420e5513a58646daa88c6db2321543e2c88786a3ab1b448ea550d883a3562a84c6d10d9e5422a85cc7b0c2e3202a84cd011a16186464155078da21b3ca8055058c2228f2531caa70252298aa81c1210e121b4c45a88aeaa033404685860b1a0d53fe900802f04e153f62b48ca8a90719d43514cf18fa2520a653cca719e153e636894f929f7184430b8cfaa9f31b44a7bccff0c1a3412a7ac6f106f153ce198828f074153c632485bb0c7953be32286670e4a1a8493d86a2a3930a248e454ed81460b42a75c3910e4a0e1c37485bb0cee536438e826b079153a628c90d8a9cf0ebc1ce422d845a0a8248cc3d10ca62462a72c6770bfd538e37a8540a9c3092ca6fc64f0bb122f645e926ea8bb12eca2e54dd8cee49baa6dc64b0d41536637486770c013b9e3098ee6971700e48dd4ac995922d0c1478b8aa95b038c34794aca2a70f3416c9152a35f46bc8d5527ba4de49344cb50b5a16a49eaa6bc571013d044e08781130aad4a7e332929ea9ab024417a9460939b072c4e681cca9a70b8c130548f8bce523a8bdc5e705c645ea484c4a51211534606c807aa99f1a1425d871ea99b0bd415354cb8956111a3a6d0ad07621d32a64c72b28b61c7a7f4c4130b95144635a85109df33be40d881ab1e053be677c81b51fd14c8e9918ed0a98f3d840d68f74a6473ddc0d68f628d2f4c8c34b54c5938e23e411c891ea98752bc20f44bf80860ac425f809ea98300f403c4a4f8ac6293aa5fc3a5039d52f6116829e9d5f3abc2a58eaaa97712cc3b14fab9f5614247d154b9845a1cda8d7d1af060d52de07f84daa96b12a49d154b1813227ca7a4c01b296137c619a839e84cb3d241328df08f4f086415587a6a9670b7441647a59d963b143d28ec8a96300c421054af806600c419f91c4a95b0b5418554ab80a60202a54c3ab0c924282a53c11502bd013e027813ca94b03d410954a389621014224549f8bca3fd43d188410c41523e958843328cb0034a12c01322494dd62f1843926ea19729e0c647291d4eae253866290f701940338358905b20b443d49118eee1cf4275942491db16142ab48eb81c6244403d46e78dce2c0c573861d1602186c57d88ed11d6185457e910d8c965192570c2332215133e24a84ce8dcf527c561839115c20e1c568832f072a27b49e08af50dce1c942978af915e615840948af7221a16349d553c1a93e2b0c57984e5072a0e1c4f68ad10252052419786e1068a1ef437187250f92205c1ab93c10a1d52862b38af2a93f527c1c68b02a93f527c57e861515cd527ea4f8afb0c362b9aa4fc24d277a2c0430e8ae68ab716f421e8604881b1b1c2ab855b081a4f1aa4ec4b308f1526e2dd8600a933017ca1352958b1a4a52789c289055e3c4a455c2d71155453e04780fd229d02861fd849d00d2022c0ee876f0ece201c8b3875d08da465c0ca80a0a3d703ac8f551bb80c646eaa4bc483066d47c607c806b23e1525604882f101a9524e24e83fb086108be151829f045e18ea1f1c3e307b21c32914c1e52451524607c859d28313d260b7816d1e91523e2da863ca91b199c31e53c1875e4f02a45c255050d5226071807aa90f1b6488b5485832651faa41c3b128fd52061198286a8ff0cc41cf547d889e4252a3dc7d1073925ce2b3856912e54c8e99186f8a8f3))))) (q (q (q (ReplayFast.packedGroup 6 0x156420f838312f625921c1c45510c903761c880c3041622bc00c8029026e024c046808f01ba0a447bc8455114a0e4422a89510196023401581ed1d86036401c8387255217842f382711ed9037600c8029026e0e4446780cb00520e1c90083c901420e6c06e40a181223d6c7b780a11e8d03760468f011ee63d2c050c16d1125025e0318093011a020c048808f208a3fdc78b904f1f7e4134810821901b200e4084845507f64c22022c097070e011204dc3830bca178c8234045808a026c44b80dd012e0d1404889d1139e23e4050894f051e2244472864b0e4e1aac1c282830ed6177a050c0450136225c47c827d04ea0282473c7270d45239606e89cf008a0d144e880cd0196024434289d50caa0e0e47290708137037404b8045068a0334065809101360e0c193831913a2273c4a7868513aa23e414786551d0641c413d88e58bce412a04dc09b008a025c1c380dd08460c7447c89cf068a2744048827305021664448409b808a025c1c380dd08460c7447c834513a2192c4e785d90d8e51444db898b08d2026c2ccc28f129d026e04980911cf609ec04d4423870e273c1a289d1019a032c061808d00520064048808f0d0a0cb44ea82510c9e53841258655123e253c16783ab081a238409f89a1136e04ac0ca8f6881bb025c8d68044812f011404b80dd064216cca7080cb01860cb413f93bc81bb025c022834501960234048802b04e20a1421183210f1209fc2cc80dd112223cc15788e511ce246c47448f39caa179c72548919cf2179c72f45998f1202444a5893712b62724479828f076239d2211c0450c9e025c1a280cd019602340488e8729c2092c18e86c1059e1a1438283c90e390a462cc932281bb37742f38dd2812f1e2404b40a1811a02446f380a11ba20aac6eb40a1855a0abc7274097808a0d14049808d0106024404783210846244c448893d13a225749ae894f122e0ec47148e751bb23a647428e0f05220a3c14980dd093a0fec0ee81090142030489a84692282025c0cc491b922e0ec42f38e62922701142118912922f02440478e791d5e38b2489c725132e43a43718345019a032c061891304ea462c342864b24ea1aaa489c0cb005a0064015828704e2107c9e148f1811a02446f248bf85061762246c48d20cd225e04680911195011621180448f13032c19083c88e77006406180808847030c00c819101010a561558eca81bf3b142e48ece813f0e044ae409b8126024483585e72091011604d8045013e0e1c4e7409f8136027c307838712dd027e1c389c68137011414a80cb005609c40498091013e037c72f8e69013639c424e83fb0bc60b8433189c31392214492c91611396186421940df8052179c4e189cf126e037c281816512d6024c048861913960e5447788bf139205249838e0a81bf179c4e18093005a0064048896b0846113430c8e771d423aa416e849d07f6189c9ba409f8126020c016802900320244047809f0bce270c4e780df134e14cc4b584232402113430c8e771d4232747158e1113960b7410d849d0d3607741c889812249037e2f38937019600ac13880290a0605944b5844d08a218644e58395071a23bc45f8917139205241978e1712fe1a6ca40409f819600ac138809f26ba382204fc0cb005609c40498e6907f612740468dd3011e388c0488e5f00d20334041810903ba225c73687191cc60b7c1cd809f0a061cec2c9854303361e248a08807018211c406e80df0c4a398494c8e6a8e7716742cf8e6b1c6a037c0d68df4813f024472f808f1c46398c1cd81dd02121cec0168019013e15844b2473b812639a41fd849d011e388c016801903361cec3c14897811e388c0ee80931cd20fec24e802d003214242a5857f103e1cee8b08431013f11342108e648137397c3138e70808b0a5444b809f0f9a23c404d89c713aa186444b89d1138e1ba42f080cd0196030c048808f105a2574022834f04da0e1430288c70d920de47d69265137e084c0f88e371c3e38ec1e08e34808b253c0348093011a020c048808f127a0cbc9ae83b11bb23a647148e0f1cea12741fd8109052610cc3f8873b008a010c4bf482d87020c8204dca8b21d21f340148387072a48042f0809301060244047809b04f209fc489882d1c4a39ec73a89611cbe39340ef849d042e0b8c892482d81260234047891b1bb23a647148e0f1cc639441fd810905ba086c021882c9237024c047839b1c4638bc701849d07f60d4c499893b0c3245ea489c949129a186449f409b805248042f080690126020c04789811226026c7428e8b1c4e383416f81df073612741fd9163114224848b081490871026e2f089811226246c4b6893f124e254434783b10136167474d491b805a0064228809b0b3a108c64e409b819a030c046808f0426137c74d8de11c62390c0ef81ad0135244e03480c30126020c048808f1c4a39ec73a8e73093a0fec0ef82d922c6458421984511cfa240e2ce90cc91e31f34478838d1226246c30c890291e3271c4e8891f0712275430c85e112ba0df4047894f00d2024c0468083012224f49ae83b11bb23a647148e0f1cea12741fd8109051e0a4c21988f90fe2091c39d80431ca1027e04f88f115170e0c1904981811a26046eb8a8b01d645646f0498181ba037c06d8e8d22b238e24b0c0c3011a02446ea80df01b639f471b85a524e5) (ReplayFast.packedGroup 6 0x5fc911415d91ce3b0c0ae8177022a058c76081df1d9a0f7445388e9818e0f22473c1d51d8205fca1448e5804e3b42471c0210d121a2c76a8ecb05da2182470c5e907ea129421c48db8756028c0e948d38aca32e2467c51d0a2a1b32291c5230a4e446a45dc0e122e922d645a82af05563b9245acee1055a3eea457c52b0d9922961d6870c913b22744528a4d02522922452c125024e2b1244ec9ef13ae04ac4f54897890e3e62448c8911f4a122c76a48918922120c769486585b246ea076c0e501da133a426c16d02a11e5e2c487868ee31dc43cb48439b8e36f42f48d98905301643ebc6d12a411f0602e813e899f120c26747af812e0b3a362c6c50bca179c6df46c59b36178c6cb459ba80a114422e8d5a8a670b8498744dd8dca1994a4d448da41e1b32212c9e5154204a452f442388aa0f3a1f6c38704e10dee2ce80fd031e227215ac0f928d10a4e2b68ba4851b31f42b08c868517114c2258ea684a33bc420e41fd802e258c2b6895e8273191439688ef0cce53bc93786a10aea16742cd41378ade15c465440cf8ca612f4a6d40838b6619b437480830bfd01169de8271050d00860228021026e0ea409988b4808b024c04780cf024203749a8825103fa0114a4381390ada263a128c9470ada250a0fec90d0ada241a067c0cf03fa238c4ca856912ed07f601081ff026d033e046808f03f900860678020848f42c487e90ac847b22ec46d4021811a023c01081fd839604da09cc943290e25e209bc8fb11a5025e00c802b012d04c62b186e6819f033c06ec97b1322158c4bb40cf8186033c047809322461562067c8fd0b3e00a40618213074a4fdc1bd832080430084046802d005200640158139026204f204bc31d04a9011604b892b012e011406180cf00320e44066802d088214cc109808d011e072c0148828819f033401680450882025c049808f26a22a72050c08d01221c0c38282ce81370abc1568f80812f0114066802d012e14bc2204097931615b44d04083819a00b433691b708810116041837d010601141c6894e808b020c1908045071a2572022c09b019600ac138808326ba011406183cb079202841c6893d07620e2c46380cf012e179c7e5814902da26ac80492650425033e041824d09b90286041809b071a273a04dc083071a17840418045011a02444a7837d127a026c30180a1064223e43c4895d076203744e8828f019e3c7206ec09301223f9a067c03901b2024c048906725524192050c08d0122091c13c82c6813f1b1436485fe81370114041837d127a253c2f083410196024c046809101360aa44be83a7048e09444ae83c9058e0b3c4e383b1063a19244ea89d113161864050809f05261232050c9c7011a3c3c21285c91e4d027e06c803929a21d443c9823d20624aa4819409ba6ba24f44a780630196030c049808d0122023c19088f90f1225741d8866d13aa0cb41808ffd20b641cc79190751f920a34145849d07f6036401c80ce8107011405080dd013e0114050813701060c7432681fd112e1c144e386a30cda108c4e74083826e0374041826d0cda180a041c045014223e409b86870122273c3d785c7068a020c1f689d105fa253c147809b056a1a6c1e7845508ba41b23d7c045014213764e384238c1e25ba1f6c045014223e413c8082879f00e431194d1076721043ac42b58b62023404882b51e3e1ebc2f188428107011405089cf068a27442d881370c960f2c06e891f01860234048894f051e239c329862d0dda1c9c424884d0d5643e43eb9231075e0ed41d9871f01060f348c682b11dfe0e14933408381260234041809120be417478d8455112104de1e580dd008a028403980cd0196030c04889d5026e23e41968301079e273c30589c7068a274434286550b32418a1e7c01900561bc4136918b291504de02280a113aa0f2c06e8137138e182c4e7826d287a1b1ca289444826f193c12588971382108a06ec045014204dc4ae886513aa247c49e80cb129e0f241d880dd07da0bf41e883cf19e21f821f6c3b1123e0cbc04783ed079e3ff21f6c08d01220c0447c82c7046645c40d787c081bb0114050813712ba24f44a783b101960f2443289d501ba059c48f80cd0186023447088a5115e0c0434788f907da3ca41d5934f09b922be046809120b6248c791937f07d9229606580c3065a0eac9a78cca90cb0114050813712ba21944a7893d063a23e4452828f11de2742452c2fd0e99224e147874c879f0ec448f808d005200640d489a1027e04ac9a683cf2209219602280a110ca04dc38587050d561c2c48f893d12ba032c049808d00520064048808f129e0f241d88893058e0eac11988e122e206544db8559134204fc929812b269a3dca449c3b1123e024c00c809111f223c4119921f249627443de828f22de42b2432c045014204dc4ae893d123e032c00c802b03fa23e44a783c9076223c4119825524960d143de89d122de51220fec08d01224d9a09bc0dd008a02840fe937081bb0114050882d072d02860148387072a480406e83910196030c00c83c910ca04dc10588af01260234041808f01423b047b28f5f1ec63d5c06c803905be076422a849d237521960148395011a006404788649123127406c8b8a81bb0e5404680290032023c06e886590ca04f40e54865872200b400c80c30426024c04791590b3e)) (q (ReplayFast.packedGroup 6 0x3b1c76481fb1d8a451c87588f0887b10f48d14a498112086c80249eb85a60bac1768ec71d9a086c1a989e584c61de47e149d78d1a3e3a4e1cedb094a129c76889818a323b5a4b6c1d703b2148e75f837386e23b32115c0890bf63b440348ed901ae032406380c30456372407c80f5132a3b547618ecb092e1a3c16a82ab223e076c4b68ed68457086411985fb1da23b642f080d7019200f422a807b25521d3c3a88ed322fa08ac3c98ecb05564c0411f86252746037a115c0ff1daa08ac24b849b1da217ec76d422b81f63b0c07f8ed501ae00f42f080891ac608ac7688dcb0a060dcc16f82e11d9a3b6c2f985f90a463afc467c509109b1c6476b452386e2059408b941e86e7018c442882b1d7e07540ec8ec11d9a0dc497e422b81f63b0c07f8ed501ae032401e8063011217ec76d8ed905c21174442882b129e3afc0ed89c30bc208cc3a78757227620841158ec70bf63b6c76c845d0d12188495680de8457086416e825c845344b403d40f781ee372401e80fb1d8603fc76a80d7018e075c0b689d71d8e08a424a84970a463b4c768827129460d3c2818077225e2132114c0d701ee372407f8ed501f63b0c4eb8ec702da075c01e80890192031c6b1822b1da208a4138834f00ee22143a782df0ee63b340a8836d06e6140c9e7422b81f63b0c07b8dc902da075c044806301fe3b5406b84531bda1424a608ed70e9e1d4c415898105c22754766422981ae03dc6e480ff1daa03ec76189d71d8e08a411580330192358c46784488a47358c24a849709323b4c7688ed70a46528a4ebc08902da075c16e88851fd6126424d8ecd1dae275638c8eda939f059c0b689cba4023afa4a8c2d5055647ec8d745778a0614244a8417583ca07840ed8ebf1d823b0c0ba85771b9127263f78361216642ac76885e1086e271e22a8ed8938714a476b49bf89363b520cbc19705e6358c72989690c9226fc87383c8937f12dc6b1836d06e61b342fa8519279d26de13a8ec49357189415349a785063b124d0c00f04b9265603580f701a92646229859d1da9263e0d4819e9317076416c882a9303022416f916292fb02d405e8497092a126424d8ed11da63b5c76d80932946517448b8eca92f70b5c16e8ecb23ba3b224bcd1c5260925de0378d63235601dc7628037043e00fc01a91c51d9d25be1b38ebe929b01ac07a818d2412167c76794a512de52447688ed507ea125c2258ed90042253425d80d505a60bd417c8ec922be3b1a4b7c519072214fa4b6c1d703aa3afc760817d0a36529a4b5c17d233d258e2288ed892c3085c16b849701d612ec25a8ed71da6022c4b08ec303b6219480249618116125c03488fd12c21fdc8b0912922c6096c0f281e1069e3afc0ba8ec092c30fec21988658bce3b622bbc8fd00d23b2c075803d00f61d3c3f7913b0aee3b1c16b82171266096c76d834f097612d476b8ed3267e524c0f281e10a063afc97e8ec08aef23f476580eb007a01ec3ac880d0e9e1fbc24985770bc223ec76d84bb096a3b5c769808b2926140c2848ebf02f253fca5383711d823b340ef88648aef124c07591c31da612d476d868d0aee13424afc0f5263a372447e895d807a253a4adc03d255125460b28ebe924f128c4938ed6929f039403d494da4123b3c1fa8edb11e61a2476582811285252e1428eca929303ac34784d0928f23cc76c48fd88a6112c6e492091d9d23c615583088aef114c2528855238610dc4788ed30aee23f476b49438bc63b3c06f844d25fe4c4c310493f8bc60fec313886f23b6200c28491611d7e4bfc22684551d9e37240be876a927b019c3b79125100e004c238493b8112474249cd2f71d9107ee49981fa926f004c013493381d60b942298908925752d47674927893a125c7698ed5012647c2490c2150436508c76442a38d16179416b891f0112002c76490ed04ba0bcc15487a305461f74312865c923f0b5c0339125223e085410d82a90e6e3b22206c4b100e21a2c2f282d7261a3b248a387a30fba1974312916883f70a0c6e441778d16179405e82d71daa23cc76880710962101486481fb1d9a05dc9868ec9228e1e8c3ee865d0c4a11ea0fdc1e703be3b5c2a88ec082ef3b544798ed1080a12c403880211ac607ec76081d503ba07847618ebf1dae14a42a694a302ee057c0b1801b283616ec20641fb8aa23b5c0f281db1d7e3b0c08a819f018e00840fd821c8ecb3b542f082d71236008403982fd0eca125c24d84991da23b6c76b8071122e3b0c08090d31d9a4d7c75f852921b1246e000800b1271245e2f084b700e217ec7638ed905ae008434192a501aa3b5407a8dc908ba2434489d4e91da5243604584950ec923f624b890d10a2458421983f300260fd447e8ece921b0b6c34684970cc123f616d868d092e52ec9e385510c4a3b040ef81dd1d9a3afc47e8ec70bd21974924825c91fb0dc40ae48f1801a0b6c34680eb092e01a43b791bf101a23c2479c5e308a21a34075849711fa10cc8b088f291fb1a340758451092e23f4479c80b11e523f600980070d1a0b6c07588fd06120aa42f18451092e1d4c8bc807b04ba372476382771d8a0aac764841b0c4a34f43ff880911e523f62f182db0d1a125c3d987ff0cc123ee76582db01d6114c4848ec704ea3b2c229868d092e03ac762803d00f61d6440688f3a3d623c62b484d091cf) (ReplayFast.packedGroup 6 0x3b0404380b303be08ac76380670fe21db4411893f1dae17f46e8c5e51db117f605993ab0c4a17f249fc7f1006249ac768893f02fe058a49fc22b1d8e17a408a8ec1010e02cc0ef92ec8fe3045c08a84a7094a128476b8ed11da643cca5147ab8dd21eaa2fec1151d82077c1158ec700ce02cc01785fc8f57178476d81151d82077c1158ec700ce046408b80b3005e358c36685bb0bfb0a9c764821b073617f414c86271da624ec39fc031092611ea2fec0870166040c3d5916722821d9c0cd84a50942150c76890ef1da508ae1b3822a8beb129414a8dc908a61cfc2f18ed88457046408b802f1ac609c41158ed106e317d42fe86cc8457358c08c8117005e09c42f98edb0bc2045476080b3085208ac13e8dc90fe20dc40f08ed7096612b47698ed512b623ea3f8c4a5005e039476a84a9095a3b4c76b8ed907f6152c22a8433127e1fc47648801138f26ac23843719ac617cc13e8dc91db612942f0808706e108ae6b18119022e00bc13885f31db6008c01480d50456372414a80f91da908ae014802301aa035c6b18119022e00bc13885f31db612942f081151d82021c059822b06e3271c39f422b8052008c06a81d51d864c748a688fa81670b4c11583711db600bc0598dd10cee09c270fced5263a03e47618dc902da115403e4dd1816609e476582d91ba1256e768827104e617849c88ec51b92256c76c437186e202ca1bbc023005203e48fa422b816608ac76d837185b6365a16fc37102a508ae05982d3020600bc11584af097212ec25a8ed51da23b5c7698e1f04e20d3c4b182df1d7e14249148371a1be524a16fc02f01660b4c70f82711ac604641bb83711d9a51b416f4e1f8d0208ae05982d3004600a401780d5054e3b2416a8ecb1c3e08ac4db4e1f86521a122f9c5f32885148628192ad1da102ce76382d71d9600a41698e1f132a37241718ecd0046220476180d512f63b5416e8ec905ca3b6c05f80b3006200bc6b182a70e6e18d418f83c9067a3e8438c85210cee3b5c08c89471d7e51d47684e1f9d8e0b9476d82dd1d920b4c017867d054d25ee1728edb095e25ea290c7150c6a1b32231c4990aea358c10e836323023b040b1811709e6140c28f85211da21b3422984631da6152ca4987f51c2f20742bf4463a30200c41b18163043a118c765894d1db60b945c5c2791d8d253625a86332681118e16d82d51db6118c76445bf83ce05741b18ecc8a4b1794172825d0f461f744a640258b7e194c019802f1ac6009475f81650a4a10fc377911b275d00962f0802504ce3b1a012cb8b01ca0854015802505ca385c044808b1d923b4c174822109623b144ca80d51b9203ec761825d02da44ec3a791aa9c2f0b9424d80e5042a44925c5c02b004a07940eb81e31dae3b0c76684b71101279617285090bd227923ecc49b094a128476a8ed11da6024c43042e79d86075c1a780d701863b2c039816d02020d8476682e7079a0efc3ec875304ea2e2a708c16d03ae040c001930b131e07ca16fc2df1d91383e0f1806501ca1d3c004882b05c60b646cb8ec69c1b17842fd88551da11fb601e87eb84e63b1219bc2d701be3b0c07384b903ae019c2bc85e108864ba497d83f307fa3b4c76b8ecf267e121c3f583371db115e616b80e703ae085c12e879b0f3e44a43f6881d1c1a3b5c24c8d1b0b2e24ec0458ec91da618dc86c90ef0a06150c2bc4e0d89721464a7488c508823b4c76783f3292e3b62705c2ef2305380e04482ab223d37b676c8de7080a0ff476794911daa224422b81911421379e25b922c9bcb44a444a4de388ba3b626e9c01f0101039607280e91ba5378615b8ec89bb33b4c6ebc637054d375607380e31ba73b0c06f8dc892c30b6c4b04dd186c23b326e6c51f0a79372e25284a709423b44489c9131dad36fe28484369b3709f46e44d9784f23b2a643cdc91d9a0f3416c80e104ea3b1401e91af05520aac7648227216642ac1508ed10bc218dc9548ed2971746ac76249618d160c2a206c0710042035498682d305ee0bb47648ec71d96086c5c5825d0f461f7491e8627081a3b4a4a6c2e5092619824a3c4b9089103de1708edb05aa3b2c11580f681a3115405f80b305a601bc01083fb128e1784855827101a23b240178ec505aa00f4765807b0e9e1fbc218850302ca3afc28480f721a63b5a4a3c0b3255200f44db42e785b20b9c7658edb01fe12bc8eb44c7898e15c40fa494382ce05340eb818f1d85210607d92548f2712e434243f59d9e0fd44a1429584f6251c76540df84fa3b6407a8ec71082063490487931da2321c86893311d92007c01b8ec501be086c14a47939d8e3b642f392091d9e11341fa894d1dae128c21987f72252451c764884105060a1476289611d950a567f885e1228e1e6c3c9823f050a0a52420d2091db6366c7678ed91d8e17940c68dbf1d8a037c6cb8ff508ae1e8c76a88410b4a538c30f4dbf831a03d49984d9b9db21a2c4a54d979d8a037ca4f4d3da46e0542678c45b1973110c1fe8ece990f12e407a806b012223224b0c2f5012203d403594d51daa258406a4b8b8042179c2f28ed1241a3b6a545c39b033510f676d868d093603ac2f082d301a6140c21e8ebf00ca078c1318ec705e23b249a488230cc1098e0f1806506a624048b1917322f2003c13149018012002c48041fb8d1a03ac16982f705e6))) (q (q (ReplayFast.packedGroup 6 0x3b3406f8ec3079a37543d382771d89055e6ea817d022a3b0404381df1dae129c0ab8dc91ba237540f041eb9baa17a40f0c931134d055e0be8067022a3b0404380b322c645843b6912902ae3b442f480272296004c002834f0872217c281816702c5055e0ae80d302ae147c92241578062055c22041df8062077c24d84a51daa3b4429490be83bf37540be81151d82021c059815d01a600c40ef8ed10bd207aa0efc529088105f60ae80d3018e045476080b3004600a405880bd03c207540ef8ed71d863b3486980df11020bdc76d8dc91d963b1c0bb8ed1121224cc4c894191da905de2068ed882bb008c014822b1d8e057406a817d1db60c5c769846d1d8603f44208ecb03de05dc76c41ef8052008c0ae80d508da3b0c98e817d1db62104765868d0936035c0f78ecd04563b1c08a8ec1010e0c2c48f446d862e3b4c0be8edb045611b43f8873f0a9316eca6c446d822a3b040ea830b02fa3b6c014802302ba035406b822b1d8e019c04380b3005e1522185c30b1da20c5c76985e10a3e528a185c3171da605f476d80290046057406a80d704563b1c03381151d82021c08c80b3006217a4252846d1d8607543b6830b1046222c3128662862f05f476d80290046057406a80d704563b1c03381151d82021c059802f09420c5c76885e908da3b0c0ea85498eda24ec4118ec91356198a236c0d701be4c74210c8fd1212372218bc17d1db612840ae81ef1d9a08ac7638119022e02cc0188d63062e11242f086e90d9a16ec76c88e30cc221448bc892104b90c5e0be8edb094200a4011815d01aa035c1158ec700ce04547608087022e02cc28190f31dae07842a58e1701810c2e04381eba2960d3c473417d8052008c0ae80d501ae07bc766822b1d8e019c08a8ec1010e046408b80b3006200bc6b187150e321b3476b81e102fa3b4c24f933f0a9603043b6876f0f66207489488070afe140c0f582a71d9224ec8ce85e1069e1a141e4868707960c5c1858eca83d718942dd8471128e0fec768417d8c66222a0aec22b1d8e07ac0ae8ec90436124c08a8ec1010e02cc0be8ed1096e12e476b8edb03c23744892417d88423b541158ec703d60574764849300ce045476080870166040c0be8edb097612d476b8ed303c2152c1fd80c10ede450440381990ae211b20bec21b0926045476080b30036009c2f487a312761fe40f0817d1dae0fec2598ed2884307ac0ae8ec9092603240f78ecd04563b1c08a8ec1016600a42559247095a3b4476d8ed70bd2078449d41eb83de3b341158115023203942fe8ed5095a12a42ae81eb1b92038c0708ecb1d860f848ab41eb9d82039476a84a91da612b476b854b09563b6c06f81cb0c06037c7618ec701ca3b542558ed10bd22abc0f58191146905760f78ecd08420d8c0ae4421892608ac7638067022a3b0404380b300361db48b1876f22524584403852b1db6108425884a91da23b542f4893702fb032442a8dc902fa0202210c1151d82021c059849304563b1c033876f100e14ac01782a71da63b6c24980870166019c3b7880722c645843b688230c4a26f4210854b1dae12dc2568ed11daa17a41fd865d086613142374421892600c400d847107ee1084767452b892600bc25c84bb096a3b4476b8ed30a960fec4e341ef84563b1c03381151d82021c0598103005e077c0f785fd0f7245042958493097212ec25a876f1da23b5c76988070a9632541fd839b0f5611c2295c7b9228207bc2fe81151d82077c1158ec7010e046408b80b3005e358c29585e124fe3b4431a8ec9054e152431286371dae3b4c251854b127918d60ef80b3020600c410d839b1276451c0cd849d0f36150c76991670902189414c4549854e18d448e452b8f7245040f785fd022a3b040ef822b1d8e046408b8103006200bc429852b0a923b4c4a682a721ae3b242a18a8a8a9300c40f7852b0bfa045476081df04563b1c08b811910a61ee48a08103005e1c4c1538ec9073615240cd471380ce358c31287130d9a18d449f452b83de17f408a8ec1010e02cc0ef822b1d8e019c01881170232214c3b788070f724504081802f1ac63b5c6eb8ed30a9632541cd8ec9054e18d431286cd08e20fec768852b128d375e760888b129b019c3128637127f37cc76448539ac6214c76b84a3093e3b4476988af928e253445748539ac620147688853093a3b4a429c93f0cce4f1a402c529128d1ee60f785fd022a3b040ef822b1d8e019c0438119022e02cc0188d630182214c76b87b9092e12547688ed30a5249fca5147b98062045c08c81ef022a3b040ef8087016608ac76380670bfa03040148023092603544298ed70f721e7c0178d631daa4c748f98ec31d960f341858687100a3b4424e8ed3127e17848a38dd71d9124fe3428633123b1c4c36648059ac62012429cd6309463b44402d27f1fe117f6011802901ae039406a84af1da907be08a8ec103be08ac76380b30206008c014802f1db617f406b80e501aa3b5425584ad09523b4476b8ed30bd2152c0f78853100a4eac43787ab8c4a0a9c76441ef81ca3b542568ed709523b4c2a580b5228220740cc857b035216540f7891d1d8517f676d81151d82077c1158ec700ce021c05987ab0fe203048b1881d22c217f4281893f1da217a4a128438927f140c08a8ec10a523b5c43585430a96432476945fd822a) (ReplayFast.packedGroup 6 0x3b5c4348ed2813f053c76881151d7e040c0118029005e027c06080d701ca375476a8ecb05d6475c70591f304e212a476d8ed7069e3b4c76c85e310d1030604f817d022a3afc0ee8087029e3b4405980c11db609f476c8dc90bc646ca060c087022a3afc0ee80b300ca064c04f817d018243743b687a1029e3b44081802f05f209c41a7833d22e648a408f85031dae13dc25d85930e32167c7668ec3077e09e41e68eca82fb053c76881151d7e008c014802f0926129425184971db63b5c76a82f928c247cc13880d501f20b9c6e4409f832604540a7809f077a3b540c9817d05ee09dc08a8ebf03ba021c0a78ed100ca02cc0118029095e3b6406a8e1f0e9e20ac236c4a310990ef60c9817d05ee09dc2f081151d7e0774043814f1da2019405984970bea1dbc76d87f91db21144185cdbf109909de0a781150bfa027a0bec17d1db1083e0a78ed1022a3afc04381dd020602cc8b985091dae45240b380650eda1e843b38781249e0e6c8ef81a9077a0f2c1078ec282fb064c0a78ed1022a3afc0118029013e0be42fe817d0926125c06a8ed5263a387c07f80f91d861d3c7658dc90ee646a40b6834f190d05f608a814f0326027c17c85fd0bc2045475f81dd010e053c76880b304fa46cc6e4409fa89a027c2ff86c7023d053e08a8ebf00ca02cc6b182770bc2053c0be8ec70bf63b6c76c830b1d82021c0ee846d0eda208c13c8ecb0d161982236c27702fa3b1c13580230052035c07280d509563b52185c11b023a0dc20bec1151d7e00c40be81e51bce3b5a0bec1151d7e05f41a98ecd016609dc2f0814f06ee0d3c185925f1d950c2e08a8ebf02fa0d4c766830b1b9209dc2f080b3020600c46ea85f1097217dc1ee8ec302da443c86e846c8bef09dc059814f0bc2045475f817d06a63b341bb921a8be337540a781151d7e05f41a98ecd1db60a8c76c437785da0bcc7658ec91baa24ea185c17d022a3afc39f871304ee053c08a8ebf01be3b0c0eb830b06ee3b5407285e11ac60a141418ecb1d8a3b6449882a3010e3b6c76085f70be243fa185c5e105da09ac1798ecb1d8e3b246ea8a48829f053c6e4817d022a3afc18586630e7f3b341a9871384fa3b1a331c14f1b92124c01880230052198c06a82fb13863b6c85f89be8cc703e46f68ed509323b5a185c14f1b92037c76182770bc2045475f801b02ce0204142827d050603e46e58ecb1d8e3b1476a85791db5053e0be834f022a3afc017814f02da372c7618edb14523b1c1a9830b1d9919761ee83c8829f02d405e849304ee178408a8ebf0166040c01884410a06053c86e910f1d8e17ec6e58eda8c6b0d4c2aec7191d9911b60a785030881112608a8ebf004600a42244277806209dc2214449a49a03fc76691d706a63b1a18bc03f01da344c769430b87ba206a14cc0b321563b2404491ba84ef05f41a781151d7e02cc0818031003600bc06980c9092612dc25884ab04e23b5c7698ed51d8e079404580e506a63b3413b87f302ce111404088a71b9205b476142778062140c222417d822a3afc0598103006205f424984b7096212ac76b8ed31daa079404580e522e6140c222817d096e3b5c08a8ebf092607942558ed501ca02cc2588ed3011601943b6882309723b6c2f08ed90d1219820bec1151d7e02cc018801b0882110c28185e104ee3b540be8dc901be0ddc07c8ec30102075c13581671a7a3b1a0bec17d1d9609dc76a8031088213cc2818443022a3afc08185191dae07940a990dd053205b4761931d23790a666ea85e1022a3afc0598d63221e3b1c1b885fb02363b6c76084a7138905f613b8ed500621104011802902fa03fc70589c284ef00c4220898101ca00c422185e1088213cc28181151d7e02cc0818d6303ca12648b9808712023b04763811b06e108aea44800504b507be0bb8eda83c3246c8a5417d822a3afc081803102fa0bac17682e91d8e3b3476484410886140c2f08be503bf1de444a417d822a3afc0598103004600a406a8861132a035c07d8ed51b923b0c0b681d7029a452486e80010eaa378c03c415d81f63b0c0b6913082af1e0c8bc821b02330d4c12d41158166040c0188d63022a045c08c8ec1010e05740be81571db60bbc17d82f505f23b2c7668ec91d8e37541cd806703c2077c76888051dae22bc7698c95093e44e20efc15d02ae3b6c17c8ec703be0bd4764821b0166219412e41df82ba055c76d82f91d8e019c08a8ec105f63b3417a8ec90736086c1778ecb1baa05f406980870166040c018879b22f2459c3c091630532066c24e862503bd07860ae81571db60be476382f51d92086c1778ecb1baa0bec76680d3022a3b0408c81170166358c2f0927f1da218d43ce825c82af05740ab8ecb05d20bac7648ec703c21e6c0f785e1228d07be0f0879b02ba055c76582eb1d8e0ba4764821b11ca05740ab8ecb022a0bb408b865301a600c422490f32565078608a8ec102ba055c76582ed1d9a0ba4764839b05d63b1c10d817d01a602cc081803122ce1e0414c819b0c4a189c0efc54309023b4a0abc1df1da2055c763815d01a600c4135851f0891077e0ab8ec703be372403181151d82057417b8ecd05e23b246ea817d018e021c0598103094a1db46fa87bb035207841e583cd24c63b0a0f0cdd512c23b620efc1151d8205740ab8ec705ee3b341788ec90736)) (q (ReplayFast.packedGroup 6 0x53c76881151d7e046c7638353023b047414a8edb077a2194059811b22963b1a14ac11b1d8e053c76880b30bd2452c13bc14f1da2046c76385e90ca6030476b809f1d8200c4044808b13063b2476984b30aa2120431c902a823b046c76380c11dae027c760814f1da200c4069811d0112022c7648ed305ea15442408edb0c7217a48158982823b046c76381151d7e0194059916322f2047476d82f5233a3b2208ec14f1da202cc2f482608237030476b811b05e23b2417c8edb011202cc1758ecb1baa045475f806505ee3b340f1876f100e077c415878b0eda1e848b1877701a6040c08e8ec3079a09dc42c8d9a84ef078c28185930b2a07e40a483be83bf027c760814f1da2150c2a8886f1da5047608d82f11d92022405982eb1d96375408a8ebf00ca0bdc76681e30ede201c17c8edb01a6030476b809f1d82053c768811d0a06167c21585931da6150c437411d82360bac7658dd5022a3afc17b8ecd03c60bc4764808905f2034c06380c11dae027c76080b302061fcc0b391230b3e067410988b70b25046e0608ed7013e3b0408e811b022a3afc0598103005e358c0cd827703be3b6c2f983bd04e20d3c8b981e30ab9077e0ef82951b92053c768827911f509de0ef80c11dae066c04f8ec1029e3b4408a8ebf0166140c13b814706ee3b6c14a8dc902da3b0c2cf842b1da6022c2fa4377822a3afc13b814703be12f40608ed70336027c760811d0236053c76880650166008c014802f1ac617cc1de84bb04e220ac06a874f0e321bb4a278ec504f209f44af810084ef077c0608ed70336027c760811d0236045475f80b3020600bc6b182771b92037c76181d7052a3b6c2f983bd04e20d3c8a44295829e0a547684277829e3b4408a8ebf0a06077c0608ed70336027c76080b3020600bc1bb827703ae078c7618ecd0b3e10ac76987191db6053c76881df01823b5c0cd802f1db20d84479895b1d9510ae25992f486ef030476b809f1d8200c40458ed309660a662a8847884ef01948a4876f234e0d3c3fc800704e2178442a41df81823b5c0cd809f1d82053c76881151d7e0194059802300523b5495284ad1d8603540eb80f91b9205b40ef85030b3a164c2a88ed3011620ac3a78e1f1db1077e0608ed7013e3b040a78ed1022a3afc05981030fe61da4045844f1da63b3c2a890c08337008c01480d701ca03542568ed482fb4bdc3958f868183066c0a78ed10206045475f92290efa1fe40608ec703ca1424059827902fa3b2c2188dd5001a45ca0cdc0c11d8e045475f81e5029e3b4428480b3069e09e47658dd504fa09d40be8dc91d8a00f403d8759053246ec3fc85e112b105f613e8ed908aa3722060c19b1d96053c76883771db617a40ef81151d7e05f4060834f04ed077e0a78ed1022a3afc08182e905da3b24766835303be48a21bbc19b1d96045475f81e5029e3b4428480b302060bbc2fe83bd22e60ddc1a783531d864ccc76643bd805e02240458dd91d910dde0cd8ecb05de17f408a8ebf03ca053c76885090166040c3f9816d050a3722107c637299907ae2f4811e833737540bec1151d7e07940a78ed10a1202cc0abc865023f4ac4a328438813f055c08f8edb013e3b1c08a8ebf03ba021c0a78ed10166040c011802905de17f40be80d5132a03ec07f8dc91d863b540b684971022452431a8ed682fb047c76d81151d7e0774043814f1da201940598493096a12ec257876f1da63b5c76a87f902f9055e08f8edb022a3afc0ee8087029e3b4403280b31d9637540cd876f0ff2055c25a84bb095e3b4c76b8ed502fb0fec28489630861055e7658dd5022a3afc0ee80b3010e01940cd876f104a027c763817d06a63b341a78157023e3b6c38c8ed7029e3b4408a8ebf0a12047c76d81dd0062358c387857f0a86152c76984810c620f241eb870c8337045475f809f1d8e05f41a98ecd023e3b6c0a7846d1da105f67658157013e3b1c0a78ed1022a3afc011802902fa124c24b892701aa4c746e488571d8505f6765817d1d9a375408f8edb022a3afc0ee8087029e3b440598103119e45ca0bec1571baa047c76d809f1d8e045475f81dd010e053c7688065016600bc0be87670eda21b410788010f42140c2848ec91dae14ac15386250c6e3b4c1fd84710a86164c2cf83bf079a3b0a0bec14f1da2045475f80230052124c24b80d51daa03e498e8dc926be3b0a0abcdd5023e3b6c04f8ec7022a3afc0ee814f1da202cc081803101a60bec17a8ecd1d920d4c1cd8157041e066c24e85431da619fc240411f813e3b1c08a8ebf03ba053c76880b30bd2129408f81eb1d9637540be835306ee3b320f5c11f01a6053c768809f1d8e17a408a8ebf03ba040c17482ed1d923b3410d89eb07360d4c4f28503101e05f476b879b01ca1e0476a842b0335047e0a78ed1013e3b1c2f481151d7e047c0f58dd501823b2c13bc35324be3b320f5c14f1da2129404f8ec70bd2045475f81dd010e0194059876d0ede44a43fc817d04ee3b2c0f580271b92004c00284390292217a13bc1151d7e027c763814f1da212940ee80b3010e01943b691290bd209fc7fa8ec482fb053c76884a5022a3afc0ee80b3010e027c76385e92295047e0a78ed1094a027c76385e9022a3afc0ee808701660d3c8a580c1829e3b4408a8ebf0206008c01480d701ca035476a84ad0952) (q (ReplayFast.packedGroup 6 0xdc86d826f00490ade0288dc905d600844308ed508ba1a244a780ed0eae3b3c41086210b8e10720bdc17b171505f60288dc908aa00f42498023255201ec769874f09661fbc76b84371b7e25bc2bb417b81723b6c01080511b920b9406f91d901aa3b2408e914722761d3c0bd8ed1094a03920bdc0511b9233c40288dc900f600fc65c40df85ca00840288dc901a6124c06f80e51da2218476a86890a4a086c76482b7042e3b12072c4550e71037e028811f1b9102e601080511b9202d41778ed501aa039425c84b51da23b4c8e187f722524aa401e8ec504e63b1c8a38de080d70ff42028ecf1da6115c267405192960a0c76c817b1db6008403580511daa03e405c84ab01aa3b143898ed90d160b4c6ea80df1d86179410b825d21da45e415587b71d9221dc1798ecc82f73b64010806b00a23b5407c80b9095603546ea82fd01be3b0c01182f905ea0bec7638ec91d9a0f341418ec50f4a1e9c8ae834f06a605ec75f40b980a23b5407c8ed90042037c761806b1da202e40be8edb095e035417c82f505f63b1c7648ecd228e45e43db87b5134d05f676880511daa3b64345828307ea06443b540b981f23b64010806b0bce178c7638edb05f2460a028c7131db2008c0288ebf05ce02e47fc8ed081730b5c24b84510bce2524405916122f248fa028c2d71baa3b6406f8ec303ae0144768849708a2523a028c0df1d86075c16b80671db21a3c6ea805101721db43dd88771d9a0a8c1418edb066e3b1205cc4950932244a028c08b1da612c420280891d9202e406f8ec303ae0b5c6ea8ed9004201ac0118d6329d2436497490e10a0614542f080511202098c762834f1d9a15e40be42e781be3b0c011859712d63b5a14cc1db1d8505d617e8edb096a3b4c25d8ed712c60fec045821500d20394249802304ae087c1138ec51d920b5415581751c061db48b188f70d1e1eb48b09301086210cc31485770a0e1414284883d1d7e0e641b9417581a609dc0ba42959d961a3c6ea84b909623b6c7698295043e089c76293191d910a562588ed3096e3b5c25c8edb1baa008c13882771b36084622e821084ef07940f385228423018c04582db0926275c8dd8487006e0ff486d41fb918a378c28c8ecf294600fc7698ed904f23b2c34780ec804f009c4b6834f1d96375401183611d9a0f340fd836706d20d7475f89771c224d2a0fdcecd1d92023c760839b070a2282013c16d12dd004e89d87ef004e004c97f41df897a0b5c6ea85e1121a3b4c3b28ed8833716d42ee415381163b4a0a7c19f1d81047e0708ec3031e039476a80e11d8645646ea8ecb01c20fac761411d9b92038476180e51daa035c06991bc8237008c0af92010a0614a41a78ed710d60f042a181a71d81045603794951d921d3c3ff802101aa475c17c8ecb1db61a2c25085328207076c99f40b581fe382a058cec31b9205b4058855d016a02f403780c19fd63b1a058c0b301620bbc8f940b380423b62058cec31b923b2c04f849301aa02c4763871905ce372404f816d190e3b62058d35f0ab9027e17c82fb1d8e4d7c76640238062053c768809f1d82008c24984a3093a054c76b4023813e3b0408a8ebf0166040c011802901823b5c08e80b1023e3b6c1de84bb01aa046c76a931d22fe03e47618ecb1b9205b44dd411b8162030476b819b023a046c763814f1da2045475f80b303be3b0c0eb815683bf02c408f8edb077a030476b819b023a046c763814f1da2045475f80650166008c01480df28ba23f46e48ecb23a6077c3fb87f922521d64115814500f9077e0a78ed111fa047c76d80c11dae047425d809f1d8200c4a49815385323b4a08fc0b101823b5c011809f1d82054c765917f1daa053c768811b1d8e17a40cd811d022a3afc059811f03ae3b0c06f842082a7053c768811b1d8e17a40608ed70162066c08e81151d7e02cc0118029023e075c76180df254a37244998ed48163047408d8ec7029e3b4408a8ebf0166077c05882111db617a41318ecd05da0bcc7658ec903f6451c76a87a30ff24d144708ed321823b3a058c0d3023a046c76380c11dae053c76881151d7e040c05880e51baa3b54765844905de0ba40a98edb1d921dec2f48de48423047408d8ec7022a3afc059810305f60bd47668ec903c60d4c8f341df823a046c76380c11dae027c76081151d7e02cc08185511da6022c0ef82111db60bec76681e3239508460ef809f1d82030476b85511da6150c08e811b1d8e053c76881151d7e02cc2f4826323b63b3431382f31d91077e069811d01823b5c08a8ebf020602c40728dd51daa3b2c22482ef05d2054c76d8ec90eea20040ef411d82363b1c0608ed7029e3b44281811d01ca37540cd8ed51d96034c2ce844905de0ba42c98edb1d9217a444a91a103bd04760a78ed1022a3afc281811b1d8e030476b809f1d82040c0118029023a075c0f1814b1d863b3406f859f0e3237242158edb1da617a41fd8211254a3b5449988551d961fd48a683e121ba250ca0742118b3e031c0698593078a0674108411d82363b1c0a78ed1052a3b3408e82ed05e60bec7658ec91db6022410d93b0823b04741de82771db5047608d8ec7023a0d3c14a8ecd029e3b44432811b1d8e045475f8065016600bc49d91251d92085c39b92f71d8a0adc15483cb22423b2a08ec14f1da2046c08e8ec6852b) (ReplayFast.packedGroup 6 0xbd405c8eda82eb051c04f8ed5002e3b440288dc901ca4ab47674147823a005c76881471d7e07944c04147802e051628f8ed0823b027c76a806d002e3b44009806f1d8e0b5c0288dc91baa0474767803f08b246ec48d808b0bc24ba4769411d802e3b441fe81451d92024404f8ed5002e3b440388013023a110c98680d508823b3417a843c823b027c76a806d002e3b44009806f1d8e375425c84b11db63b4c346808b028e11142f0811d123e3b320a3c01300de3b1c16b8dd500a23724031806d002e3b442588ed301161dbc3ee809f1daa12e476d868d223e0aa406981451d92358c32f86250a2a14741164145813e3b5403680171da2004c0378ec705ae01446e48dd500c6022449d934922c61784411875301ca3b3c1fe92e91fe23b4c76d86270d1a197a072c03f08b2253a04fc06d002e3b44038801300de3b1c16b80511b92375403184ab013e3b6401080d505ea3b2404480e522c624ec3a985e12542431c76740e5813e005c768807109563b6401080d505f6039204fc09f1db1047e0eb8ec2823b01b4009806f1d8e0b5c0288dc91baa018c0119125229600141a7835310be09bc75f409f813e3b4c76d80171da212ac036801300de3b1c16b80511b923754031868b0bca103444f80e59d9a078c0f381d91d7e3b5c761923b0f9a433a04fc0171da24ba42f0806f002e3b440098edb013e3b340368ec705ae375486c850304c6147c75f409f802e3b44255817700db01b475f8493002e3b44038801300a237246e58edb01ca3b5c24c849f1daa3b4c8a892e9013e19c48c98ec281cb372c76d806d1d7e02f400b8ed10026375402888c50a323b3c0728ed50162245c99c40e580a2372405e80171da2004c0378ec7092a116476981df294501b600b8ed1004605fc28f815e802f008c07280bd002e01b4281928a822b0d3c0118167028a272a072c0511b92004c6ea806f1d8e0b5c43280e51db102ce0b380230a06051c059406d802e01b408e849d09463b4c08a8ed6823b004c0378ec705ae37540ab4115822a3b5425680511b92454408e899109b10476009806f1d8e0b5c0288dc91baa242476d8ed905ea179c76491470f4644ec3fc874f086a001ca444017822a3b54009806f1d8e0b5c0288dc91baa3afc08e85e1002e3b6c76c802108aa03948ad84a31da63b5c05885a1023e05d476690d307ba261a0bac35329a61e7c89d90dd0e9e2f940019488823f045476a85a10a0610ac1bd818f03a2448a00bc11d0bc201446e4801300de3b1c75f81151daa0b5c6ea8909094a07ac00b893b0a123b2476b859d095a433498687cc823b3afc009806f1d8e0b5c0288dc91baa018c08e8edb0bd212940f58983224a452c415800502924d8a08ecebf022a3b54009806f1d8e01446e48ed9095e179c22a89831156450c76b80b10b42136208ac01300de3b1c16b80511b923754229849710ca1ce2076c0631056458c8dd91d30e9e45e4002807d0292096a059c15f1d7d01be00982fd00a2372405982f91db603b476a806f11f63b42037c0b305f23b6c00980ed1daa0bdc76682f11d920b4c6ea80511b923b6422e811504d63b14974806e822b0224031803d0556086403d874f0eae45f43dd9301232e047418383b50cae20aa076c0b305e23b2417c8edb002637540288dc91db21a2c13a8ec522d6047431286270f6e3b4c3a994b525423b3a037c21f002601446e480b305e23b2417c8edb01a6032c03780231da6189c08a92a11d9e017c01a83fd08063b4432184550bc609ac64c40b380de03b476a91511da602cc08f8ed0816703b476a806f095602ca08fc0ed1daa01bc08f8ed7095a02ce05980d4823f03b476a806f1db2004c0288dc9004203542578edb0bc60b6c08d915a81db01bc00982fd00a2372476c802108ba035407682951da223cc76d8175097612d41388ed71da60d3c13b896f0a120b7ca4980030ff21d6406f40ed80a2372476c80131baa008c08f8ed10bf612dc258843f1db63b5c769826d04ce05940768210823f178424980511b921174009868f1baa23cc76d84bb096a19e476b8ed323861fdc8b087f90f76202c3ac894910fe01f42ca8ec302ce084c1e594ad061a3b24154841a823b0b54478411b8b7e03b60f28ebe8027004c76540df88a6253a009c0131db102e625e8459112203b41fb894f0caa1d3c3f4846e804b273c76140139716004c01085e50bce3b6c76882ef0595004e0288dc9004a01b403780711d7e047c7638ed108aa02e406f893506a63b3413f8ec5042e00f403d874f0fde44ec009825d1db602fc18540df804a01446e480711da211540378ec7023e037a05cc0511b9200940388ed108aa01bc763811f0172037e1a7827f1d8a097c01e82288173009405c807100de180c0288dc91da211540368ebf00461c6476b84a31b7e15dc0f287f5103a25cc2be40b980a237240378ec700e23b44036811f1d7e008c766946f05c6078c0728feb092e059c4e78ed51d860fac8ac402581723b6c01080511b9205ec0128ec70c060b9406f91d901aa3b2408e82ed0112451c766879f22f244ec40e874f02fa01f40b3811b1d7e078c1a98dcb03c105f60288dc908b63b3c4628dcb1bb63b5a012c17b01723b6c01080511b92475c0128ed104e63b1408f817c84df059c900402585d600840118861096210ec76a8ed3056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a4043814e801701446e480051d8a085c00980d7018e0034035874f2276096c1a7800b002e3b2c4a889388017001c75f80051d8a085c035874f2276096c006801301ae01446e4806302da0454761882b07ba002a035c0051d8a01446e4803d000e3afc00980d700ee01ec0b68ec31bc64c72002c0071d7e004c06280511b92008c036816d1d864c74037874f01ca3b3c00287a322f244a43fc806b0112022c76495171da501ae0288dc90026001c75f816d1d864c740728ecf01ae018c8b18d1b01663b5c4628ed108a648ac06f40058026001c75f80511b9201b40b68ec3263a01bc3a780e51d9e017c002880901f63b2c00680d704ba096c2f08115029201c476c8ed105461a3c0358ff11db500160288dc901ca3b3c00980c50186008c10a8005006a037c1fe8ed080df00340288dc9000e3afc036816d1d860f7400980d700c6358c89d800b105604540f2825b233a3b5c10a8ec90e6e0aec15f8710801702240058ec91186096a036c00d000e3afc00980d700a2372403683cb00de1d541ee87911d86075c45d856b03f101be00980d700a2372403b8075000201ba036c0171d9600340038ebf002601446e4806d00de07940eb8ed71d864c7403a874f227602e4768893313a902e600980071d7e075c761931d03ca3b5c0ee8ec10192031406180511b92008c6b181a10172030476783170d1e3b62060c05f07fa00d410a822504ba149c2f0921c8173004c0038ebf03ae3b0c98e81e51dae01446e48459118a3b3a03ac013000e3afc0eb8ec3263a079476b80d700a2372494d807d1d9e23f44628ed080df005c76580071d7e004c06b80c900a23724031882b22c6217c94e874f22f20014281807d04ba10bc2f084471da101b60038ebf0026035c0288dc9011202dc76488c32261005e00680071d7e004c06b80511b9203ec76181d722620d3c1ed800f011224e2007c0071d7e004c07d8ec303ae03fc76a80d7019201446e480631056217c3a78003007e01f43f98ecf08a61482006c0071d7e004c06b80511b923b340f1800d1d9603ec761816d0182365c006c01301ae01446e48063000e3afc76681e3001a458c8bc877710561e2c3a7801701920094767806d1d8e0d4c7f5914b0456046403785e100ea003c06f8be51da2140c90e406d802e001c75f8ecd03c601446e480630026035c006882b0e9e0094767806d006e00f47628079843e004c06380c5018601446e4802304e2178401a942707fa3b4c768915b1db101b600b80071d7e3b340f180511b92018c00980d7001a20ac3a7802310be273c76180b9263900960288dc9007e0092006c0171d9a001c75f8013018a008c044808b0002002c7648ed3001a3b1411094991d9e00943a7913b023209d476340258026035c0288dc90046039403b931d0049003617e805104660a1c0098ecd002e01b4761931d00a237240448ec9001a000406b90ab0bc23b64347845d00f61d3c3f787ff1c1a198476d406d80a237240438ec10002001c75f802302da263c9464017800e3afc76681e30026035c06280511b92008c1a780171d8e01b4044808b00123b24769822700f23b3ca4c8ec501da4c74761816d013d03b60458ed30026021c760800900020d3c0038ebf0192014425e8279020202e43a7877317ca140c9568ed124523b5c2cf842a817301446e4801301ae378c03d409f829a44bc8d5407980da0024000834f000e3afc0f1801301ae01446e4809f1d9603fc07d8ed51d8611640b6934b00f1027e03680871d8202247648009069e001c75f801300a23724011809f263a3b0c1e6898f2329027e00980d7013e1d5c3dd8ed90d1e0c241548968813f01440728dc880db0d3c0038ebf03c6004c06b80511b92018c41591630e9e1e2c3bb806f00da0394767406f800e3afc0f1801300a237240118ed5263a03fc7618ecb23520f34760898f117501b60038ebf03c601446e4801301ae031406180231ac60d741b4806d1d8a00f46f191ba80db087c4bc4017800e3afc76681e30026035c0288dc91fd60d3c0038ebf1d9a078c00980d7019201446e4816d1d864c7407d8ecb002e01b476792ad1da2114c0768001001649b4a44406d807e039422c91bb0e9e002c89d825a802f01446e48013000e3afc0b68ec304ae3b340f180d70046140c379886d04c60de476085e10d96069c00b85191e85005e0288dc900264c740038ebf01ae3b4496e845301da15440a94007800e2e2c00b814500da1fbc009800701fe3b5400b850300a23724229849710ca10da036c00717161d3c009800701f63b0c07f8ed5002e140c06b80511b92147c28d8ed11dae114c24b81db00fa01c40b382e308c63b32003c017028a001c3a78ecb00de3b1c16b80170a06219428d806d1dad001e011935b1d9601bc76380170a060d3c003851b1dad001e16b80511b92004c251807103b63b0c98e88fd01be08ac00392770f4501c600980d702ad01be011817f06ce4802036c4a30fde004c06b80511b92018c21b843908a6003498e82991055005e011928a8027005c768811d002612dc08d8ed68027005c768811d00263afc0f18ecd00da0774760808f00e2079476b90d303dd004e0a3809f1daa01b400b8ed100e2004c0378ec705ae01446e4802302ca0d3c0ba874f2276467412d82611d9200142f080912946487406a8ed31d9e) (ReplayFast.packedGroup 6 0x5620a3c23910621efc1a185cc828b333c2b68cfe823f04940948a76823b1ba42c486810e35046e04a88b51f720ac47e04119a4f2110208ac2f7079103de5a98b4d082e2d3a076c2b1055a409206fc42501be049c09589fe81bf28ac0928b7081a31ba438f40c5a4221c7a061c49f262d01560e78055039903061478b7a817b18b47f2839c817701548cc40b9a4f2111205bc4b50ec5000e001874b016e186c30a8d3a816f1d2c6a085c70e963512059c187056902c632682492135027e333871c810f1c9c18a948280fb19ac3344071994a01ae36c806b236e01c45bc86db06fa2f3a038c06b236e1b6436b8d0f0db62f3c9d08d0d0daa1ca438e83c3189a1c6c2c483c7075e01c45188c85134a268c30d8fd113fa2c4c0f68833155101c603591b70db21b6c1c28bce80df0eac0e6406b80de01f4038866d00d6021c652408987864992043c7290d021a0c36c86db010e26d44d98d1117b2161c9328f59075e314c2988a370dfa27f443e81e903da1f9c2d48ab107a221141808b1c810f1b6c0438089013e2ed45e1409f8b0e3d649c64089810e1b6462686d90db60e045e740878ca6021c25e88b10d21021e32980870b0e1b6435686fd10e621e442387490c561a442428cb0810f1ca436a88870b520ebc043407180fa01bc36c86d70db62f5c68e8d0f0e52161c9328f59075e0bec62880710d0a12bc2d4808783d227f2038c6d70db2343c2c3872919d226bc4d880712a2501f636c86d7004201f4035866d0cea1c9c3398d1d135e343c2c38ce901aa01c626a807080fb187403ccc6900eb15b463b406f8dae19dc0378ce880e315bc2d48203155d01be36b806d8ada32ea035c36f1a410146028812702522982028caa5024a2dd2013c025153604945b54025824e04a452c4007800e3c9478a82ab1e41008e32684da802f194c9e040138c9253c416486531359003e327824b138100361d292ce801706d48a94009874a0fc2003c00720c20abc817400785620ab4814400585de1a6c196400389c2324c3038ca0800300040048ec700063b3416c8d9680070024763827900160d3c0048ec7000e3afc0288dc9000a3b0c0b68001017e004c06b8ecb02020b6c16a80031db63b247688ed9215603442f085f91da62454872892a8017002476380071d7e01446e480051d8605b4000801301ae008c0068ecb05aa0b640018ec91d9a3b4476c822708aa01f4005874f227a3b02006c0091d8e00040038ebf0026003476480f70fd500360068ecd00123b1c0038ebf00a237240028ec302da004c06b8023044e002c76087ed2381003600980ff1daa002476380071d7e01446e480051d8605b400080bf0176035c3f680770e9e383c265400b833e236c39b400980020b8c76682e51db6004c062897b1daa001c75f80511b920014761816d017e02ec06b80091d8a00f48d587550eb21e444068ed908ba1c6476b859710fe131c266400980020b5c13f8eca800b000400980fb1d960b6476682d51d920b6c76d82d71d8e02fc0038ebf00a237240018ed1000a1d3c46789c8800b004c07d8ecb00063b4400082d71d8e257c4db400380020b6476682d51d920b6c76d82d71d8e0d8485940018026031400080091da2000c98e897d09322602001c00100a2002c0098101000a3b4c76180091da2001c75f8dc9001e3b1c001874f0ee644ec86c92e90a0617844d08858800b001c75f80510942127c00240039d86003c76380071d7e01446e4816d0016004c080800d0002002476880d700ee00940018ecf218e130c2f08503221e437442c400f936e001c75f80511b9205b40058ecb001a004c06b80c723561d5c3dd800f1d921ed44a88ecc801f1d5c3dd874f0ffe002c765800d00020024768801301ae42ac85985e11db63b6434583090552106c312865a8017000405e80071d7e004c06b80c700a2372407f80fb0fb23b547618edb0932002c0b68ed71d8e1c647f58ecc801b000405e80071d7e004c06b80511b920d3c0068ec702ba00041a7800d1d8e003c24c8ed7097a00247688013018a0144080851912f9003e0038ebf002601446e48ed5263a03fc76188571d9500361a780091da202f40038ebf0026035c0288dc904ea3b140058ed5263a03fc761816d2356027c8aa80270e9e4c2c3dd877302a2140c76c800d1db617ec99c400d8026002c76a80ff1d964c7476180091da21a2c25388771dae065c766400b80123b440288dc90932126c76b8edb0bf607ea004c0071d7e004c0288497094a128c76a931d000b3b6c0588ed680030014763800d000e3afc00980c700a23724000816d1d860d8432e4001800e3afc004811f0012001c75f81e51dae00340028ec70002003c005836d002e3b44009931d00a2372447d89d4802f004c98e80071d7e079476b81dd1d8201446e48d6303f606841b8400b802600240038ebf03ba3b0400680051d8e00040078ecb01ae031c0288dc90046002c7648951136d002e0cf820125ed002600680051d8e00040078ecb000e3afc00980d700a23724031885f006e000c01f803d22923b3c762834f00f100060038ebf0026035c06380511b92008c6b18089010e02dc00080091d923b0403b8227033e1d3c39b8e530ee619240a688db07c6486a002c00d000e3afc0288dc900460014762806b0eaa1e4400583cb07ba3b0c0eb88bb110a)) (q (ReplayFast.packedGroup 6 0xfd627186b514ba23b21e9c5671921053e27d814e82af194c0ab41af866a0c1c1d893591ff60f4c08481af03321dfc2b9437f98f20fd46418c810af2185c632896506fe01d42c28f59174e1b6c37b88790e920e642a5838f0a290fd663c852700ea0dfc2c28f5926ee15e4218857f0c2e15bc2b68ba509c229f21bfc579086201d41bf8c2518f232046328c830732161430b89650afa2d3c7e886fd15d221cc43c83ab10621d242a58c7d07ea11c463f848f0c921a4490386530d7214722bec585190625941d48227174e0ec4858932110e621e40f487d10e920c1c2a581930a2a04cc0e6437f98f2149c03a93770b0a15e4218857f0c2e0dfc2b7856d14fa308c5a6857d174a3f443768ae7110e0eac1d786fd068e27f4439812103d21f44a4281cc8aff15b463a437fa6ee16142b7856d14fa15f45d282278dda0dfc28e853d09e24a1c65a82268afb185c270c6db0df221e43a4854b09c231ba2bccc7b0aef15b4636455d8762248a198c331270e13fc889455b84da15222a8c5190c0515360fe87270f2e4ad4353422f85e608bc20594b88a37496428d826a80c31b5c2d6833500c1152e0fe86e90e52422408e88870ca60bec83792c8886310c45f544f9805e13e2218c56d17d9102e361840b08624982299c67d24dd01d603a8c690ac2319203ac56300e914ae2b68a7c8a53217467c45278ada31ca292cc8327e6325a291c5850d8e1b042aa86330a3914860fe92028a3b1614981451b8b82527200bc289002d145629e86eb25de50a47a145138cee3e1a283c6490e1914162d88ee689c316b47ff88731062053c27d921689b3185c7e844d18e66109a267c129222d1336324863c899705b40b48d48898f052419788188983064c18344b38caa33e20f0c61103c112c6375853c894316047a1449b8b0a031224cc3b1286a42b20f0c6d70caa0782249c3ab0c9e4282244c729279507d60ed81f4890f1b0c06244818caa1a42238c5ad0c16172a145c28b1d7251f4851446f8c76190417a94bc85171adc1458eb088db094c1e844638cee22f2224d3c90a2510f632b84c10d2106c621e81b1035a3dea21ec00103563c2221dc7070e021a8221cc1a10a6d10de04780d4886b41541e444339e6e4274245908c88631534259840a885713a461f440d881a164a212c72928cd108627b842080df07fc037442189ea00d2206c7290e3910162b88cac87f7126c34684d087eb20c44238f5d09123bba1f1c0c70b0a0c0c390421b84360b7414b43e1a82e3aea13bc07b04ee00ec00043c1812223421dfc0c701a64bca1decc6f1952105466643b5a6f61bda1d3cfff256e2dea1cdc1db03ca3eda1ccc5710ada29fa1bcc37923ed0dee02889e7025628021bcc56f265d026e04d800086ef2cb4598860b16510dce01d80e102de01da1b8c0e101b23c121b6c58513710da6119918c853b183c2d68fe884630a742e18230867b1bb42c28886848b0f1ca334155867a05520bbc7050e160c7412588b30d460eac382870b04963a94213824502ed0b2e37583fd056e110a012c02505960eac54e435d84960c749dd86a3048a22cc2138177a55605da1a9c08d058d0d368cd82c68687158455a433783da2a9218bc031003e04fa185c30b0aca15c461740258a620092186c5872425092612082490069065687a87c0804f009c513812b13f50096186852f05960eac1d38705004a0c5c2b78195075e49920cac337144e28bc5048a13032a161ca3f87d321f221d43e791190dfa037c30e89b914590cde0f68125066e0ce62b28cee866f0f4c3f087e30f7e21d496543178ade2d3c5bb89f90dd6161c38f81ed075e27f430e861516ea26e45b8402585960eac1d3802514b2158452b4025874e14bc1d582cb004a01c69c78a9a804b16542b08ab513c229c40388025222d0c3616583ab074e0e8c1858705286215bc61f8a0d17d2049437585870e3e0cc40ca87cf075e441a185ca790ac229da184c30914c6049c0928b76861328bc4f4812b14050b2e1d582ca860f0ec46f842f19efa51e47db42eba51e43ec0cf42e7970615ac52f42cb89e21c24382858d06660b7c16542e385aa46c216fccb50aa90b2e278888f251e440215dc2bb1e850afe2da870b0bb23bc464d42bb8a364a4c97742b78b224c7a15ac0fd24090a2e228828a845700bc11542a3874a3bd2114c2290f990a6622e895c81731aec05c406b8b2a01aa04fc727013d001607f8004852b53e4a83427780725342137c6ef0ab509ae322948c823b1ca408e42638c8e496a130c6eb2a1d097e322929e84bb43d4a08425b87520d3212cc3a328a908b624d93e88457006c9c04229a4ae4fb2113c6d30671087e3279136842b18ec32084b91191084e06381a72046043c46d40b98d821b2405c4211822a1f32101c3b103dd08061d7910283f71b4446f41f98b1e1e1a0f7c335220507ae29a815e83c34c9437c41df82424f720eed43b05a106860ff85a883371b44496419789fe029a0a8c08500c603644b3401181b200e403b874f0ee61fbc042806303ca128c0dc850910be00440a88259087105f63cd875d29ae47f20bdc0d50b1e19f482a4117822e0cfa0bbd4cd058d046e08d88b51dc505d61c2837d0275059633b899680bb017487a813c82bb0bdc1384159843652ca0abc3af0e45054e323819a829f0cd4433414d8b1a) (ReplayFast.packedGroup 6 0x34ca3bdc16926b119be19788dc8bf319bc21f86028bbf308430a8bf08aef18543088af085bf1b1c2c282df0a39157e2b68563160d10061d5819a87fb0d340a6436195d2185458643418fe21e5c0c1c55f01a90226044877a80b74f0491c867d08f1015e02b805b03a5056e2d9918b07fa4e72044c15b0fda02241be879c82b71fb42bb80890dea192c39385df02b60df496b82cb25be1634519414d86c20a1a044c57708021fb41a08183029a1ca493291b70112161c16583c71f2a14c4a1c85df0d0a12bc25a9287034e14c41b192dd0d8e4b5ca70870b0b52482c2fb45df8e52008413085f90abf18e4279c4d5084d053637a854109e61fb40a6855e89e715dc32592d70dea1fb40c1872705961fbc96f41838fda060c01887f50fda060c27985df0aee1c0c0ad84010dea1e4a0c1c6ed0bbe1c2c1c085770c9e1c0c3f6815b08020d043bf9265236e161c1e385310d0a032415b84af096a162c2d481a70bee1fcc127914503051fce2ed86c706c64b723c9c7930fdf163465247938dda1c7c96f871b078e1e4a2efc7ed0aee00842eb85df0b6e1fbc3f987f5a36e161c7f88f948fe71fb437a8541029a32920adc6ed0042192c39382612776266491786390d9216dc31486a32842056c7ca8719289d1fc61e3867528e51fb62bb86d10b66505401085ff0dda100413693a1001e462c13786830fda1fbc38193c3083e0e048b4877d252a00148658ca50fd3161c2d4479d8f3a18445ae479d96ae18545c6479b832653ca3b3c73521791bce3ce879a88df1d9c2b38cc888031bcc36880210b6a191c45982630fd2538455b87ef0c661004237455f8abe184430e828c8abf157c30a876c8fdf093c12180348fdb00844e08ab7049e00d23f5c56117cd1db63b68d0487bf0f5c1ef43e987d216a209bc1f90c2a04da3f4c6d10b6a50522e2c5c502211f7638887dba4d22a7a3ecc56d18691f062b787a58ada2a4235ac137154115de3d286b50c2a31ec30a85768d6b1ad43d287b999f61eae2b68ccc8f4f316c30a8c268f4b186c35a860d18fa1e8e2b68c6e8f43186c698479f96c615b45b8479d8ace53f23cdccc50ada33ca3c5c01b22891e1e02a9145297d1e0e1e380d48f031c2ca19477581aa13547a946b58d6a1dd4136866d0aa226e23bfc38529c51df602f8cb68ef70e143bcc6f50a791dde969933a8eeb1ad413686f10edf19b44dc85bd8c02180c2de92348edb159c69a47698c3601823b3ccf70ad232b23b2c56d19b51d2e5ba87398ada2d9a35ac7390c361ad229fc3850a7d1cfe103862a8e731ce4387837d170e33fc1c28a3d02520dbc88b8c1e8e7318740304733955a158c54747138ade158455647118ade497223ac56d186511ce2c18555224e11cc23a918e8e1f4fbc9f246ef99f61ade2b78ab88d6b185c639856d2a151ab62bf82fd0d2d1a9e9c98c8e8d3b44145b2468b8ada2d3233dc4770c7519e62b68a108aff1cd410280088a5715fc64141f98a5607e22a6c6790cf6035228dc03d08c108be39386670c8a08bc04f40bd876202f2179c6e30cce49bc326866711de027c28d82f30a9908be117851a8d13533c38e4671868e06dc4fe466b8cd615c42b58c6a8cd72a042b48a7c8577163415d46698e5203122fbc0c904150f0e1e187890bed198e0d394be891b123423d455f8abe3242330cba90ad22e92212c3c70849131e37084c68abf157c645465f8ad22bb232ed0270189046690781188cb718d41cc91e901a9190e09389da8c430c9431043c181e202b20fec1fd078110de0fe8436884307f4210424983fa092210ac1fd04290ad60fe82b482f707f40bd463983fa47b231ac1fd259101f60fe807c8c6707f4a4c40b583fa02d2315c1fd23fd18a60fe92cc8c4307f48f7460783fa53222ffc1fd221917f60fe927a8bf307f4a89430f83fa0c3a2fbc1fd28b517d60fe945e8be707f4a3045f183fa453a2f2c1fd2585096e0fe825a8b9b07f49f845c383fa20ca20bc1fd26190c460fe8310873307f4960437f83fa4b1a175c1fd256908a60fe92a481ab07f406a403583fa00d2113c64d045107e653f857118c9049e095812713e901d620b8a1080c3089c1bf80750bca089c1bf807500c20e6470c86e303f21b3c2c289b90b26067c27b82ea8b271614476940b0ab1089e1bf807500c2089c63c439986fe04e4030422783fa1b8c2c2937727e101861bf843100ea018463d8c650732170c6328399190630942c98c7f18f225942c28227137216fc0fb8c7d174e2ba419a83b1102a0a3c2e645e58b1a26e415d45dd871e14f2030c0610a551736a3d887280c301d41bf80610b8731e42d0c1fd074a16149bb9127044e481c34e84d509a6516c77b406180c214aa2cbc56d184509ae33387270fb61c6c360826a85771bac15d452b8ade14aa198c3230a39018663c859706fe10c403a8585137215dc03085a10ada31d46338b4d18e231bc36c860d066116fe0fe86ed27e116860fe93770b0a1bac9f8422783fa4ddc2c286b927e101862bb837f00ea16144dc87270862089c186856d18ea319c6378ba509ca0182186c30d24c9165e03a837f0b2731e42c8c6670b0a147429187db04d71bb497b826a817b0a3c05e45819f563d52270c36302c50dfe270839106fd15f694285588ae7149c64044e186fe1b8c392807518f21614247c3870189))) (q (q (ReplayFast.packedGroup 6 0x30f2377c2052882043ca5f449b8e521ba424d46b7a78a33d22efc6e90bbd01c62b280708d6b1fcc5e646358b0a047439490890d0618d2335c03108f518b6399857111a5177e34186008aef0cd41d0456b8f2a01c42b88565194514b62968a93154514b62b78571195501c63ca8070880b1fbc2024527895a12bc21a44e7a4ca4af48db44d189a21f6c30b840489a31fbc30b871087a746349258b9a81630eac05280b086231c9c32680210622179435143bda6fa4e221b0cc090ada2fea1aec58d01890b9e3e086b485272f1c67e8b0b25c6310a006c64b0da2003212dcb6d16bd09365d0856d173d087e9aa8bb6842309e4352417789e250342964145a3ca15bc2b68a74826f08442b54135826a2ec42b88a66826b15bc2b68a64810f0514043813510121e8c3088526826b0514043861d0c2a334c2b68d04810f05dc09b8087004204d4030417783f204de0438021026e05dc09ac64b049a096c85c86c9026905de0a286150c361ee209bc615028a04dc3d28aa082571c9c1494087828a021c0bb821f00c22024368864f0ade04ac1d582e70c22481c1e942e7828a0184327856f02560eac368920705cd087e0bb8087043e0eac446806085cf159c646421f82ee021c10f873100c20a4e326835c843f19ac0bbc087028a186c30e861502ee34ec68286d10c9e1db42b78abd0756481a0bbc087028a05dc10f83ab0526223430a861b028a1eaa10fc7310c9a185430d821f06ba33ea10fc7310c9a0d7430a861b0d6d05de043814502ee087c149c3ab0c9a185430d8cfb063a092c16880a5288d087e1d5864d043e1c9c18e824b29da507210fc1450f4105de043864d028a022437a86ef02ee0c74752824b043e0b4485592ab050e13443fc418388220ef2095ca830c222a12043c08701120184173814502562d943ce8b55169e2b045998b3d051e16c43c9864b0dbe0cd45a392db0ca618b49b292d71092064c42588ed09ce2d42095c08705ce05140c182931012051419986db0bbe0d84095911509fa184496885b1193d0d860a283330db608141d283610c2215dc3cd8c9e86c332643cd8aee85270b9c0c18089010e0184368864b0ece0a4c5748bed0fda2e9a149c08906c20a4a16fc6c105bd177e2ef861117dd0cce0448bab0c222eba0c1c08703f104ae64c8aef17de1e4c6144087810e18540a2879e810f185430e82e7028a04ac40786db010e177c5958d430f26317410283a50f35021e40783330f4e192c043910b046642e4360879703051e9e30a861b028a2c9469c8c1b0f261e9a407c615028a0224405cbc90ada2eea173c2e718f1202663e861119010d86885823300c242e439385ab25a2203c1b08ae917da1fb663f879318490d8627e8dfa85cf18540a282e7101250fc30a861d028a1db404481450e4e18544058dfb221608cc85c85ab101e1fb41b0480fa172192c87b480b9792159c5ef48098c2a186c67d87a18ace1e82173c615028a0b9c095c1450c2a0224404880b06c21b6c6fd910b0df604ac439887d14a229cc53d87d10fce12621b0c1451a0631141b087931815202e6fd838f01bd20265e4856f14d51bbe30a861b0ddd20164028a950ac62aca402c5710aca32fa3cdd1170df6048443981cd0fa21e6a1c1c383193a3a7c22b8eac900303cc90c47f983220e5a0c1c7310042060a3fac6e90cda1f344dc93f90d1704542de4333864e1b6c37d88710f9215fc1d793b304ae442c88a823302420a1c8fc9440828b0514007833301121a2c3fa8ba718fe2ba464087f9184a0c044498bec8ff30e2434587f501122e9c5a78ae10d161fd45748089174e31fc0a293c30ff230943c98bec8ff331e40fc87f907fe319437a8563100231da3fac68b066618743fa8089179a34245878389100a31223fac3330d1618740448bcd1a121fd46248807961e20163c98c0e8feb0ccc345861d16ea02245e686db028a1fd44028233231120169e1846f0ff20ffc65686f50ac633b4400d2870bb91fd6199868b0c3a10162028aa48d171fd434580890ada308c5738c71174a1e4c5f547f58d160ccc30e80890fe91ffe24d81a68feb15b466b8b01177e30e439cc79317fd1a2e1c487390d161fd439c856d0ffe1b6c88586fb10e621f43e887e715ce308c24c8bea8fff02245d247398fea1ce430e83330112159c2b687ff06de1bec439887d0fa21f9c5df910b18722c0424c8bfe8fff34dc62c8be116461e4c60c47f58fea1a2c40087f5028a022463c87ff0466442c14947ff8dd21ffa400c7f503f11ffe36887ff27851fd63fa87398666187439c47ffa95e1fe620f946300b251023fac61d066602243fc82330fe91fe63fc83a50c3a1cac3748333028a022401089c10ac21ffc08e836f28b215b45df8cbf222a1614090865a8fff0ccc23747f98c3a0ccc3f747f7827600023fad10b0fe715b45df47ef8ade15b454a456b978a15ac5334333828a00842ff42118ade29a20a2c0610c3618740a283330dd2022433687cd137216f417b82110dea008419386a505d614da3c9c28f048d1dfe3c98bc68667018430e861b01121dfc1998cff0712159c699830d8e520c323bfc0610c3a186c044877f066628f467f8b870cde2f8a3bfc0610c3a186c3bf83338e4e19b49fc8333194919be36d866e8fdb13f4968447588ea310a3c9c56d17711dfe67f85670a62) (ReplayFast.packedGroup 6 0x4e1c2098ba6811b46345cc406f84662612023c21f002b011c09180150db60c34043837b0df221cc3e8852d03fe04cc1d487ad09820732023c01516ca021c02385c706f61eb436d86f910e61efc925887d0fce1f4424c823e808f208c1868167002a01bc0468b65010e1acc36d86f910fa1f9c43987d10f821b6c04386f910e61f4443887c9065e444c359804710f63f4411a88f515be0ec418390ad28e21d1c1ab8ffb05aa0a5c42787a90b5a042ca3b423f8db61be443e87e710e61f44359832f2226011c1d890ad05c60f42037c06f002a14b2037c01505260c34091808d0db6021c37c88730f7e08fc03787d103260c1c5fe4293811a1b6c04386f910e60c3409180150f7e08fc03786db010e1be443987d103260c1c00a856d181908fe09081330d39048e09180150f7215b4091c0150d6d023600a837a8107024404682ce80971934048808d0f5e0b3200ac015010614c41864015951a0c341c5830d0106012c0d4881d216221cc3e88167010e00542e386d102460b8465284f1047e11bc1db86f3252a163c2d9847b241e440211fc88d0e0a0866375835c824715b412d85690246301a025c04b151902c6393871e80970c341c5825b0106009402580b1010e1acc119864f0525012e18681a9103a059c00ac087009615b42b3825b002a330a025c25b0096329a0d7c7290ffd020e186838b010503de3888ac4810708643bb821909d603dc041856b0b0a150c04385950b8e0c340b381af0ade15b411f86e90cd106be36d86f910fa1f9c43987d106a215c40d78bf286a3048c537423f8db61be4438881710f220fc53e8a9106a22a2210cc4eb01ee1b6c04180870df221e43a4823f06c20f543a584fb0ada4db44838811043113ee5ac8b4f0f4e2b121eac0f7076a13aa1b0c6db010e1be443987d1111a0eac1b0423f89d60c340d4859501ee171c36d8083010e1be443987bf02ce0cbc88284fb076a15141ea823f09fa15b42b0903d15fa126c57b43d58db61be443887c9065e21ec43e87e710f21d2443987b113360f5467c8301215e03a432c865710321d1a11fc1a9047d15163b6856d0e722c0227dc0870d6608cc18681ff0c9642e49dd944705be43d4276c1a728a513ae37a85368527003c23786f3052647241d343b98ada2be21dbc6db0df221cc3df910510f21d2443885b109664a8c27e823e85271bcc0f0846e847f048c56d42198db61be4438881710f220fc5ac8b5b169a0d445b140b18496192c0589446825f15a45f941238d661b6c37c88730f7e4414023832f10e21f243e8879307620c1c12383570212086411f8771025d03de041830d077203dc3bb808702ce16543ee80158db61be443987bf220a1acc02388710f920cbc43d887d0fce211c3e885af270e4ae402593d5046a13ec9688571024615940db801509d606bc4fe873d076e1ea4401919727ae4f9c31740f7852603dc5b08b6e81ef0a4c07b4361a86e0b843c9856d158903de36d80870df221cc41893870fb603da149c30d07721b6c04180870df221cc3df91050242059c0d4804b061a1b6c04180870df221cc3e8829300de13041b042938db6020c04386f910e61f441b0879325c20a4a1dcc3b914aa0ee40418087061a059c52d8aab00950ee638781a90106021c186816704b6012e36d90b7270e012c37c8873108e4ae42d788710f921f443df832f220a08d496884fb10f6151427584ed2441052e1dc814b06ad151e00c802d083d10ae9fd842a8107020c0a244758b0a4222041c30d071620741868475010e020c36d86f710e64e342a387ed0db6126c27288670b621f62041c38b187a07fc36d8b4901060ed437b8ae310f2442c41f82330fde2704385879b17d10ed636880cf8756193c90340838e62020c61e8b49184a311437b8be90b6221e41da87fb107e08cc067840f277511d640380870db61bdc439883108ea3dac2cb4807810e201a411c38b06192076a178c410ada30c22a3c32f0a8d20661dc9226902316142a5411f93b2047c506480f8d86221a3fcc6b70ada1ee62b38cc68f5b1fe4606437b986e15b4623405186f601445164547866a2cea27dd0b110e21b6c19784fa8a8b494400a42e18f722b0a00ac04b257216bc36d832f220a08d4968887b07f2041c00a87410f5a13bc2a28547280218bc18382e1232d201e36d86f710e620c46218c2b1e8230923fcc56d17f9190e20a850086a3139436d8350824f049c3218a528fe7126c5e447998ada29b22f7c56d13ed0d462d8903d085e17bc1a887988fdf3114624850518491fb62b68c2c819f10bc22f80cf0bd51fa604c828f1e41121632a8eef090a1a423e0c7c1164d18d62b189dc8bff4ddc31a442d8e521fa21fdc0eb07f50b2e1659402856f1bac15b4083810617fa115c0310455042e08589108087010c21640e781ce262a36ec45d2a3d141636e85048fb73d0485a8b588f83126460e47b9a5c62cfa3d5d12506b11e9e26290ae8f3f0e2c3cf47a5a12e42942278eba8d03422c74e844f210d163e37480d30d0204741e487230b1e32923cfc3890f3d1e8e365928f11d9180ea6686028f4310542098a1c8f3f0df4186c30d0ef11e76a2880dc8e8710542098bf289f716bc9c384fb0e851db66248bcd100e3422399c6f70e2321f43f388790e920c0448c8cf8861b0c34a71451182921444881442b8856)) (q (ReplayFast.packedGroup 6 0x9be209806084bb0ebc356425986a209620ead20f1a3103060c8828a81430304007800d8a1a003406086f1277a16cc05087630da222cc4e0826d27861c0c385815b0c0a09bc87a825d22d2107c94a8059282607520d0c4bd0341030637a80c10a1a15020f4c7290e364a5c2d440c18ba61ca4200800d116602843b186f505c607a429e81e903fe0f1c37e80c110f21d2441f8873108e32f49c6806d18be1b5c24285b10902195425985eb08962b9a060c7290dfa21cc43c8871108e1fec3a4881718be32f49c6806d018212cc27443c781620cf4a2b83c7252d07a627383b524ca46dc21683af096a07a42c589fd27190b8e00685d30dea18a429e864b0e8e0b8a314d3bb0ba607fc325800d0dda18a487a81a728a6511a314d3770b0a1732060c5610ada2bdc3f5806d26e603045fb45db82d63eca2e9c00d11660e74546454b803218e2286c38500190e9e525856f05990e76126856a86a3069c3c580ce84b308141d2878684571b4438641e1830e19e2067c2050dde198a050c381001b003410f800d02661e8c4598015118208141a8800d0ec62ef42c29457097a1bf443c87490d6a152c240880a801b033c652800d0f4622cc11580150756066c050825929bd00361ce876306fa033c45987a30ba64f0c00a800d0db61be443988790f7e211c3a4825b249611bc3fc86f303c20e9c28682ab0f8114360f083a7090a14322e9c37d019e22cc3d1801504560e9436886f527720cfc395870d0ba61e9c29b439d994a033e3d186d1019e1e8c3b186db0dee21cc3df88b3002a0e742ed8801040a0e9436d838f103244143cd88250ac618a2412cc050252282a40cc8190ac6158457948198abe2bda400c8b3073a32f22edc37d073a4e0a2bbc587085a152c1da439d8f4622cc00a88c1040a1cd41a887630db61bdc43c874910e60df4a2b84bd0bb604841ce88110d22194c28e86c311da064c75188790e9221cc3e88b6509022d0c5648576873b1f443df91050739176e16f820528ae510494185da873b2b2c5b28b45066a0a3c1ce8801075e064c256859286a31e8c40c83a506a118a62b08bf284b3193c2dc8629014a0962411c29b0591206632586d125b1201e1be87768f472a341a886d10dea15ac3d182df0f4e1772286c2ab15f10b7616e91b089d32c145838ae9161a117c274850d097a4472401ccad0ade2a52400d2bb07420cd459c436582fe0d923b1c8b3010d0a7e9e089bd053e034c3b147ff8146424a3f9c4f9223517066008469182d0a962e082a4868b0d143ec47ef947211a451244ad895e12b439047eda336200414547db987631842348c568fb319fc33e80d48f8315a4a5041778dd64a542c681768f731b6c19a93568f5f1ea400a47ad831e515a3d4c67729e2122414d83c88f4f13c488047398e720a1a3cfd27d0e41149632b8524871b190431d867f266d05de8b4817686fb0e343cf837d19950e2e91180c486fb0df41c59265071246e23cccef9298e00023c2cf5111fd0e2e1c5838d0a79048e138815d024519ae335819e8e4700046e7816b1dbd1a2614884551bd519ee2cf80c48c7f0f2434445c1853e1cdc069867f081a1c8a23cc63d0c7e170423c452184ca3dc471c816b1f5d0d464598014845f026c7bf421b896a15f201ac3510122148433d803480db4e2c2b0806c83ab1bf418582930e22201208ac6e90cee16ec30085bb0cee1ba44b4863d022a4e920ccc7270cce08bc38d410983aa04240cc878504351e4e3c98a6f0ae22fca3c9c56f0f311e062b68c068eff15b45884771a65a2c423b6cd070ada3352301ce530c050d36142834c8ed706d42304383895652da178c2f1070637fa3a3c019288d1a0699c94cb0d41196632c86808e7b50b43c046598cb23a5422a90848cb3116c2268e9680eb284c03a8a168307195c32c861503051ce6029876b25220202382c9ed0ada27ba35bc015264d1a7630b8c5e8cf347e40c681d2865b0bbc19646598c2a186c67d46578cae19646804669a9ee342a32cc411082a334232bc413082a32ba2ccc59911f118be3058a468b2f41a483b82ad1e550d862cb83608b7f00541bc45978c3a186c51e458f8dd619f49f545458ac22f7227ecd2f1a1513ee512856d145d13ae7e9844b1fb51306209841515e5126e59486191661114e80e845320310bc6178816f02da3d521bdc37b1c350ed68db84af09cd06b61488deb089e3be400083b5035a3d821eac6450d550ede44888971f2d0ed67ba844f1eed0ea68088ea702da3f4a1c1d4791c350dee7ef84591fa50d865238619147d0d7633c8a1286a318f431f80930a410d0e2279056807700ec01c800085170e0c145417d842e05f4a8e4339a5f24ce4937430d861a15bc1a1430d86722a9a171c5870b7d0b8695786f8859b4cf45264297a6da4fd2149c2930ae2293a149ca4b0aca2bda126c6ed0b0a14742be84b508f6164c11fc031033d042e56e856115b502c6376851c808f1bb40584015808e00545de4047802a04d40858047002a0c341268133076a08fc149856d177e2b4418081e109362eea149c015008e042c1268133076a2f34569830103c21fca11fc22b03fe1614a2b84d3201e164c2aa86c3035d042e08580150efd042e18680470a62042a099d3ff19c9048e17c871c82170054043810b0ada2ecc36c90b51749042e5d88bc10db2) (q (ReplayFast.packedGroup 6 0xdec2758fde86f711342288fce86933f6c7eb84571f9909761a7814902ce09741a49403088a532c018816106f509760b381631fb508be12e8b888137026c117425184a2120c22a84511c85120e80a845d1c7d120676e854c87b31cd41ec85a888e709642b544538e6e15fa223c2330d6510b61478bd10f9d109612580a08833051c294440784660282202c11d084a03521fec1050f1909462298e4684470944049864b0e62109c35084b50c71045e111811684a3192c1fc82630b6a094201dc03b00ed0fe68c794b527310f5616b92e4809f074c0e7810f009d0e2e3718725071504be2b3812e87430e84226845b1c7d01163258ab72776014c3be8045018e40b208cc11908810eee24a848311050ee62cf819f0aad0e8680584551c790e7e68c918e873b1cbc371867a86eb503c7f1436d85da265a1a9cf7b1c8605ac7da4349888e11140648dd2868f4be499c871a868312bc937433b90c21822190c59913a105560aa803483bb0eac0ee42918f320a4422581b183623fb40d88efd1ecd0c6639886ed06810b9e97c94a3088a101c2aa42978b62478204dc00101360ac47c5426f8a2e0dd20f7c33b03dd08c6272823084bb2e443058b8e846308c441b4241883a0a2a118c8130a01088612d8239059907be120823083331bb40cc41df882a104c61541b381220d4a0bbc2550442487a09bc37d026e186c0b8c5c700c1053e3618472826f01bc0d98319071e1bd409b86fd10e61efc3e888790e9221c43e4814f02e2077c37e887300de1bd410f86db03de32940bb853a83df07bc5f98a070ac204a45fb8349046609720f7c7bf231a08cc12e8ca483bf0c6439583a5040a23041c7857f075e0f140ef8bff140e2e54197910317ea161c2bb83250b1e0a5a0b8c137029e06cc37e887310621efc3e888790e9221c43e4856d02e20c6403781ef231a08cc652856904ba33d41378f5c84bb0e943248823090107be2b48c0682e30c64395806f074a0814460838f0afe0ebc1e2817103be2e5c6078a09065e440c60186eb0b0e15dc192858f1e86170a0efc7cf03be51fa0d9c6fd10e6053c0a381b315e62b6456886db099e0e3c4f641b3826e053c37e88730ada051c0378b0f15a606cc2b48b0883670cbc36d856d028e2b6c10287d10f7e0e943e781210abe0734a2b8193097a09741cf414f826e1bf443887c910f21d2403786f5029e096c18c820511820e3c2bf83af078a06cc5b38b35167e27dc0f78b5b0dd646dc2c3842d0aee149c33b82978a2a170a0d9c5c70ada2dd459b8b4113f207bc5b491b7036601820a7c25b026e1bf403788c1052e2d645b38b350db62cfc43c874910e620c49b6881116c616b40a78470852f01bc4608205026e1bf4395856d158a2dd459b8b410db621e43a488730fa220c419a82970b0a515c40884bd16e21a4434b92f10ca60aaca738720859b1f041dc8b08843b0b0ca1d417182e208740e641378dea04dc1c78540826f01bc37a83270afe0e3c28684e880df171c1be801304661ddc09b877700de004c11982cd0c2e0b9c8858bbe85cf186c306808705ce31ba09bd10b026d0b9e39883bb04be19942dd8273280d01be2b8876905ce01bc00942e78ada295a166c013046626143bb423b8e4e0f52009c01306d9041e3948106804b00941d641978cce46da083c6ed0fb21c6c3b085890f05004e1be8a8d020e0e7411d81070112004c3bb8145032e15942b78ca317e60cf41d78670832f02245368a870f2a02c433b8a91032e0d1a11dc37d0476041c2b885630ada2a341268a9a847708ec2b685630ae2041c54688d7153602c419e85850fb215f418d863707f908ee19081068367194c487413596923f445714107951a0e8409a81070c2e200a083c013100e3f4408387af059904d608380130ae2158c2b68015153619dc23a41078026101405086f519b60df409a81450eee0b9c36d832f12a6029c3598815046a08ec2d684ff10e6219c4ba8a8712e21f441fc8107036610641838742880b02840308413014e0b9a1fac711158d0eee322889a8743004c00a85910ad5004e0098a8c80eb1e8403a432181120c821b6c0a10fb90c86190877680270e041b680a109a2004a192c677236d004e1c7801286433f44166c2cd0ada4b9a009c0a100261f741be86f50eee261411a823b026a14b436d832f0b5e1be44a9856b270e21cc438854309fe211c43387c92572041c1fc887b0e8213bc281853c802702843ee8325100e3f441be8321026a1b6c37c895310e621e444e87d10e920e8c00982890f2648c41d78350864b0db4202432181421f741b6837d06421bf443988710f92211c3e882a9080a1ddc1738135130a08d411d86d70b5a029c6fd832f10f64b4427183f9020e15ac2c288ed0aaa1e4c0c9846507ea0eec46a83a11dde153a190c58b06da028437e88790e9215ac2c28653064212f4348840486434ddc39a945707ce08241ee87d9110e19447a24313864a0c4c19080d48b171bd4288c38f09d1143633987350e321e241e185f525890db62b5836d0dea0e3c2c2851489d346dc29e426f8b8e09ba259c6e10a210fa639a83e88913023c3ba43e38e520f8a013c1a9004d084e10981a2890b1304053423f847e463a240c6490546439c9b086b902f50c8e34294cf096a12ec19143c7a48241521a8c67709110b8e460847301a9) (ReplayFast.packedGroup 6 0x3e9c854901b213e3cec1788fdd0736020a04cc52f03d502167838687013202b40d4808508aa404c7ce81b51e6902b6056845504ee0ecc31140ada02611847ea40999e0e390475a8df91d56377c70a81db02d2020e2848082811f00d414f864b0da21cc42eb86c121d20f7c24740858276049c00083cf1bf1011e217825c807315b451340358e6200d40de829f0b5100d61be82e3006a008401c888d074a040201cc08f061900d60de864b04b20fe401a901b059a3adc01c84d5011e0df4171812b015a3cec0b9816f02763e9a01cc08f06fa0b8c32586d10ece011c1cb816d118e0c6201ac2cd011e0df417182590c961b443988039010a10044468767006a0e5c7408321063102161668039037a0964171808f015e0df411e8085027637fa042ce47024206ac1788ff31c6500e612c82e3011e02bc1be82cd053e06f401c812102de51e4178901f008e3fcc11e8fef024a2e0201cc25905c6023c057837d059a0a7c0de8099203e3df40f681a9111a011c0e481c102863c347f7805d0752036401c808483db06f404c8f7d06fa0b8c09d409984b20b8c04780af09aa1cc40b68047047a07b43ed864b0da207ec1eb83e5074608f4031808b0d0e02b401a8099160633646608c01051e165c23580e720c10266031808b05d634b459784670132165c0738f2485d7170423487e9164108f655f8ab508d22a5a080c319072d011e047837d05c60a7c12c864b0da21cc4200888d0ece00d41cb804706320d8c1908fc6815f1fbc522408f8142092c050825906fa0b8c14f81bd0c961cc408080af002a1bb438d82eb09aa17940478019005208f498a89cc85d70a7c39881bd0b510406398867309a61a82057c1bd059a0284368864b0ece02bc08082e30786499429e410189aa0cac08042e3871e14d412c83850d6d0b860c483850cb90b3ea1585d8859b192c36882830bb24eec36486c100a60fba14fc7310c96167435084bb0d5609fc2a5944684b713542f2422b8fe20baa0dec7310c961694355827f0379071e13a815a837b06f4398864b0b4a167c35586d107d20e741c381bd837a07fc0508378837b192c39881c707d608ac07d820b037a42e4363859f0aae028499341c7838e1cc41f381fa838f192c39886a3014219cc33a82590c961b44398825b038e0e6420090bb0042001c47c425b8e6213cc10542598e6222cc36892eb0446326a0b9ca25296227a2052c1730149092615093a71cad061e18487f680ab073c02a80f3030d08be21a825904431b0c171404f809a013a10fc5ef13f1086636b82e10bd900ae01580910032024c12a86490c8107f6019801f04a907be5c2822e83a3038c980803d238d07361cc81bb8b0a147417d888683730e940e983930279067606382ef22d9064e28f939a830f008c055416589161a7a073c87701ce1eca0abd19b03ee47e205bc0b7053d05560828509257e06e2097d519236a0eea086c18728d104260849505147d0426306862e817b287c51840a5821a50e2051c37d0275020e0da9133276d01069198040808b35e43864035a1761cf2006c12f014600d4041881d008a11bc180837d04b6003410f81090ab9028e01a8083103a01142378301001a087c3fc8893025d0116022837d04b6020c40e800d043e0cbc01a80a5002a1fe40518ccb025e0a3c4ce87d30e5a1d3438790f905fa192c92586a30466194c85c85ab0179029605281391995042601a82a904660884459870e814b01141be825b001a087c01a8fd10d661c3c11988b2808b0df412d800d043e00d4022870f014a4a2466540a5801a087c1be825b006a011438792510f7a45bc05180a5027211ba052c00d043e0df412d803501062074022870f24a21ef48b780a30c2e4e5c3058ccb075e059437940a3810620740518034808b0df412d800d043e00d41548045014a332a022c03501062074006821f02aa0424180846f05fa055c85c93bb0b6e011420f4157994a003410f8155025e0df412d823322e2064c10c4155810620741d8812e82130df412d8083103a003410f803512460f4411987e111661f44051c7f925c604ba006c00d0112028a006c37d04b60034051c3871995003601a82a90dea0032041c0350552028c37a837d04b60424044800d810604bc7e888730e1e1efc1b4800c82130df412d80350552028c09b821f0e1e0296570800c81470e446654035806a0b341c88ccb070204dc1bd4035825e07f416681090492020c43980350ff2211c3e887bf194a332c1be86ed04b6463411980a10e1e028c44792950b1a064c232947f02ae5002051c1fd0a7e0422041c6fd199500d63248ca5151a0eac3df87d1006a0df412d918d0f9e08cc090808303de028c16781d10512438a051c6490756029405181bb08424eb43ec8154806b1efc3248ca5151a0eac1be825b231a1f3c1198121010607340e988db033a02940f787d9006904266528543103a07f466582cd04922a340d48015043e189436d86f910e621c43e887c9025e0ec43dc90ad060e51c408495108493332c124837b884a1c3a124c0210c1a185c379822708dd08664478e1883fb07f4652412f825e1e045fc41fd870e1c941ca82190a71049e0938a1314fe04945a740c3882e07f4206409d871e3af48618248810b0fdc24580c30eb60272021c2d7056202140348497223e131402143498692))))) (q (q (q (ReplayFast.packedGroup 6 0x515c2c286c30aaa0df418b918e8243006c2c281bb0a3a1224342402f8036515c05980850b0a1ca401786c30aaa23b425481c11e8a048423d812707c6008c01a84da824f006ca2b85850d86155425493770e521c541bf91e30645008e1be80850b0a1ca439083e306060bb417b802303fa0a1a090d457095202142c2872904d618c41f192f2805f006ca2b80b30b0a06ec28e84af005e155447681c1091207a497484770c62481c85086d10006518c030809d9ac2022e6de844f1b6d00be2c28729010a13c40628189070e14f200dc08b00360cf4058858526ee07fc10d873e8037027404580b10dda4ddc00d81cd096a4a1c29e4025811207bc012802f0ed903be4f98acd02522c42017c129021100960449500803702741be808b067a02c42c28729010a082c2be80fb01ea03bc012824d0c6e18c48e6870d0d7a1b441dc802f003609540a6402586fa0214012853c813b0e1c045c08b0b0a43a4042837d031e0e5a047c1e5094614244d493e28117021440d808b0b0a0482045d1b70a3a1b0c47685850aaa528c04581ff033e06342d280611e920a2a045c0850b0a1ca401a808b01f6049c99a872105de023c20085f70139023e17780350b0a07fc2be84b5011e1a12093c32d0f3d022e04285850e52022c2438554811702142c287290116147439086c311da4bdc9e08127027a17c43d6413d83fe034c33541278b0a022c090d26f01b3021405ec37d072d022e01a9377096a226404583990d0a18c404e80ef06fa021436887290e1a232c1d6409da6ee161421b862b101e23b2047c2070689022e25a81bb0d8623b42c28e450cfe11ec018808506fa067c0ff8396810b4ddc2c28729011e021410285f5041215f406a88870e4219fc361866b11d902162c2808524de1442042c09d28ae023c2c28729010a144c04540b98c2218542b940858b0a0274042857d018e023ca2b84d50d0a18c47ac838f0a2a1b3c1ef90e8810b0274a2b808f0b0a4ddc30386c311da02e433f80848173023c9bb80d4813b515c2c28729013a15fc443872105de03fc110409d874a023c2c28f5926ee1ca41e2865b0712062404e80b924de02f205cc09d26ee0f141d2808f0e52161432d818907123d6438a80b9017b515c2c290c30a7a1454192918e81730e94a2b808f078603cc0e7809d0aa60e242c282df281a3d6436781b90d9a007419f409d811e4ddc1e283a50e52161432d8189250e0e4429e408f811e16147ac872901a6032404e9457095212b4257822f0af902763948585040a15f425a80bc811f161439480b9011e03642aa809d095212d4a2b80bd87ba1c8204ec5850e5202e404780d90aaa4ddc1d181210a0e1ae438f81bb0a3a05ec2fa8637063e515c07991cc811f1ca41d185851eb24ddc89380bd078a049c32d8189011e0272095d0192022113c723409d8b0a04ac2aa9377224e02e405e83c507461ca47ac81270cb606fc1c482df281a04f4383809c827b1ac4246412ba6ee161489380b9017a0f141d187291eb2049c32d830f031206fc1c485a1040a503435e86c309e21ac408c821d027a07a4163801d0c05049e0a785268243161405c80d90cd6155206cc4f7033d02e62c2872911da15641e386bd09ea12d405c847a817b1ca42bf84ad061d02e61d18506815f1acc10f40ad8a5e003204cc0350019023e37184b08117164c042c23f2509020e7968f330bd23c6201bd051213217a48474035806a192c96b82230aaa160ca2887310c7216742134035806a192c01b82cf011e1b4420f837d070e1bfca574037811e00d429782e321ea00dc1c38160806f020c04780350da21b2436083ef00b243d42db94630b6614bc05c85d50b721bd417182cd053e06f412c8595010a00dc000808b013237f46f48509015a179c2f18def015e3802056cd171a1e11a465940998b8e1a1c211408b8b2a37dc7bb8f4f1f0605b406c8098806f1654398864b04b206f414f82cd05c600d429785b90b66023c2ea80b90d8216dca3186d10d920fbc01b80590106021487a86f50b8e022c05680bd1c7e04060b48e12817b05bc2ed40ad8b2a1cc42e3864b04b206f414f82cd05c600d437a852f0b7216cc04785d5017216dca3190f50da21b2436083ef006e0164041808501161a1c056816f08aa0f3c39140ad8106165439885c70c9609640de829f059a0b8c01a86f50a5e16e42d9808f0baa02e42db946321ea1b4436486c107de00dc02c8085011602b42f385e3017a05a471a80af1c9102f670e8e09015f0be41f640ad8d820df404786d10d920fbc87a85b305c606f427680de811702f404c808b015a10bc5208a3508d2288a056cddd1c7e384c72a81b503ae381415482af049239e2045c687015a022c22a80af01b21dac78840d98a3606a40d28688815f3ba40da83730ea63f643c781f48133285450d84691421022e0568099015e022c2118fb2815f108c80b408b8116127c28481e52002469c03b82d30e9e1d5c3b9882107fa187c1a7892504e2400a04ccf0b01323c12056c37101c2036478580998a123b7a042c2f1017a0f842c08085203e3cfc7f08099208502161cd80850a123ce480c903f013306d428d40859dd63edc7de81b51f3d020e01a852f0d820df404786d10d920fbc02c803721ea16dca3185b30172096423f86f505c60b3414f81bd0b8e16547838099010a) (ReplayFast.packedGroup 6 0x205c88193c90a1d04f61979105098e1ef42ba87c90402221a023c503008d040609e82f104a2117422881011bed079e82983431cdd0236925808d0ac22e5a0f2c00d0287006c99340e78286039a0e7c143234d07360a191ba8393050c11641c3828620aa0dfc14322c506ee0a1911e8273050c44240a982864482051c3ab0c92006c9038f4503521aec38d84cd010716240614027815a009c0418391062a0e1c05183c921d1028e013808301460ce42e3808300f20a14006859d0481028e13c866d13721544051408386fa4e0c03c81bb0c1e070c0418395070e02a411c80ad037d02a604180790376183c0138139070e02a458e88cd15a902a603c81bb0c1e0e1c1ca85ad015228142e78bc28377070c1be8b7d0376070c1c38bd68387070c01341bb804e0cbc0dd81c3937219b435281c18b3a00320ddc0270272020c03c8d29163608e40dd897e837f27c456a8047162502a611c88d92495028e371876e8107009c090800d0b3a009c26a80a30d9e07dc2e38395083a193439286e321d239144dc926f253214bc34085a5034606f41c3837d027601e404181bf035a1fb40548287003a05720dfc795153506f6a3584f9054d06ee2098cba83731b8c4dc866d0b3a08442de4195902e1f243708149089212ca032c0b50bf9009e62f819503760f2c0dc80790c32003401381bd0826328a013c14306fa2dac0068535144e14bc66e81b900f21864417883910621a4c3e4883b0f8e217418282ff004e33ac21e8505070e2f0c197924b0dc2052403282350f55009e5b594a91536301401387ce837b11c47ae8ce919d6156c3d44195837606e40ca800d0a6a1e54006856d00f2105439286cf023628849b9852f0252396c1188cb0837301e430c81b9037a0df49a341bd80f218640dc8415037a06fc41b883910261f1c0c689f10252381c28041bf80f2105430c86e31cb611c42e58b1d163616ac33b94dd1f5212dc1ca86010a32491487888c513e209f41d441bd80f2105430c85d083730df45b581b9160d06ee1c8938c83730c040a384190fc211b20d7d3df1a3d06ae5bf8b1f1fa23492046d24b011906a606380c90b85069e88493b2816f090c32385b504c602dc1c6419fa31a1acc5cc419586fa4e0a0c9c4c903e2218a0c6c535001905ee0bd82af056236720bdcd89055a362a0b9c7010e120fc490a416182fe147c0c9803106be055e367853c81b746941a59224808305bc06d81b503b60dcc3a887550eba1e4402041558e4202d42d4414382860554439803b02ae24a42b6892e82af055443990b1028505561be87d102aa251446a890a82ab1f442b6890511aa25020a5c01b0019050e0a581430019053e00d847c8287053c1be852f0a6a22e40a18955115a26344a288d50fa61f2c1018387125d053e1c8814a8287050c2b688a8828704a40a1856d1281052e4cf856d1311050e96a88d482830df45a4413d8f0a0d4a095c66929f65402084c1091486168c51d412785de0db2092cfb11c7a05ac7ba41218e5a19348bb411b8756141a089c2610fe20352076c6470b6a184c18085a7210101d64f18413082a01d4543812516b103661d0812a806f199401b40d78db64efa068c3ab0ffd02ee36c90b48163006c0d340a380360bca047c3650a8102169bb881081070a0c1a640658dc2052a01dc0890df900de39684dd0c8a490a00bc2b3002e33e2011c5a506e9006e01b80230b0a1ca400d8513010a09342df40378036161439480d10dd20214a0680370d9623b41ad81ae806f00ec00d85ff006e11d434185850e52144c08e86e926ee0e7c384865a8077006c3749377023a07342ff8585004611d43418085250e035407982e10a7900de01b818900460df42c287290036144c861853d231e4a1a01bc37d0b0a1ca400d80d1023a11d49bb94570bfe1cfc09d402f800e026c4f1861900a1006e00d80238b0a1b8c0428729091d006e011801b28ae4ddc12d93770046006ca2b80b5006e14c4173802f0146161439485430106023c36186ed0e2a1554476952725fa019403080030322059c2ca92f3083a035c32c87a503ce00ec7d1908120323ce475881b5114500ee251857b103e1d4c01d8dff02aa386a032c065018e1a143188ef0811f02142c287290e3e06ec1e48385006d020e00d945701461b04291812680cb1ca4979403781b214f400d945726ee1bb40dd82df067a161439480a3005e0aec250865b0e1209ba011c5850e52021400d945701460f8c05d85850e521c84042851d0d8623b4017801b02260c0c17b82d301624c4497b91b725fa1554a5186c124de0df4a2b85950a86008c0e9870b075618f400a876d296a463c29281fd006e1dc408d81210106019406d80ed011e41e2090d00701da3c0a011c5850e521c84042851d0d8623b418185550d72515c05181c32a4e3d1409081570045044e00d85850e521c8405880850a3a1b0c47692f70aaa1b04a2b8303033e00c408981218b0a1b0c2aa945701461ca47a28827077d044e385863d231d02ee01a92f28147161425484af066100be00d9457027a12bc01780a30a6a0df409e802f0036515c09080bb0b0a021413581130e524bcc0ca813f0ffa03fc00e8153002615f410780030a4a18c41638db7114904f6017851d0d860504476412783761a1428e4121805e006ca2b81270a3a12bc0908592824f)) (q (ReplayFast.packedGroup 6 0x5c1be83ab0096006c0d4840500761de42c384e7076a0adc1458f95009a0434a09404ba69e502201dc01b0352041a00bc035019e006c004805b0076005c035804b00da1be443987bf011a027c050806f02aa492a050c72900360df4061409f8012006c00b80350076012c035806d0df21ca4091408d8e52006c5d1871115a901be00d80b7001201ac37c88730f7e067c1198153081e171c43e87e710e21f243e886250cde3a8c096808d15ba01bc572408d90e2205c43c87fb003601e43948711141e14c408a8c4d18a2264c046845e80db00d401d8017009600241be801b00d602dc312874b17b606ac62a8b1f0d6642c42e3823710e621c443e8c150fa21f243f3806e8097006c03c80b70012187405c81151a55005e01d80b7006a0df400b8325009614c4036861d0c220ccc50c8b550cde0502036c5610096005c93283af007602dc19287290012016c05693b523221be44398871013e1c4429887bf0f922b4c4f7910502d2035a025c01724ca0ebc01d80b7064a00d4004837d06de1d2c2b080ad179a341419785310172444c516877b2321005e025803b016e006c00480dd0ac2028400b8611022a01b200bc03b001202b41be80b7006a006c203801681bb00ec36c86db0ac22f02050c03b016e00d4394800900b60df405680a10db203745e38b0b19fe2dbc18087330dea00d4095854906a2095c1d781a681bb00d400d869d0df2051c43940a1960a33845b484d919bd012e01a801b18bd00ee06e804b007621cc3df8089006a1ca400d800900b602849c68c5f04661c448c6810a81bb00ec04480350e52006c004805b06fa1d2c04f856101870fd45a5409f80b60df407b80368097022401d887306fa006c0a3938326fa05544c24035819e016c04f803b10e603743f8805b0f2e00d400d837d0756012c2e1409f8f2e1ca400d8009016e065c333809f0c8a1c6c23c88e90185037600d814b01ba1fc4044883100b61e5c01a80cf00360df42e6839901aa08ac0cc938326e64df40aa9378833308ec0cc80f10e121f520a5c089006a006c0a3c37d27060ef40a393fc8247016c0568711160d033e00d856a80b70df4006801b00b64e0a046c575034101be123849905ba51c202dc14b019e023400687290dda1b5435c805b023601bc0098233230e0f4a02dc14b019e016c006801b0dda048c0aad36f0779052e067800d00361bb405082330247442c09940cf8dc60792046c6e30dd61ba4376800d00b6006c05b8ce3011a048c3b680cf0daa018469384150c1e44ac1978544828b158403c4123816e006c1be8b72816f002400a408d801a00d400d86e309fa003400d86e300b60df45b9800d00361b8c02d86ed0a8a003400d86e30dd6016c04685611a29023600686e30dd21db400d805b011a1954994408d865e1b8c374876d001a006c3758ce30daa023403c8d2d0c2610bc14b408d8ac2016e00686e30286048c05086ed0012005402d800d003602da00bc6f910e621e43d887bf0e92005c8c6808c8283202405c861d1a09005e56280170e95016e09184250dc6003439481230802016a091c00d00361b8c993800d00364e2437680090daa1bec4398015001a1ca400d86e90d720df4037811b00c2186c09181472705048e2428b0c822f003400d83bc819f16b42d88d3e810b1fcc091405b80360c3202bc37d29850026042842500ae0214368814b0e560df405083810012191c2da838d0816075486482250d9a016ca4e8117254e0a92004c00d0296002406484728013021400680350dea002427385dc801302142d98009001a028402b814b049e15ac06780ab04ea449c38c8600801300340a580090ad5015e0a28141010a028400686d102960e9490380570faa02ac16091270e2e15fa0a2c14b0ad50506006814b040a15aa09bc71f09761c72053c3a50d5e52fa042c14b070204dc1de4009840a2304395857f001216240aa4009801220b43104037828a003401b8c49014e04d4625803b10f21d24044811f03d631144ab8729048a021408e85c2823f029c1c3811f188600dc6248ae3189613640a0411f814e04d4625803b10e61efc5f4837d023e02820f5c0a703d60e1c62541eb83d6310c20380a7007621cc3df837d169246345f441eb814e0d3c01b8c490b5a182c1be8b49026a312c01d918509b221e43a481eb04323f1434880eb07aa0b5c89f41eb86fa2d240538135189600ec43886d70b5a194c5f49477001a006c8db842a826b0e1c053c0ad014e312a08fc369169102b66128037189202b4622861317421b7c37c8873106230ac14e8c4306fa02842238b48815b029c625803717421b6c6248c250c3a1be443887c9002a0df45a480ad075e4ecc12b8548815b0d4400640a7872a02b40f58538806f0034612811f189600d46218037188a077c053411f8d9e04d401a8c43006e31141be81f71692309420e81df0a6a04ec08f860f1f3504d601a8c4315c60df45a48239026a312c01b8c45070e2e8492887c3106a4f44612413586fa310c01b8c450c1a04d201bc37d006e312c00680351886309430d8b4903da2b8c0a388730f9a19b44dc86e927f200ec34541ed92ae089a01bc00d006e0df429a852f188e0e1c5068c3d174205245a4832f184a1b3c01a8c43083a077c0b1897f04722b8c0fb813b023e3d320f5c01b271907a637081490f92) (ReplayFast.packedGroup 6 0x140c86c8dc08047007c25580170da21c24367845b0006008c13a85e11aa205846a580290312063c6a48d4d020a075c02484df01e600240e99509082a2aea024c04902ce1b4436985950a624e6c86c83f303fa35740ac81651aa60af46a34029802e1b4436786d306c215042d28035234a036c09d810f01a2136a00fc0170da21b3c6ac8db70046007c0b0838f1afa0d842a0816d0b4a3612011c6d10d761ae4367800304ea180200fc0170da21b3c6db800304ea17840b08d7d003e0d84011816d1b09007e00a8da51b2a0b5c03180e302ce06240c7820d221e35dc6c28dab21ba0dcc9db87190e9e140c6da90d9020636c200ac029002e01b400a801f05de019c03984b9255a0a146ac8861014101ce13c8067003e1b4435d86b90d9e1814001869b013e007c36886cf00ce000c34d8015002e11441428d5e80cf0054033401f850a005435d8707003e01cc31d8d61002a00a486c8d5b002e1b4420e809680e700540438d60803f005436886cf083a14946ac40158da21074014808921b201cc00b86cf011a059c29b8595002a0e0c052845d014236ca00ac08d0052022486c801f0e021b3c383831d064e1a0412f808b002a1dfa052cdc11b8604bc6db408b803e005c01486d10d9e2bcc5818afb15fe02ec57a4089802e1b44037c41d00b701cc051808a803f005c01486d10d761ae436982a9003e07f4140936904e64e74222809c803f0aa4014805b00de0a1404490bf003e02940558d46814b00a404490bf003e130c00b80a508b602ac6b840a5815635aa044c285002e0224941809d813a028e04b850b1ab5025e22684551ab102266b88d6d08aa351a037c285012e016c03782a9002e02246af8dbb08aa370a04bc05b00de0aa400b91f90112166a046c02902ad022607880290d9e45141e0801f246a14f401487010d9e10e2037c6d11ade01bc20e8d6a80df005c22b8d7080b701bc15480170da202240468097083a0a14050805b1ab1028622d84571abd027e00b86d11b76115ca8d4097802e1b4435d86b90d9e025ca8a8daf08b6356c13d860503050236044808d1b7a025e174806d10c1023600b80290da21c243678dc3083a36dc22c85251ac202340094089802e022422a844f2a2a36da044c08900cd025600b86d11b86024e22595228113005c368844d08a20224048c41d1b65022600b844d0852025401486d10d761ae438486cf0da603fca8a8d591b1e09ec29b810d0b4a18146ca8d7703a636142f381b50e8901be368841d00de00a436886bb0d9e1c1c29280910112436432080871b260abc6d14091802e113c15480290da21c24367852500260244157808d1a9d024601487090d9e354c046c1e10a7902266c882af1b4101be6c782af1b3d01b635e879c80d706dc022404b8012050a01dc7090e021c1c3698d611b0e05bc0b68045014a35fa00ac385002900a6014806b00961aec35c851f0c0900a6035803b0052012c35f83db29e901ae01d826d0095019e1428d60807709e402586bb0d7201ac1898028806b00ec22d8034807704946ac816f1aed00a6014803b242900a602586bb0d7200a406580d3033900a6033804b0e121c0438386d304da17e41c28639003200a40109503281204fc022406780961aec35c87090da6019c07d826d070a082ca0480d500d710fc3024067809609b4035800d0e02019c2d4406b81fe01ac06684da80d71aec35c80b50675019e025826d0d761ae48e7404b8096019c36886cf001a46dc0018285016a0182033c6bb0e0e024404980cb019a00849a986411b4637043428dc70c4e0daa025c285064e00ec033804b242a0ca4089406780760c9c03386cf00d6022405e406b84fe364a033c327007609e43679215011236640338d61069e01ac34d8dc705ca4b948bc85410b3a16946e28d87094e076c07081be80d710ec030cdc31ac2005ca0290c508b236da02dc45d1b65012e18e86d10d9e1b4c0108097298a364a01dc531001900d66a584cb1a99005e01d8061002e1b94006852f006a27040e38ef28077003401d801b051900ee00b83910076005c0308725080207e201dc03b00da0df4035801700c20e5421883350d9e00d41c58ab7013215cc1ae86e30dbe17840258b4706020ec43a6889307a20a245b287e30fca4f0491c85b51166098c3e587490ca643142d388bf0c660d541ab8cf90222179c7c8816b1d11012e00b84310096003409a801b0289012e00b8061013215cc18086cf006a0e541ae86e30096016a035c035002e1b3c5678b33173a1b8c030839501320d741c585731726012c5d685b10caa10b40948ba680970c0455b85b51166098c2d388bf071a08cc319918d02221efc13293da806b05c42bc80350096308c3858703033615b408f404b80d6005c037801b00f2158c025406f802e0e1c330406b8e1605c42bc8703033601ac036cae70cbe006c575406b802e05c42bc870b273e15cc32383010862016e44986a700363222025c387174900ee1c38016806b0e4400bc52b00130034067801700121ca4200803b00c100261be80cf002e0eac02580090dea02dc05e853100da19f4004805b019e00d400b806b0e5202dc08d87a908021bd403083471b7a02f420e8db70182113c5e58d6080db1ca4051406b8e5202dc00487a908021bd4001403b870a033c00b87290802107401a80cf0e52))) (q (q (ReplayFast.packedGroup 6 0x184c0c98bd30a5e2f3c1a3842f01d900960128009004e008c371800d19ce14bc0948d0d222204f2012c003004602646278301004a191c00682bf240d00a63098046804b304c1d883d10fc21efc9f08cea804700e45104021870e00260049326803f4f6458b401d97aa02645ed401583d21ef2009c01301322012009c12909ca4f843e287131026190a005c795194615c454d4003803a004c00580150e021c1c00f86a30042004c9a180150e0e1c0435186d10d9e005c0018dc3012636f2010c0f91205007e00e800b0d9e14640c8853c803b0124009c00b0322007400b80090016005436887090e021b3c38386d30506013402782d10612004c0c38d731aea0ac413e801f008a1ce424d401d802e002400580150da21aec38486cf0e0e1b4c07a818b05060604040873b009a007402982d1003e03bc02f82f5054218dc10a807d090217cc32b8003012a36ba00fc707002a1c2416886d10e021b3c0228d731aea35dc00085c905622ca2009c00b0da6061409d400b8046022400586cf002614642ce853680171b4420e8013004a008c00580210da21b3c00f40218056361435c86cf0d7a00840478541058a06240798d77008235aa010c0290042129c24f8db91b624ba43329168804300ac6c284d309aa00546d280630d0e00d46dc8db70042039c3158daa806b00543808707272900a602d8016804b008c6e280170da2116c01f40238d9e1b4420e8d59003f0024292401380160054a94400b802e1b44009950d0016004c6af84571ac1004e00580132a2a36cc0508dc280271b74014800b00261b44367801f0006370a00fc01304ea007c15489690da21b3c00180151b52364c1558da2803f09d400a800b003e369c00987090e021c1c01183cb070242ac16480351b52364c6d1803d05aa54943db875300f60394a0282cb1b6d008e13a8015003e004c36887090d9e1c1c3698023215605341c2836700760a540048035004a042416880670d1e01846318d731b1a0f340ba81c51b01019e00a8d751af605d40e2816d1b05018614c8759101a00f422e868f11d602fc2b389488077005400580631b5236b46bf81e3039201846e3402384ea0054005801f1b4e004c3848707059200d46d48d931b46008ca02806125d2371c98d8dc08047005400987090e0e09d416480351b52368c16a801f1b2600f40058da70d721c0494081d10e9e1894475917d0d1a008c6e38269029a533a01ac6d10d9e00241bb4023802a1ae43808da91b26368c980803b0c4a371c17c863e803f09d40098d6100121b3c36880151aaa002c6af868f1a82274c36981ef01d61c243838d4f00ce4cac11c82d1059220a48558d5d029a0d9c24a8d571a960b640f181ba8027007c009800b006a008c2fd8dc31b8e01a413a8d9280d31b4401d84592a4500ee01e86d30d1a1d2c16d86d111d6522411c875919fe20342b383fa8047002c0098022806b004c6b04023a80a005a00fc013002a36a2009c01300161b4400b80a108ba0242009c00b0da2005c050950c8017002c00f80150da21b3c3698017000600ec143826d04ce008ca8a80a3095617ec00983610a82485401a813b09b6005436886bb0d9e1c1c07982a308a618f402f80870935004e36886cf000617ec255803b002e005435d87090e0e062426b84db0a6203cc86c82d103a618ec20d801300be126a011c017002a1b44011817f014605cc7a4918080cf353c2e48d5880bf00540bd8d691aca0aac6b340498d721c0438d400b9ac2005c005801f002a01240a6828702ba00cc9dc927100b5012602f80491ac200ec00f80151b52364c6c393431b8e008c16d84a7027235fa02fc00b1ac2007c00a814d095e005c00a86d1050e01bc2fd8a290066110a024c1c11b8900fe20e8db480771b3c01d400b8016358201dc5a5007605e42a0402b8d9e0122005c02b0016007c00a86cf050e09b401f80498b4a435201fc0151b5236b401e87090e021c1c6c3817303b20f340b3818900d607ca01dc6cf01fa433c2d284df0a6e12ac444402b803e364a011c6cf02fe3732005c01f0e0200346b08d93007a36b400a8da90e1216941f88d87079a00ac6de800b004500ae01b86d1218e36dc00b841103be30ca014c015050d008e0ec80151b520b640718dbd00b601ec0e68757094a12743dd8dc71b821ed444c8da28017358401e80151b520b6436887090e021c1c6c381d9004612746e0882907fe35c4354800b0089008e6b080151b52038c01d81ce803f005436886bb0d721c0438386d3003e017c8ea87d704ea181401f802b02ee1904154829b004636f46e08d611b523664034849d01c60b5c014871f1b5a08a46c381d9079a02a2014c01f04ea1ae435d805f23aa181400486cf0eda00a436986d1007e00ac3eb870702ee19040118d61057a35c46cc80151b520b5c6de8dc1093a1c6415a8dc51b0e076c01d815080471b3c011403f8e02007c13a86b90d76017c8ea86050d9e00243b68029095e1a1417d871f018e167426f40298d8a210a011c6d10eca0a5200fc017013a007c0118d6104661aec35c870104ea00a430092fb0e3500a66cc803f002a36a436786d302c235fc01485410b4a361c0b68857015e13ea014c0151b52366416b80e300c61c24380870702ce06240c7820d00ee01146c38dad0e9e04140eb87190ee6070c6e28859093e) (ReplayFast.packedGroup 5 0xac4796400f8ac6292a005c00f0506003c125837d0a6a003c00c85a50e5e002c012841d002100961d5943a802300642ce800f04ea1cbc29a852f0052002c00b837d004a278c00886190c1e01444dc80de802314d41be813b0a5e1b8c2ce888709c2169400b81e705e21e9403a8ea71fa642440088f30804b0df429a813b0a5e00642ce8029002e00946ff8f9b089e3e8a012c0190b3a49bc257802509aa0c42012c01b004a005a014d26f095e0082012c8050c3218b200cc52f00320ce408e80208033005c120824b001f003c18d800f003214d4371872f019a162409b8065004a16a41ec83ab0bed006600b852f0a6a00a400c802d0e76110420f828b0b3a136c34d926e8053049c06a40259c8a1cbc0cd80d524de12bc25c8285083a0a2c00b400f80361b8c01c82c70a5e003c0148e45006e14cc0124037836600e4163800f007500a600d8082801f0df400d8039001e03d401b85350a5e0b1c00480290e16013c038402981f203d409080170a6a0324063801b0dc60df40ee81a30042009409d94eb05220e1c3ca8aa1154a277c5338029153100f683e845120f100de03f841d0c9e511a007c0c90a5e003c010841d007214bc0078003002e14d4163801b00120df414585a50426034409d81ad070e0e4406c81630c6a0bc43ca80368077035420b93d2807314bc29a804d0072000e00d86e30e5e06e41c38002807314bc29a804d001e107400b802b00720a2c08e8338801f006c371872f070e003c001c003050d00e600b804d083a0a2c010c6e306fa0e1c0104037822e00dc30c8336806b14d400d875e80571674079834109b5000e0018084804f000c02b4025800606f2011c0030b8900860018118803f000c1ef401d80061d9a00ac0030571002e00182c280130024005944a80130e44004400b86fa4e0c005818d0011002e004800b0e4a008400f801d002a100456a4015804a00740048023003e002c197800d09262c1c9f084e50029009600e801f001a0024005852f09262c4a00ec01d0012007c04c8c4f004601e4012852f270a00240108133065e0c0437181490dc2009c65184c500561f2441d819506b214142148257231633a2015c7df10b60f441298694804f04a4272813c804b008401293a917a5009600e801f0132313c18088931821007e00480270779007600180090e4a009c005801d003e348c08d8b18803f00740118009004a00ac29781af1d22007a015c0090e4a002c0158401163900ae0048099189e01e400584630a7252a4589802916350096001800900421c940058ad502362f6200ec0230012009c01080790e4a1b8c0128bd5003a2f64180846317ae)) (q (ReplayFast.packedGroup 4 0x56841904105623cf2009cf3720fe0ac481d400f801e405480e844d2019003e007901108a2402a007c45708964062003c0070dc601641c38026800f001c1be853500ba43d4002859f0162072a003c535000a14bc87a815f118a167c2c480030016006c00f80150806031c87a81a51dda151c20e809906fa01749dc801700121b8c00e8995070e22fc141827d0c8e056c1508007001e1c141d38013098a06c2003c09b000e037c3098050802b005c20f80530029007e002859f0a6a000c87a801b118a52ac297815f003b005c00ac37d027604043af400587220e1c371872f0189000e1c38003002a14d42ce926f0dc61cbc1be813b095e167444385a5000a043c00e870b00a9007600e88e909b500161be813b00364f3405380c48007005429785350166002c371859d110e49bc00280991372199c01191a5000500561c386e30b3a49bc2578015003e002c44380050b4a14bc32e802b23f24594001401f9182181c0799440802b002c371859d110e49bc00285a50a5e14d400d84e1002a009401a8521003e0e4440283010615007e2ce926f0dc6221c005837d0d323e3400f83ac804b002c00d8292802b002c2ce926f095e0df41c883ad002a1a645e54013961e2c54565801315ad00667c28f8902fa3e4a002c4af01fe0f0c0024011a06a) (q (ReplayFast.packedGroup 3 0x22741db80010dce0062004c535050601340038003002e002c008800f00121304009908320823cf400a84bf04fa085c82c4015800e000c2458117214e098c0a740138016005c260800700061b9c2268433029e054c08b4009801e005c00180070a6a013414180110016006c00481312129003e297800b0036002400b8003000e14d40268283002200142cf800f002600f40988283009a005c7989039212203a41c3827d02c6414c1a481d70085004e22b84c108963ce481f9081092212fc10b827d20ad0046009801108ae112c79c903f05624202008c03d0022114479882b12071004e0098015089a41ec81b82b11e5d) (ReplayFast.packedGroup 2 0x6804b002e000c0038001051600142c4852f0041000600285890a6a1cec00081271329000600485350506013400380050b3e000c00b852f00160df497d94e9246a17849e18387072209f43fa80330062102486185490162177c0e582a1005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32234 : (runProg 6 (evenMask 217) (s32234,get4 s32234 0) p32234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h79 h84 h92 h93 h100 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32234 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,Z7404,(R u1 Z4 1)⟩,⟨Z798,Z4796,Z798,Z798⟩,⟨(R u65 Z1694 65),(R (R Z5540 u93 93) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6747,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z189 u100 100),Z3868,(R Z7716 u116 116),(R Z189 u100 100)⟩,⟨(R u84 Z1008 84),(R Z4995 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1923,(R (R Z5669 u100 100) u106 106),Z1923,Z1923⟩,⟨(R u127 Z2868 127),(R Z6827 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z386,(R Z4266 u100 100),Z386,Z386⟩,⟨Z1197,(R Z5265 u102 102),Z1197,Z1197⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5777 u106 106),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3200 126),Z6937,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z583,(R Z4532 u102 102),Z583,Z583⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5395,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2428,Z6294,Z2428,Z2428⟩,⟨Z3443,Z7084,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3754,Z7492,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4851 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5578 u93 93),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2689 u20 20),Z6765,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z271,(R Z3996 u93 93),Z7824,Z271⟩,⟨Z1072,(R Z5016 u106 106),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5705 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2925 u116 116),Z6857,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z440,(R Z4316 u93 93),Z440,Z440⟩,⟨Z1223,Z5290,Z1223,Z1223⟩,⟨(R u108 Z2225 108),Z5820,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6980 u116 116),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4584 u106 106),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5433 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2489,Z6466,Z2489,Z2489⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R Z7559 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z4894,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1813 u100 100),(R Z5610 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2770 u125 125),Z6787,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4036,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R Z5196 u100 100),Z1118,Z1118⟩,⟨Z2036,(R Z5730 u102 102),Z2036,Z2036⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4379 u93 93) u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1288,(R (R Z5330 u93 93) u106 106),Z1288,Z1288⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),Z5860,(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨Z3323,Z7037,Z3323,Z3323⟩⟩,⟨⟨Z684,Z4674,Z684,Z684⟩,⟨(R Z1579 u63 63),(R Z5464 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),(R Z6666 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7227,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7641 u116 116),Z88⟩,⟨(R Z942 u20 20),Z4949,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1842 u44 44),Z5648,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2850 u63 63),Z6807,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R Z5236 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5758 u106 106),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3034 57),Z6903,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z543,(R (R Z4472 u100 100) u102 102),Z543,Z543⟩,⟨(R u92 Z1372 92),(R Z5367 u102 102),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6022 u116 116),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3376,Z7060,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4743,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,Z5491,Z1640,Z1640⟩,⟨Z2613,Z6726,Z2613,Z2613⟩,⟨Z3615,(R Z7290 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z7454,(R u1 Z12 1)⟩,⟨Z804,(R (R Z4816 u93 93) u106 106),Z804,Z804⟩,⟨(R u65 Z1701 65),(R (R Z5545 u93 93) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6751,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3931 u102 102),Z7777,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5003 u102 102),Z1023,Z1023⟩,⟨(R u46 Z1929 46),(R Z5683 u100 100),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2884,Z6832,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z5270 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R Z5783 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3206 126),Z6941,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4547 u102 102),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5406,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u127 Z2435 127),Z6354,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3449,(R Z7105 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7510 u116 116),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4862 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z5593 u100 100),Z1765,Z1765⟩,⟨Z2738,Z6770,Z2738,Z2738⟩⟩,⟨⟨(R Z295 u102 102),(R Z4007 u102 102),(R Z7840 u116 116),(R Z295 u102 102)⟩,⟨Z1076,Z5021,Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R (R Z5712 u102 102) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2929 u116 116),Z6862,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z456,(R Z4327 u102 102),Z456,Z456⟩,⟨(R u84 Z1227 84),Z5301,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2233,Z5828,Z2233,Z2233⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7004,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z652,Z4615,Z652,Z652⟩,⟨(R u126 Z1545 126),(R Z5447 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2504 u110 110),(R Z6526 u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3521,(R Z7165 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3805,Z7572,(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4921,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1817,(R Z5614 u106 106),Z1817,Z1817⟩,⟨(R u126 Z2807 126),Z6792,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4058,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,Z5203,Z1124,Z1124⟩,⟨Z2047,(R Z5735 u102 102),Z2047,Z2047⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z503,(R Z4400 u93 93),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5342 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),Z5958,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3335,Z7042,Z3335,Z3335⟩⟩,⟨⟨Z695,Z4696,Z695,Z695⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5468 u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2576,Z6713,Z2576,Z2576⟩,⟨Z3572,Z7239,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R Z7658 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z4959,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,(R (R Z5655 u100 100) u102 102),Z1879,Z1879⟩,⟨Z2854,Z6812,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z343 7),Z4204,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5248 u100 100) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5763 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6910,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z547,(R Z4490 u100 100),Z547,Z547⟩,⟨(R u92 Z1376 92),(R Z5373 u106 106),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6058,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3385,Z7067,Z3385,Z3385⟩⟩,⟨⟨Z758,Z4749,Z758,Z758⟩,⟨Z1646,(R (R Z5511 u93 93) u106 106),Z1646,Z1646⟩,⟨Z2632,Z6731,Z2632,Z2632⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R Z7466 u116 116),(R u1 Z16 1)⟩,⟨(R Z808 u79 79),(R (R Z4838 u100 100) u102 102),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1723,(R Z5559 u93 93),Z1723,Z1723⟩,⟨Z2671,Z6756,Z2671,Z2671⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3966,(R Z7801 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,(R Z5007 u102 102),Z1038,Z1038⟩,⟨Z1937,(R Z5690 u100 100),Z1937,Z1937⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6837 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4286,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R Z5275 u106 106),Z1212,Z1212⟩,⟨(R Z2213 u44 44),Z5792,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 Z3247 127),Z6952,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z4560 u106 106),(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5415,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u127 Z2444 127),Z6374,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3472,Z7121,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,Z7532,(R u65 Z32 65)⟩,⟨Z859,Z4868,Z859,Z859⟩,⟨Z1787,(R Z5601 u102 102),Z1787,Z1787⟩,⟨Z2748,Z6774,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z304 7),Z4014,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5032,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5717 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6867 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4342,Z472,Z472⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2275 108),Z5838,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u126 Z3304 126),(R Z7014 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z657,Z4632,Z657,Z657⟩,⟨Z1554,(R (R Z5454 u102 102) u106 106),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z6606,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7194,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,Z7609,(R u65 Z64 65)⟩,⟨Z908,Z4932,Z908,Z908⟩,⟨Z1824,Z5627,Z1824,Z1824⟩,⟨(R Z2821 u102 102),Z6797,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4078 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,(R Z5211 u102 102),Z1128,Z1128⟩,⟨Z2055,(R Z5741 u102 102),Z2055,Z2055⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6894,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z518,(R Z4424 u100 100),Z518,Z518⟩,⟨Z1355,(R Z5355 u100 100),Z1355,Z1355⟩,⟨Z2336,Z5978,Z2336,Z2336⟩,⟨Z3352,Z7048,Z3352,Z3352⟩⟩,⟨⟨(R Z703 u110 110),Z4716,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5478,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6717,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3591,Z7269,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,Z7672,(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z4971 u93 93),Z969,Z969⟩,⟨Z1897,(R (R Z5659 u100 100) u102 102),Z1897,Z1897⟩,⟨Z2858,Z6817,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),Z4220,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5255 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z5768 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4513 u102 102) u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1384,(R Z5377 u106 106),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6094 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3417,Z7071,Z3417,Z3417⟩⟩,⟨⟨Z777,Z4776,Z777,Z777⟩,⟨Z1656,(R (R Z5529 u93 93) u100 100),Z1656,Z1656⟩,⟨Z2651,Z6737,Z2651,Z2651⟩,⟨Z3644,Z7308,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7472 u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4844 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1734,(R Z5569 u93 93),Z1734,Z1734⟩,⟨Z2678,Z6761,Z2678,Z2678⟩⟩,⟨⟨Z267,Z3986,Z7816,Z267⟩,⟨Z1049,(R Z5012 u106 106),Z1049,Z1049⟩,⟨(R u7 Z1986 7),(R Z5698 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2907,Z6850,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),Z5286,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2220 108),Z5808,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u127 Z3257 127),Z6963,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z621,(R Z4570 u106 106),Z621,Z621⟩,⟨Z1458,(R Z5423 u93 93),Z1458,Z1458⟩,⟨(R u46 Z2469 46),(R Z6442 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3498,Z7147,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R Z7544 u116 116),(R u1 Z36 1)⟩,⟨Z882,Z4881,Z882,Z882⟩,⟨Z1791,(R Z5605 u102 102),Z1791,Z1791⟩,⟨Z2764,Z6782,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z310 7),Z4026,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,Z5042,Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z5726 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),(R Z6876 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z488 u106 106),Z4356,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1265 121),Z5324,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),Z5853,(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨Z3318,(R Z7020 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨Z1559,(R Z5458 u102 102),Z1559,Z1559⟩,⟨(R u121 Z2542 121),Z6626,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3548,Z7203,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R Z7625 u116 116),(R u65 Z68 65)⟩,⟨Z935,Z4944,Z935,Z935⟩,⟨Z1831,Z5635,Z1831,Z1831⟩,⟨Z2829,Z6803,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),Z4088,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z5224 u93 93) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5748 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z3021 57),(R Z6899 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4450,Z529,Z529⟩,⟨(R Z1365 u28 28),(R (R Z5363 u102 102) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5998,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3359,Z7054,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4738,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,Z5484,Z1635,Z1635⟩,⟨(R Z2608 u116 116),Z6722,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3609,Z7275,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,Z3862,Z7705,Z163⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4983,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1919 u102 102),(R (R Z5665 u100 100) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2863,Z6822,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),Z4248,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5261 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u106 106),(R Z5772 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6924,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4520 u102 102),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1393,Z5382,Z1393,Z1393⟩,⟨Z2423,(R Z6162 u116 116),Z2423,Z2423⟩,⟨Z3427,Z7076,Z3427,Z3427⟩⟩,⟨⟨Z783,(R Z4789 u106 106),Z783,Z783⟩,⟨(R u1 Z1668 1),(R (R Z5535 u93 93) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2657,Z6742,Z2657,Z2657⟩,⟨Z3651,Z7332,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7416,(R u1 Z5 1)⟩,⟨Z799,Z4797,Z799,Z799⟩,⟨(R u65 Z1695 65),(R (R Z5542 u93 93) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6748,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z194,Z3875,(R Z7725 u116 116),Z194⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4997 u100 100),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1925,(R (R Z5670 u100 100) u106 106),Z1925,Z1925⟩,⟨(R u127 Z2869 127),Z6828,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z387,(R Z4268 u100 100),Z387,Z387⟩,⟨Z1198,(R Z5266 u102 102),Z1198,Z1198⟩,⟨Z2189,(R Z5779 u106 106),Z2189,Z2189⟩,⟨(R u126 Z3201 126),Z6938,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4535 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u92 Z1427 92),Z5398,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2429,Z6306,Z2429,Z2429⟩,⟨Z3445,Z7088,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,Z7503,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4854 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5587 u100 100) u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2692 u20 20),Z6766,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z287,Z3998,(R Z7825 u116 116),Z287⟩,⟨(R Z1073 u93 93),(R Z5017 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1995 7),(R (R Z5709 u102 102) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2926 u116 116),Z6858,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z446,Z4318,Z446,Z446⟩,⟨Z1224,Z5295,Z1224,Z1224⟩,⟨Z2226,Z5824,Z2226,Z2226⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6983,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4590,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1541 126),Z5435,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2497 108),(R Z6486 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3506,(R Z7156 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R Z7564 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z4895,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1814 u100 100),(R Z5611 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2771 u125 125),Z6788,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4038,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,(R Z5197 u102 102),Z1119,Z1119⟩,⟨Z2041,(R Z5732 u102 102),Z2041,Z2041⟩,⟨(R u121 Z2956 121),Z6886,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R (R Z4380 u93 93) u102 102),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5335 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5863,Z2295,Z2295⟩,⟨Z3325,Z7038,Z3325,Z3325⟩⟩,⟨⟨Z686,Z4676,Z686,Z686⟩,⟨(R u127 Z1586 127),(R Z5465 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2551 121),(R Z6682 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7232,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,Z7642,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4950,Z943,Z943⟩,⟨(R Z1844 u44 44),Z5650,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2851 u63 63),Z6809,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4192,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5237 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5759 u106 106),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6905,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4474 u100 100) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u92 Z1373 92),(R Z5368 u102 102),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6030,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),Z4745,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1642,Z5496,Z1642,Z1642⟩,⟨Z2619,Z6728,Z2619,Z2619⟩,⟨Z3616,Z7293,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,Z7461,(R u1 Z13 1)⟩,⟨(R Z805 u79 79),(R Z4818 u93 93),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5546 u93 93) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6752,Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3935 u106 106),(R Z7780 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z5004 u102 102),Z1025,Z1025⟩,⟨Z1931,(R Z5684 u100 100),Z1931,Z1931⟩,⟨Z2885,Z6833,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z402 1),(R Z4275 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1207 u20 20),(R Z5271 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2208,(R Z5786 u106 106),Z2208,Z2208⟩,⟨(R u126 Z3208 126),Z6943,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4548 u102 102),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5408,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2438,Z6358,Z2438,Z2438⟩,⟨Z3469,Z7107,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7513,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4863 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,(R (R Z5598 u102 102) u106 106),Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),Z6771,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4010 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R (R Z5713 u102 102) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2930 u116 116),Z6863,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z459,(R Z4328 u102 102),Z459,Z459⟩,⟨Z1228,Z5304,Z1228,Z1228⟩,⟨Z2235,Z5829,Z2235,Z2235⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7007 u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z653,Z4616,Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5449 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,Z6570,Z2507,Z2507⟩,⟨Z3522,(R Z7170 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,Z7577,(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4926 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,(R Z5615 u106 106),Z1819,Z1819⟩,⟨(R u126 Z2809 126),Z6793,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4060,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z5205,Z1125,Z1125⟩,⟨Z2048,(R Z5736 u102 102),Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z512,(R Z4404 u93 93),Z512,Z512⟩,⟨(R u92 Z1328 92),Z5344,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2310,Z5962,Z2310,Z2310⟩,⟨Z3339,Z7044,Z3339,Z3339⟩⟩,⟨⟨(R Z700 u110 110),Z4700,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1606,(R Z5469 u106 106),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z6714,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3575,Z7258,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3840,Z7667,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z4961,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,(R (R Z5656 u100 100) u102 102),Z1885,Z1885⟩,⟨Z2855,Z6813,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z344 7),(R Z4210 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5250 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R Z5764 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z6915 u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z548,(R Z4496 u100 100),Z548,Z548⟩,⟨(R u92 Z1377 92),(R Z5374 u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6070,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3386,Z7068,Z3386,Z3386⟩⟩,⟨⟨Z769,Z4768,Z769,Z769⟩,⟨(R u92 Z1649 92),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2634,Z6732,Z2634,Z2634⟩,⟨Z3632,Z7300,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7468,(R u1 Z17 1)⟩,⟨(R Z809 u79 79),(R (R Z4839 u100 100) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1724,(R Z5562 u93 93),Z1724,Z1724⟩,⟨Z2672,Z6757,Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3976,Z7809,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z5008 u102 102),Z1041,Z1041⟩,⟨Z1977,(R Z5693 u100 100),Z1977,Z1977⟩,⟨(R (R Z2900 u54 54) u64 64),Z6838,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4292,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5277,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2214 u44 44),Z5793,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),Z6953,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R Z4562 u106 106),Z599,Z599⟩,⟨(R u92 Z1439 92),(R (R Z5419 u93 93) u100 100),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2449 u79 79),(R Z6394 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3489,(R Z7126 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7533,(R u65 Z33 65)⟩,⟨Z864,Z4872,Z864,Z864⟩,⟨Z1788,(R Z5602 u102 102),Z1788,Z1788⟩,⟨Z2757,(R Z6777 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5033,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5720 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6868,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R u57 Z1245 57),(R Z5315 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2278 108),Z5840,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u126 Z3305 126),Z7015,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4634,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1555,(R Z5455 u102 102),Z1555,Z1555⟩,⟨(R u121 Z2535 121),Z6610,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,Z7195,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R Z7610 u116 116),(R u65 Z65 65)⟩,⟨Z910,(R Z4940 u100 100),Z910,Z910⟩,⟨Z1825,Z5628,Z1825,Z1825⟩,⟨Z2825,Z6798,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4080 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5212 u106 106),Z1129,Z1129⟩,⟨Z2064,(R Z5744 u102 102),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6895,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z519,(R Z4430 u106 106),Z519,Z519⟩,⟨Z1358,(R Z5357 u100 100),Z1358,Z1358⟩,⟨Z2339,Z5982,Z2339,Z2339⟩,⟨Z3353,Z7050,Z3353,Z3353⟩⟩,⟨⟨(R Z704 u110 110),Z4721,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2592,Z6718,Z2592,Z2592⟩,⟨Z3593,(R Z7270 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z7698,Z141⟩,⟨(R u84 Z997 84),(R Z4974 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1908,(R (R Z5660 u100 100) u102 102),Z1908,Z1908⟩,⟨(R u127 Z2859 127),Z6818,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4236,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5258 u102 102) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z5769 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z6920,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4514 u102 102) u106 106),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1385,(R Z5378 u106 106),Z1385,Z1385⟩,⟨(R u46 Z2370 46),Z6114,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3422,Z7073,Z3422,Z3422⟩⟩,⟨⟨Z779,Z4782,Z779,Z779⟩,⟨Z1659,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1659,Z1659⟩,⟨Z2652,Z6739,Z2652,Z2652⟩,⟨Z3645,Z7309,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7477 u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4845 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1735,(R Z5572 u93 93),Z1735,Z1735⟩,⟨Z2680,(R Z6762 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z268,Z3988,(R Z7817 u116 116),Z268⟩,⟨Z1053,(R Z5013 u106 106),Z1053,Z1053⟩,⟨(R u7 Z1987 7),(R Z5699 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,Z6851,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z430 65),Z4304,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5287,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),Z5811,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6971,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z625,(R Z4571 u106 106),Z625,Z625⟩,⟨Z1461,(R Z5425 u93 93),Z1461,Z1461⟩,⟨(R (R Z2479 u44 44) u64 64),Z6446,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3500,(R Z7150 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,Z7547,(R u1 Z37 1)⟩,⟨Z884,Z4889,Z884,Z884⟩,⟨Z1803,(R Z5606 u102 102),Z1803,Z1803⟩,⟨(R Z2766 u125 125),Z6784,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4028,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1107,Z5045,Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R Z5727 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),(R Z6881 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z489 u106 106),Z4360,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 Z1276 121),(R Z5327 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5854,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3319,(R Z7025 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z680,Z4662,Z680,Z680⟩,⟨Z1564,(R Z5459 u102 102),Z1564,Z1564⟩,⟨(R u121 Z2544 121),Z6634,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,Z7204,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,Z7634,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z4945,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,Z5638,Z1834,Z1834⟩,⟨(R Z2847 u63 63),(R Z6804 u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z336 7),Z4092,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5225 u93 93) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5750 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4452,Z535,Z535⟩,⟨(R u92 Z1368 92),(R Z5364 u102 102),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6002,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z4739 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1637 92),Z5485,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2610 u116 116),Z6723,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3611,(R Z7276 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,Z7707,(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z4986,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1920 u102 102),(R (R Z5666 u100 100) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2864,Z6823,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),Z4256,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R Z5262 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2141 46),(R Z5774 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6925,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4524 u102 102),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1421 92),Z5390,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2425 u63 63),Z6190,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3428,Z7077,Z3428,Z3428⟩⟩,⟨⟨Z795,Z4791,Z795,Z795⟩,⟨(R u1 Z1672 1),(R (R Z5536 u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6743,Z2658,Z2658⟩,⟨Z3656,Z7334,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,Z7418,(R u1 Z6 1)⟩,⟨Z800,Z4805,Z800,Z800⟩,⟨(R u65 Z1698 65),(R (R Z5543 u93 93) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6749,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z7769,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4999 u100 100),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u46 Z1926 46),(R Z5672 u100 100),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2874,Z6830,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z389 1),(R Z4271 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,(R Z5268 u106 106),Z1202,Z1202⟩,⟨Z2200,(R Z5780 u106 106),Z2200,Z2200⟩,⟨(R u126 Z3203 126),Z6939,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u92 Z586 92),(R Z4540 u102 102),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5403,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u127 Z2430 127),Z6318,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3446,(R Z7093 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,Z7504,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4857 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5588 u100 100) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2719,Z6767,Z2719,Z2719⟩⟩,⟨⟨Z290,(R Z4004 u100 100),(R Z7830 u116 116),Z290⟩,⟨(R Z1074 u93 93),(R Z5018 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z5710 u102 102) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2927 u116 116),Z6860,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z452,(R Z4322 u100 100),Z452,Z452⟩,⟨(R u84 Z1225 84),Z5298,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6990 u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z650 u93 93),Z4592,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),(R (R Z5443 u100 100) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2498 108),Z6502,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3517,Z7158,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3801,Z7569,(R u1 Z42 1)⟩,⟨Z897,Z4899,Z897,Z897⟩,⟨(R Z1815 u100 100),(R Z5612 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2800 126),Z6790,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5198 u106 106),Z1121,Z1121⟩,⟨Z2042,(R Z5733 u102 102),Z2042,Z2042⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,(R (R Z4383 u93 93) u106 106),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5337 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2300 46),Z5866,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3326,Z7040,Z3326,Z3326⟩⟩,⟨⟨Z689,Z4686,Z689,Z689⟩,⟨(R u127 Z1588 127),(R Z5466 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2556,(R Z6702 u116 116),Z2556,Z2556⟩,⟨Z3569,Z7235,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7653,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R Z4955 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R (R (R Z5653 u100 100) u102 102) u106 106),Z1871,Z1871⟩,⟨Z2852,Z6810,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z341 7),Z4196,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5761 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6906,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4476 u100 100) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u92 Z1374 92),(R Z5369 u102 102),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6046,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4746,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1643 92),Z5500,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2620,(R Z6729 u116 116),Z2620,Z2620⟩,⟨Z3617,Z7295,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7463,(R u1 Z14 1)⟩,⟨(R Z806 u79 79),(R Z4828 u106 106),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5547 u93 93) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6753,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3947,Z7798,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R Z5005 u102 102),Z1028,Z1028⟩,⟨(R u46 Z1933 46),(R Z5688 u100 100),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2888,Z6834,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z415 65),(R Z4276 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),(R Z5272 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2210 u44 44),Z5790,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6944 u116 116),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4555 u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5409,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u127 Z2439 127),Z6366,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3470,Z7109,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,Z7516,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4865 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z5599 u102 102),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),Z6772,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4011 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1079,Z5030,Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R (R Z5714 u102 102) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z6864,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z460,(R Z4330 u106 106),Z460,Z460⟩,⟨Z1232,Z5305,Z1232,Z1232⟩,⟨Z2241,Z5833,Z2241,Z2241⟩,⟨(R u126 Z3301 126),Z7009,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨(R Z1547 u93 93),(R Z5450 u100 100),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2509 57),(R Z6594 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7176,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3809,Z7598,(R u65 Z62 65)⟩,⟨(R u84 Z905 84),(R Z4927 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1821,Z5617,Z1821,Z1821⟩,⟨(R u126 Z2813 126),Z6794,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4064,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,Z5206,Z1126,Z1126⟩,⟨Z2052,(R Z5738 u102 102),Z2052,Z2052⟩,⟨(R (R u121 Z2964 121) u125 125),Z6892,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z514,(R Z4412 u93 93),Z514,Z514⟩,⟨Z1339,(R (R Z5352 u100 100) u102 102),Z1339,Z1339⟩,⟨Z2332,Z5970,Z2332,Z2332⟩,⟨Z3341,Z7045,Z3341,Z3341⟩⟩,⟨⟨(R Z701 u110 110),Z4702,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1614,(R Z5470 u106 106),Z1614,Z1614⟩,⟨(R (R Z2582 u54 54) u58 58),Z6715,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3579,Z7265,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,Z7668,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4968 u93 93) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1893,(R (R Z5657 u100 100) u102 102),Z1893,Z1893⟩,⟨(R u127 Z2856 127),Z6815,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4212 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5251 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5765 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6917,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z551,(R Z4504 u100 100),Z551,Z551⟩,⟨Z1378,(R Z5375 u106 106),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6074,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3388,Z7069,Z3388,Z3388⟩⟩,⟨⟨Z770,(R Z4773 u102 102),Z770,Z770⟩,⟨(R u92 Z1650 92),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2635,Z6733,Z2635,Z2635⟩,⟨Z3633,Z7302,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7469,(R u1 Z18 1)⟩,⟨Z811,(R Z4841 u100 100),Z811,Z811⟩,⟨Z1726,(R Z5563 u93 93),Z1726,Z1726⟩,⟨Z2674,Z6758,Z2674,Z2674⟩⟩,⟨⟨Z247,Z3982,(R Z7810 u116 116),Z247⟩,⟨Z1044,(R Z5009 u102 102),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z5695 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6848,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5282,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2217 108),Z5794,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3255 127),(R Z6957 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z609,(R Z4564 u106 106),Z609,Z609⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5420 u93 93) u102 102),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2454,Z6418,Z2454,Z2454⟩,⟨Z3491,Z7145,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7539,(R u65 Z34 65)⟩,⟨Z873,Z4878,Z873,Z873⟩,⟨Z1789,(R Z5603 u102 102),Z1789,Z1789⟩,⟨Z2758,Z6780,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4020,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5034,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5722 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6871,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨(R u57 Z1248 57),(R Z5316 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2287 108),Z5844,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3306 126),Z7016,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z663,Z4636,Z663,Z663⟩,⟨Z1556,(R Z5456 u102 102),Z1556,Z1556⟩,⟨(R u121 Z2538 121),Z6618,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3546,Z7197,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,Z7613,(R u65 Z66 65)⟩,⟨Z915,(R Z4941 u102 102),Z915,Z915⟩,⟨Z1828,Z5629,Z1828,Z1828⟩,⟨Z2826,Z6799,Z2826,Z2826⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4082 u106 106),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1132 7),Z5214,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,(R Z5745 u102 102),Z2076,Z2076⟩,⟨Z3018,Z6896,Z3018,Z3018⟩⟩,⟨⟨Z522,(R Z4431 u106 106),Z522,Z522⟩,⟨(R Z1363 u28 28),(R Z5358 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5986,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,(R Z7051 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4724,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5482,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6719,Z2596,Z2596⟩,⟨Z3594,Z7272,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z156,Z3860,Z7699,Z156⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4980 u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1911,(R (R Z5661 u100 100) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2860 127),Z6820,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4239,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5259 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),(R Z5770 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨Z577,(R (R Z4515 u102 102) u106 106),Z577,Z577⟩,⟨Z1386,(R Z5379 u106 106),Z1386,Z1386⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,⟨Z3424,Z7074,Z3424,Z3424⟩⟩,⟨⟨Z780,(R Z4787 u100 100),Z780,Z780⟩,⟨(R u1 Z1663 1),(R (R Z5533 u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2655,Z6740,Z2655,Z2655⟩,⟨Z3647,Z7320,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3742,(R Z7481 u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R Z4849 u102 102) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5573 u93 93),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2683,Z6763,Z2683,Z2683⟩⟩,⟨⟨Z269,Z3990,Z7818,Z269⟩,⟨Z1056,(R Z5014 u106 106),Z1056,Z1056⟩,⟨(R u7 Z1990 7),(R Z5700 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2920,(R Z6854 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),Z5288,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2223 108),Z5818,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6973,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z632,(R Z4576 u106 106),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5431 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2485 108),Z6450,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,Z7549,(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4891,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1805,(R Z5608 u106 106),Z1805,Z1805⟩,⟨(R Z2767 u125 125),Z6785,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4030,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5048,Z1108,Z1108⟩,⟨Z2030,(R Z5728 u102 102),Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z6883 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4364,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),(R (R Z5328 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z5855,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨Z3321,(R Z7029 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z681,Z4666,Z681,Z681⟩,⟨Z1574,(R Z5460 u102 102),Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R Z6646 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z7213 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,Z7636,(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4946,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1837,Z5644,Z1837,Z1837⟩,⟨Z2848,Z6805,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z337 7),Z4100,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5227 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u102 102),(R Z5753 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3032 57),Z6901,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4464,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u92 Z1369 92),(R Z5365 u102 102),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2347 u125 125),Z6006,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z7057,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4740 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1638 92),Z5486,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2611,Z6724,Z2611,Z2611⟩,⟨Z3613,(R Z7281 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3864,(R Z7710 u116 116),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4991 u100 100) u102 102),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R Z1921 u102 102),(R (R Z5667 u100 100) u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u127 Z2865 127),Z6824,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4260 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5263 u102 102),Z1182,Z1182⟩,⟨(R u46 Z2143 46),(R Z5775 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6927,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4528 u102 102),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5392,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2426 u63 63),Z6202,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3430,(R Z7080 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z796,Z4793,Z796,Z796⟩,⟨(R u65 Z1689 65),(R (R Z5538 u93 93) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6745,Z2659,Z2659⟩,⟨Z3658,Z7344,Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,Z7436,(R u1 Z7 1)⟩,⟨Z802,(R (R Z4815 u93 93) u102 102),Z802,Z802⟩,⟨(R u65 Z1700 65),(R (R Z5544 u93 93) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6750,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,(R Z7774 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5002 u102 102) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,(R Z5682 u100 100),Z1928,Z1928⟩,⟨Z2878,Z6831,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z396 1),(R Z4272 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R Z5269 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2206,(R Z5781 u106 106),Z2206,Z2206⟩,⟨(R u126 Z3204 126),Z6940,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4542 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5405,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u127 Z2433 127),(R Z6342 u116 116),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3447,Z7095,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,Z7506,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4860 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5592 u100 100),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨Z2735,Z6768,Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4006 u102 102),(R Z7835 u116 116),Z294⟩,⟨(R Z1075 u93 93),(R Z5019 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1997 7),(R (R Z5711 u102 102) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2928,(R Z6861 u116 116),Z2928,Z2928⟩⟩,⟨⟨Z453,(R Z4324 u100 100),Z453,Z453⟩,⟨(R u84 Z1226 84),Z5299,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2232,Z5826,Z2232,Z2232⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7001,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4604,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1544 126),(R (R Z5444 u100 100) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2499 108),Z6514,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3519,(R Z7161 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3803,Z7571,(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4901,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u100 100),(R Z5613 u106 106),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2803 126),(R Z6791 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4044,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,Z5200,Z1123,Z1123⟩,⟨Z2044,(R Z5734 u102 102),Z2044,Z2044⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z500,(R (R Z4384 u93 93) u106 106),Z500,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5340 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2302 46),Z5954,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3333,Z7041,Z3333,Z3333⟩⟩,⟨⟨Z692,Z4688,Z692,Z692⟩,⟨(R u127 Z1597 127),(R Z5467 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2560,(R Z6710 u116 116),Z2560,Z2560⟩,⟨Z3570,(R Z7236 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7654,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R Z4956 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1873,(R (R Z5654 u100 100) u102 102),Z1873,Z1873⟩,⟨(R u127 Z2853 127),Z6811,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4200 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5247 u100 100) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5762 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z6909,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,(R Z4486 u100 100),Z546,Z546⟩,⟨(R u92 Z1375 92),(R Z5370 u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6054,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3384,Z7063,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4748,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1644 92),Z5503,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2623,Z6730,Z2623,Z2623⟩,⟨Z3619,Z7296,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,Z7465,(R u1 Z15 1)⟩,⟨(R Z807 u79 79),Z4830,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1712,(R (R Z5548 u93 93) u106 106),Z1712,Z1712⟩,⟨Z2669,Z6755,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3955,Z7800,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z5006 u102 102),Z1032,Z1032⟩,⟨(R u46 Z1935 46),(R Z5689 u100 100),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2897,Z6836,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),Z4284,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z5274 u106 106),Z1210,Z1210⟩,⟨(R Z2212 u44 44),Z5791,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3246 127),Z6950,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),(R Z4556 u106 106),(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5410,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u127 Z2441 127),Z6370,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3471,Z7119,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7520 u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4866 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5600 u102 102),Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z6773,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4012 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1082,Z5031,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5715 u102 102) u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z6866,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,(R Z4331 u106 106),Z462,Z462⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2274 108),Z5835,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3302 126),Z7011,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z656 46),Z4630,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1553,(R Z5451 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6602,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,Z7191,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,Z7599,(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4929,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1822,Z5622,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z6795,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4068 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R Z5210 u100 100),Z1127,Z1127⟩,⟨Z2053,(R Z5740 u102 102),Z2053,Z2053⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6893,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z515,(R Z4416 u93 93),Z515,Z515⟩,⟨Z1341,(R (R Z5353 u100 100) u106 106),Z1341,Z1341⟩,⟨Z2334,Z5974,Z2334,Z2334⟩,⟨Z3351,Z7046,Z3351,Z3351⟩⟩,⟨⟨(R Z702 u110 110),Z4704,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5473,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6716,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,Z7267,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R Z7671 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R (R Z4969 u93 93) u106 106),Z958,Z958⟩,⟨Z1894,(R (R Z5658 u100 100) u102 102),Z1894,Z1894⟩,⟨Z2857,(R Z6816 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z362 71),(R Z4216 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5253 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2105,(R Z5766 u106 106),Z2105,Z2105⟩,⟨(R u121 Z3058 121),Z6918,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z557,(R Z4508 u100 100),Z557,Z557⟩,⟨Z1379,(R Z5376 u106 106),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6082,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3390,Z7070,Z3390,Z3390⟩⟩,⟨⟨Z773,(R Z4774 u106 106),Z773,Z773⟩,⟨Z1652,(R (R Z5527 u93 93) u100 100),Z1652,Z1652⟩,⟨Z2637,Z6735,Z2637,Z2637⟩,⟨Z3642,(R Z7305 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7471,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4843 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z5564 u93 93),Z1729,Z1729⟩,⟨Z2677,Z6759,Z2677,Z2677⟩⟩,⟨⟨Z265,Z3984,(R Z7815 u116 116),Z265⟩,⟨Z1046,(R Z5010 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5696 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6849,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4296,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,Z5285,Z1217,Z1217⟩,⟨(R u108 Z2219 108),Z5807,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3256 127),Z6962,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z620,(R Z4566 u106 106),Z620,Z620⟩,⟨(R u92 Z1443 92),(R (R Z5421 u93 93) u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2463,Z6422,Z2463,Z2463⟩,⟨Z3493,Z7146,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7541,Z35⟩,⟨Z881,Z4879,Z881,Z881⟩,⟨Z1790,(R Z5604 u102 102),Z1790,Z1790⟩,⟨Z2761,Z6781,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z308 7),Z4022,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5036,Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5725 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6872 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z487,Z4352,Z487,Z487⟩,⟨(R u57 Z1250 57),(R Z5317 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5847,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z665 46),Z4644,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,(R Z5457 u102 102),Z1558,Z1558⟩,⟨(R u121 Z2541 121),(R Z6622 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,(R Z7200 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R Z7616 u116 116),(R u65 Z67 65)⟩,⟨Z917,(R Z4942 u106 106),Z917,Z917⟩,⟨Z1830,Z5630,Z1830,Z1830⟩,⟨Z2828,Z6800,Z2828,Z2828⟩⟩,⟨⟨Z334,(R Z4084 u106 106),Z334,Z334⟩,⟨(R u7 Z1135 7),Z5219,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5747 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z523,(R Z4432 u106 106),Z523,Z523⟩,⟨(R Z1364 u28 28),(R Z5360 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5994,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,Z7053,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4734,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1633 92),Z5483,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2607 u116 116),Z6720,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3596,Z7273,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z7703 u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),(R Z4981 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1914,(R (R Z5664 u100 100) u106 106),Z1914,Z1914⟩,⟨(R u127 Z2862 127),Z6821,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4246,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z5260 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5771 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6923,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4516 u102 102) u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1387,(R Z5380 u106 106),Z1387,Z1387⟩,⟨Z2408,Z6138,Z2408,Z2408⟩,⟨Z3425,Z7075,Z3425,Z3425⟩⟩,⟨⟨Z782,(R Z4788 u102 102),Z782,Z782⟩,⟨(R u1 Z1666 1),(R (R Z5534 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6741,Z2656,Z2656⟩,⟨Z3649,Z7323,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R Z7486 u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4850 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5574 u93 93),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2688 u20 20),Z6764,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨Z270,Z3992,(R Z7821 u116 116),Z270⟩,⟨(R Z1070 u93 93),(R Z5015 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z5702 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2924,Z6856,Z2924,Z2924⟩⟩,⟨⟨Z436,Z4308,Z436,Z436⟩,⟨Z1222,Z5289,Z1222,Z1222⟩,⟨(R u108 Z2224 108),Z5819,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6975,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4583 u106 106),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5432 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z6462,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3503,Z7153,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z7550 u116 116),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z4892,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1808,(R Z5609 u106 106),Z1808,Z1808⟩,⟨(R Z2769 u125 125),Z6786,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4032,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,Z5052,Z1109,Z1109⟩,⟨Z2035,(R Z5729 u102 102),Z2035,Z2035⟩,⟨(R u121 Z2953 121),Z6884,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4376 u93 93) u100 100),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1282 u93 93),(R (R Z5329 u93 93) u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5858,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3322,(R Z7034 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z683,Z4668,Z683,Z683⟩,⟨(R Z1578 u63 63),(R Z5461 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2548 121),Z6650,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7218,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7637,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z4947,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1839 u44 44),Z5647,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2849 u63 63),Z6806,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4108,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5231 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),(R Z5755 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3033 57),Z6902,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4470 u100 100) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u92 Z1370 92),(R Z5366 u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6010,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3375,Z7059,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4741 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1639 92),Z5489,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2612 u116 116),Z6725,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3614,(R Z7285 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3866,Z7713,(R u84 Z179 84)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z4992 u100 100) u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1922 u102 102),(R (R Z5668 u100 100) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2866 127),Z6826,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4262,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R Z5264 u102 102),Z1191,Z1191⟩,⟨(R u46 Z2154 46),(R Z5776 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6934,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4530 u102 102),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u92 Z1423 92),Z5394,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2427 u63 63),(R Z6226 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3441,Z7083,Z3441,Z3441⟩⟩,⟨⟨Z797,Z4794,Z797,Z797⟩,⟨(R u65 Z1692 65),(R (R Z5539 u93 93) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),(R Z6746 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3661,Z7378,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32234 ok32234)
