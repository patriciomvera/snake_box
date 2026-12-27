import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s19875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026940568519524363) (lf 57349) (lf 57349)) (node (lf 3825524773) (lf 981896874993221696) (lf 3825524773) (lf 3825524773)) (node (lf 7449747535) (lf 6494001588452941152268) (lf 7449747535) (lf 7449747535)) (lf 3260675)) (node (node (lf 1155211) (lf 4295442456) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 9150666034429723279432) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 909808493958610964) (lf 66526426882133) (lf 66526426882133)) (lf 3391803)) (node (node (lf 1220629) (lf 8043744272225569259548) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 7969660047360073564168) (lf 35737953558553) (lf 35737953558553)) (node (lf 1603336999258325028) (lf 7010528450110397169700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 10537361557) (lf 918834384642457654) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172896167501956) (lf 855758701360300040) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856897071) (lf 7969849220534656024624) (lf 62129856897071) (lf 62129856897071)) (lf 126453166161978))) (node (node (node (lf 1138823) (lf 1117019160754192486) (lf 1138823) (lf 1138823)) (node (lf 7046897713) (lf 1053959967663112256) (lf 7046897713) (lf 7046897713)) (node (lf 6107619411) (lf 7010555458514021908492) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 7526974222789667537028) (lf 1117002666804314136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131953275027600) (lf 8855473099850629562452) (lf 131953275027600) (lf 131953275027600)) (node (lf 16711885015) (lf 7010555464011580047382) (lf 16711885015) (lf 16711885015)) (lf 3457353)) (node (node (lf 954848892909928580) (lf 918828887084367916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 7010456377123196321800) (lf 34638576050203) (lf 34638576050203)) (node (lf 135255434215590) (lf 972867685371740196) (lf 135255434215590) (lf 135255434215590)) (lf 4295163915)) (node (node (lf 12819095707) (lf 1116992771199598646) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 1071931485487415304) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454063665) (lf 1071957873766481976) (lf 62129454063665) (lf 62129454063665)) (lf 126452897726528))) (node (node (node (lf 4630683653) (lf 981870486713761816) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1117019159478976576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531272257522515988) (lf 7969903243938975268876) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162395)) (node (node (lf 1695883) (lf 1026938369496236056) (lf 1695883) (lf 1695883)) (node (lf 1387139475112755220) (lf 8855473108646722584676) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 120410684874907) (lf 82470351978518) (lf 120410684874907) (lf 120410684874907)) (lf 3490133)) (node (node (lf 963857191810515078) (lf 9150666019036560490540) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015575691422) (lf 738665112659066888) (lf 105015575691422) (lf 105015575691422)) (node (lf 66528037642313) (lf 828753595599355942) (lf 66528037642313) (lf 66528037642313)) (lf 810742494416699403)) (node (node (lf 12013854883) (lf 1116992771602710582) (lf 12013854883) (lf 12013854883)) (node (lf 118760746287240) (lf 666609715362562060) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023543) (lf 104460584615998) (lf 2023543) (lf 2023543)) (lf 1026930675263766600))) (node (node (node (lf 1122439) (lf 98960341893144) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 8486457146985404858440) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 7010510426915794632724) (lf 52232775721031) (lf 52232775721031)) (lf 3375405)) (node (node (lf 1187977) (lf 8043591149838238384156) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 6124949611188743929864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1818840) (lf 765696604417376282) (lf 1818840) (lf 1818840)) (lf 3375461)) (node (node (lf 85231410240267290920763402) (lf 98964502741044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926090784102505085681668) (lf 8191120055436793167880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071985919098699946) (lf 1071947978161831974) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 98965375664180)) (node (node (lf 1026919682631049378) (lf 117656200593466) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8634058124478159274122) (lf 6051225687487578062860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905775325369) (lf 118754235842630) (lf 136905775325369) (lf 136905775325369)) (lf 1053954470104891403)))) (node (node (node (node (lf 548869) (lf 119855223881739) (lf 548869) (lf 548869)) (node (lf 3288653833) (lf 112158642372672) (lf 3288653833) (lf 3288653833)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 1155085) (lf 116553870213144) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 954875279644983372) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882073) (lf 6272586621870053474326) (lf 66526426882073) (lf 66526426882073)) (lf 3350935)) (node (node (lf 46732801187861) (lf 1080949680932519964) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 6272568599774962565128) (lf 4362543157) (lf 4362543157)) (node (lf 125909249589412) (lf 7010555471708161441828) (lf 125909249589412) (lf 125909249589412)) (lf 3391859)) (node (node (lf 86321998758028) (lf 1035927976698921014) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 8781505937789120135176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192058063) (lf 1071953475719970864) (lf 132507192058063) (lf 132507192058063)) (lf 8456192011))) (node (node (node (lf 1335435) (lf 1117021358502264843) (lf 1335435) (lf 1335435)) (node (lf 10920940896786177097736) (lf 1026940568519524416) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 14295916691) (lf 7453313345080875483148) (lf 14295916691) (lf 14295916691)) (lf 3178773)) (node (node (lf 139275) (lf 1026932871938015256) (lf 139275) (lf 139275)) (node (lf 3557187619) (lf 1080980467258097748) (lf 3557187619) (lf 3557187619)) (node (lf 136903762026697) (lf 7010591492808599076886) (lf 136903762026697) (lf 136903762026697)) (lf 3244363)) (node (node (lf 30238247673875) (lf 1026915279751872556) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414162721943142426) (lf 693629114774667272) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66527500755045) (lf 765703200816054310) (lf 66527500755045) (lf 66527500755045)) (lf 116557292929048)) (node (node (lf 14966841503) (lf 8412634131997808754742) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 972852292208951304) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 972878681561825336) (lf 974899) (lf 974899)) (lf 131948912050187))) (node (node (node (lf 13221568645) (lf 1080949679992307736) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 128651317035072) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 8781650055176219508748) (lf 119311307530437) (lf 119311307530437)) (lf 3375389)) (node (node (lf 1433759) (lf 117656200593432) (lf 1433759) (lf 1433759)) (node (lf 101167217918116) (lf 1080989263351119972) (lf 101167217918116) (lf 101167217918116)) (node (lf 120410617757850) (lf 6272631660065350516762) (lf 120410617757850) (lf 120410617757850)) (lf 3227993)) (node (node (lf 31337759301653) (lf 8043600170231632674868) (lf 31337759301653) (lf 31337759301653)) (node (lf 5570617411) (lf 6789149491433807593480) (lf 5570617411) (lf 5570617411)) (node (lf 108807751488355205487820872) (lf 8191183122324250886182) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 1026915279751708683)) (node (node (lf 1351717) (lf 117653516058682) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 666609717644263436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523800679) (lf 1071961172301643838) (lf 8523800679) (lf 8523800679)) (lf 1035937874786959432))) (node (node (node (lf 4899151881) (lf 98964502642712) (lf 4899151881) (lf 4899151881)) (node (lf 792728653582860428) (lf 963880279876485192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 7010555462912068419604) (lf 52232641372183) (lf 52232641372183)) (lf 3522861)) (node (node (lf 1543675923) (lf 819740902544556060) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7231754255613330292744) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504023779) (lf 8191210137324945391642) (lf 15504023779) (lf 15504023779)) (lf 3506533)) (node (node (lf 120407194837147) (lf 954862085505450036) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 792708305905909768) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925293) (lf 7010555475006696325162) (lf 1925293) (lf 1925293)) (lf 963870384875814966)) (node (node (lf 1026919682631049348) (lf 136347898544186) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 42336231399437) (lf 7231817308207136849932) (lf 42336231399437) (lf 42336231399437)) (lf 16711876792) (lf 1026937269984591883)))) (node (node (node (node (lf 548883) (lf 1080989262411497483) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 1035944469373550656) (lf 7046750217) (lf 7046750217)) (node (lf 16040714443) (lf 7010528436916257636364) (lf 16040714443) (lf 16040714443)) (lf 3326217)) (node (node (lf 80999653353768227677749252) (lf 126450682822680) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 9150548947436481200212) (lf 1450033) (lf 1450033)) (node (lf 66526426767385) (lf 6493992586751244533782) (lf 66526426767385) (lf 66526426767385)) (lf 3342661)) (node (node (lf 99516339626131) (lf 8855247897879028072492) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279119897) (lf 675614715594063880) (lf 66524279119897) (lf 66524279119897)) (node (lf 57731273252903) (lf 792723701350400036) (lf 57731273252903) (lf 57731273252903)) (lf 3449251)) (node (node (lf 4228112407) (lf 918834384642506806) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 7969876220142187741192) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317913796782) (lf 855785088968278072) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 112155286831115))) (node (node (node (lf 1597603) (lf 131949851967499) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 1117012562409111616) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 855760901994168332) (lf 14698569923) (lf 14698569923)) (lf 3326229)) (node (node (lf 81605370723245044590002182) (lf 112158642372632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1035945570495938646) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 7969849206241004863510) (lf 52232909840411) (lf 52232909840411)) (lf 3178833)) (node (node (lf 47832447000599) (lf 8412616112101741101100) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823350956087) (lf 6493992579054663139336) (lf 69823350956087) (lf 69823350956087)) (node (lf 7584161895) (lf 8781415882289246978086) (lf 7584161895) (lf 7584161895)) (lf 128649974185995)) (node (node (lf 1335331) (lf 981884782781349942) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 8781623031379431981064) (lf 57729796874249) (lf 57729796874249)) (node (lf 1666396739890462770) (lf 7969876249829001691198) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060728896))) (node (node (node (lf 11074183301) (lf 900814488306286616) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 7822338331533634011208) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708356) (lf 675621313334919188) (lf 118761551708356) (lf 118761551708356)) (lf 3227943)) (node (node (lf 1140957193) (lf 125352782102552) (lf 1140957193) (lf 1140957193)) (node (lf 101167217803412) (lf 1117019159881777254) (lf 101167217803412) (lf 101167217803412)) (node (lf 12913148743045081579550) (lf 6789149501329412243482) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490139)) (node (node (lf 31337759285257) (lf 954862082686713908) (lf 31337759285257) (lf 31337759285257)) (node (lf 15235326147) (lf 7969741112153366380552) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098538) (lf 7453340380972290916390) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94566456066059)) (node (node (lf 6778429477) (lf 128649974513722) (lf 6778429477) (lf 6778429477)) (node (lf 120410282221763) (lf 6124994649384040972300) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712130791) (lf 107759119417412) (lf 16712130791) (lf 16712130791)) (lf 1080973871060746312))) (node (node (node (lf 900799099506311300) (lf 918834384642424856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 9150611991234194735176) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568621101266) (lf 828743700665794580) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3473717)) (node (node (lf 10403094675) (lf 981870486714056732) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8190984947447971807240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007331) (lf 7969903251635556663322) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 981871590655615114) (lf 8855419039062914973748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 7010591485112017682440) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876173) (lf 7231979454286396899370) (lf 1876173) (lf 1876173)) (lf 1035927978913873974)) (node (node (lf 127005875298467) (lf 981894675969933376) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 6125057699778824273932) (lf 112713566560397) (lf 112713566560397)) (lf 1040497) (lf 981902375839809622)))) (node (node (node (node (lf 1138821) (lf 125353654730852) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 116556688949312) (lf 3825508361) (lf 3825508361)) (node (lf 101553901283135817486237712) (lf 765688907835981836) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260685)) (node (node (lf 81000834017453136196747268) (lf 918844280247222296) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318457409680) (lf 981901275455766612) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564384981) (lf 747680006213517334) (lf 14564384981) (lf 14564384981)) (lf 3260743)) (node (node (lf 117108525670533) (lf 819749698637578284) (lf 117108525670533) (lf 117108525670533)) (node (lf 136901614297269) (lf 675614717875765256) (lf 136901614297269) (lf 136901614297269)) (node (lf 108203214755541699262988326) (lf 855774096133701668) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3383707)) (node (node (lf 1302679) (lf 1026920777310011446) (lf 1302679) (lf 1302679)) (node (lf 57729796874311) (lf 74772159971336) (lf 57729796874311) (lf 57729796874311)) (node (lf 1076488969238724782) (lf 882806687403638840) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 119852807749643))) (node (node (node (lf 4630585349) (lf 900805692213133336) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1080989262411497536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933972369477) (lf 999876089399001100) (lf 48933972369477) (lf 48933972369477)) (lf 3277079)) (node (node (lf 1433745) (lf 1035944469373550616) (lf 1433745) (lf 1433745)) (node (lf 1387139475112869924) (lf 1035947769519194202) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12765570287405265141786) (lf 7453367393773962166294) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375445)) (node (node (lf 84023517546408279781031942) (lf 8855401020266358947884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819284142) (lf 7453223270889304653832) (lf 12819284142) (lf 12819284142)) (node (lf 7584161893) (lf 7969786164642314584102) (lf 7584161893) (lf 7584161893)) (lf 8455913483)) (node (node (lf 11476967587) (lf 1026920779055136822) (lf 11476967587) (lf 11476967587)) (node (lf 119310502109321) (lf 6124985642184786214924) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859795) (lf 972881979022819390) (lf 1859795) (lf 1859795)) (lf 918844284475113544))) (node (node (node (lf 73735) (lf 1035922479140667416) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 8855355999663247949896) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761551593620) (lf 6493992585651732906004) (lf 118761551593620) (lf 118761551593620)) (lf 3162411)) (node (node (lf 5436219409) (lf 1080992560946429976) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 5460866824533992112136) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967070927) (lf 8191102050933888303130) (lf 14967070927) (lf 14967070927)) (lf 3277151)) (node (node (lf 10330573028832560971784) (lf 1035926877187342388) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 7010528434717234380808) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 8781505954281794551846) (lf 16040943819) (lf 16040943819)) (lf 1026919677798285323)) (node (node (lf 99517413499013) (lf 918844280247222330) (lf 99517413499013) (lf 99517413499013)) (node (lf 8043708269824413548682) (lf 675616914617319436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781943) (lf 1071967769371164742) (lf 16577781943) (lf 16577781943)) (lf 109959619084299))) (node (node (node (lf 106507) (lf 1035927976698888216) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 9150620998433449492552) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621101206) (lf 882786896194338836) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3408183)) (node (node (lf 12013723795) (lf 8486403079600620503068) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 7010429355525432049672) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 7969741127546529169444) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 15944730714125) (lf 1053941277307781172) (lf 15944730714125) (lf 15944730714125)) (node (lf 7822338331541218279556) (lf 828737105206640648) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 7010591507102250238000) (lf 1957999) (lf 1957999)) (lf 9328656442)) (node (node (lf 1035927981061849222) (lf 1080973869248479296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 738667309400621068) (lf 1695823) (lf 1695823)) (lf 925761) (lf 1080981567373705302))))) (node (node (node (node (node (lf 90117) (lf 1053962166686400523) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 1026932871938015296) (lf 2617548809) (lf 2617548809)) (node (lf 5302214727) (lf 6789149493632830849036) (lf 5302214727) (lf 5302214727)) (lf 3350935)) (node (node (lf 1269899) (lf 8456192024) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1080973870188331080) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 81370840432660) (lf 48934106603545) (lf 48934106603545)) (lf 3440955)) (node (node (lf 29139004497941) (lf 8412697168098940895260) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 8191020976244990836744) (lf 3825655833) (lf 3825655833)) (node (lf 1603338648727093284) (lf 7453250307880231714852) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309935)) (node (node (lf 10537361549) (lf 954863182198292534) (lf 10537361549) (lf 10537361549)) (node (lf 56630687899719) (lf 7969849198544423469064) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438324327) (lf 855780693203468336) (lf 69826438324327) (lf 69826438324327)) (lf 128652189450298))) (node (node (node (lf 1335431) (lf 126452293746699) (lf 1335431) (lf 1335431)) (node (lf 7046832137) (lf 1080981565829988416) (lf 7046832137) (lf 7046832137)) (node (lf 14430150867) (lf 7453277316283856453644) (lf 14430150867) (lf 14430150867)) (lf 3260687)) (node (node (lf 7527046280383705464964) (lf 109959619084312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131953275011216) (lf 1035944470984310868) (lf 131953275011216) (lf 131953275011216)) (node (lf 136903762043081) (lf 7969786155846221561878) (lf 136903762043081) (lf 136903762043081)) (lf 3490121)) (node (node (lf 954862087519248530) (lf 954857684640202796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1414164371814629418) (lf 7231817306008113594376) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135255904018598) (lf 1071946878650482724) (lf 135255904018598) (lf 135255904018598)) (lf 109960223064088)) (node (node (lf 14966579355) (lf 100064014368822) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 909801896888844296) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194289) (lf 909828285167910968) (lf 16175194289) (lf 16175194289)) (lf 126450682822667))) (node (node (node (lf 9463472261) (lf 1026906483658555416) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981860438154) (lf 126452293746752) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12544182333624451366932) (lf 909804097522712588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3195163)) (node (node (lf 1302663) (lf 1035945568885194776) (lf 1302663) (lf 1302663)) (node (lf 101716973740197) (lf 9150621013826612281444) (lf 101716973740197) (lf 101716973740197)) (node (lf 122060489244874) (lf 909809593470238742) (lf 122060489244874) (lf 122060489244874)) (lf 3539285)) (node (node (lf 963870385950048390) (lf 1080958477025542188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4765294659) (lf 8781388844198808289288) (lf 4765294659) (lf 4765294659)) (node (lf 8121098345) (lf 7453313359374526644262) (lf 8121098345) (lf 8121098345)) (lf 94562295316491)) (node (node (lf 15235080355) (lf 109955995140154) (lf 15235080355) (lf 15235080355)) (node (lf 14497161352) (lf 7453151215494289850380) (lf 14497161352) (lf 14497161352)) (node (lf 8121147495) (lf 1071961172301447230) (lf 8121147495) (lf 8121147495)) (lf 1026930672914726923))) (node (node (node (lf 1237127) (lf 981883680853491736) (lf 1237127) (lf 1237127)) (node (lf 11879686309) (lf 9150539933640156676168) (lf 11879686309) (lf 11879686309)) (node (lf 52232775720983) (lf 7969741118750436147220) (lf 52232775720983) (lf 52232775720983)) (lf 3440941)) (node (node (lf 11879456905) (lf 8412526031313100505116) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 6272523563778688778248) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 7969759136447480545306) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 85232590831888008332066826) (lf 900818889976905780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 765686710423339016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974507) (lf 909818391173873702) (lf 1974507) (lf 1974507)) (lf 100064886734902)) (node (node (lf 1026915284114751620) (lf 125352782102586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (node (lf 16712122584) (lf 122052770775110) (lf 16712122584) (lf 16712122584)) (lf 1080976068271767563)))) (node (node (node (node (lf 155655) (lf 1035953267949748324) (lf 155655) (lf 155655)) (node (lf 7046832167) (lf 963886874261880896) (lf 7046832167) (lf 7046832167)) (node (lf 7449731143) (lf 7969741114352389636108) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 42333143965709) (lf 117653516058648) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452263) (lf 981896877409255500) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 7010456384819777716246) (lf 66526426865737) (lf 66526426865737)) (lf 3547567)) (node (node (lf 83417800140907063963435012) (lf 1116978477951549468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953542169) (lf 6493929528659879837704) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892455) (lf 792723699068698660) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 2080595991) (lf 1080963973643714614) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 882780298453483528) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 972874283515314224) (lf 132507192058031) (lf 132507192058031)) (lf 9329164346))) (node (node (node (lf 1597579) (lf 1117021359777448042) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848186376) (lf 1035947767908483136) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14698602707) (lf 828739302619283468) (lf 14698602707) (lf 14698602707)) (lf 3195157)) (node (node (lf 253969) (lf 1035940071326973976) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 1117009264277127252) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 828744800177422358) (lf 16711885001) (lf 16711885001)) (lf 3293515)) (node (node (lf 47830433718291) (lf 1080958476085624876) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564735) (lf 8191047997842755108872) (lf 1564735) (lf 1564735)) (node (lf 57731273498697) (lf 7453250308979743342630) (lf 57731273498697) (lf 57731273498697)) (lf 117656804573208)) (node (node (lf 1302685) (lf 918834387998048310) (lf 1302685) (lf 1302685)) (node (lf 57729259970569) (lf 999873890375827464) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 1071957873766760504) (lf 811091) (lf 811091)) (lf 136348502523968))) (node (node (node (lf 10000375941) (lf 1116978477548142616) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1117024657037197376) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 6124994653782087483412) (lf 119311307530389) (lf 119311307530389)) (lf 3440925)) (node (node (lf 1695903) (lf 119855223881752) (lf 1695903) (lf 1695903)) (node (lf 101167217918100) (lf 1117018060370149476) (lf 101167217918100) (lf 101167217918100)) (node (lf 1826911) (lf 6493992588950267789338) (lf 1826911) (lf 1826911)) (lf 3342681)) (node (node (lf 48929945346069) (lf 98960341942324) (lf 48929945346069) (lf 48929945346069)) (node (lf 6644359235) (lf 7010510420318724866056) (lf 6644359235) (lf 6644359235)) (node (lf 1925227) (lf 828753597881057318) (lf 1925227) (lf 1925227)) (lf 1053936877918584843)) (node (node (lf 55528894275619) (lf 119852807749690) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 8781316788803793485836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8523800663) (lf 107757508804676) (lf 8523800663) (lf 8523800663)) (lf 1053952271081603083))) (node (node (node (lf 79791760533807327459983364) (lf 100059450884120) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 981894678385999944) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 7969786154746709934100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413)) (node (node (lf 1812111379) (lf 85766202408988) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 630578719320277000) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 7453367395972985421850) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 120407060603027) (lf 8043744285419708792884) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 7453277314084833198088) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974501) (lf 7453277332776530870314) (lf 1974501) (lf 1974501)) (lf 981884783653765174)) (node (node (lf 1368103) (lf 918844280247222336) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 693631313126834188) (lf 44535388872717) (lf 44535388872717)) (lf 8523735103) (lf 1053958868151468043)))) (node (node (node (node (lf 548899) (lf 1117018060974129252) (lf 548899) (lf 548899)) (node (lf 3825606693) (lf 1053958868151468096) (lf 3825606693) (lf 3825606693)) (node (lf 16040845519) (lf 7231889365801174908940) (lf 16040845519) (lf 16040845519)) (lf 3178765)) (node (node (lf 81000833945388945089052676) (lf 131948912050200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362477613) (lf 963886876946251860) (lf 4362477613) (lf 4362477613)) (node (lf 12691760790363645214744) (lf 6494001593950499291158) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162439)) (node (node (lf 117108525670547) (lf 810742499382820908) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 7453160220494521352200) (lf 4362543129) (lf 4362543129)) (node (lf 61029808136231) (lf 828752498369429540) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 6375596055) (lf 954863182198341686) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 8191237149027105013768) (lf 57729259987013) (lf 57729259987013)) (node (lf 8855513644349823500462) (lf 855785089639366712) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 116553870213131))) (node (node (node (lf 7158066364012550996100) (lf 136348502573176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 119855223881792) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698569875) (lf 882782497476739084) (lf 14698569875) (lf 14698569875)) (lf 3162391)) (node (node (lf 1187979) (lf 963886874261880856) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1080981566769725526) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 8191210135125922136086) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211601)) (node (node (lf 84022336846697872777953286) (lf 8486403088396713525292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 6789140484234552836104) (lf 34638576148527) (lf 34638576148527)) (node (lf 8121032807) (lf 6789194543922755797030) (lf 8121032807) (lf 8121032807)) (lf 131950455947288)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 999873891047030792) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 882809987549134910) (lf 2023651) (lf 2023651)) (lf 8456241163))) (node (node (node (lf 13221666949) (lf 954857684640038936) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 7896125307828606435400) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 118761551708308) (lf 6272586620770541846548) (lf 118761551708308) (lf 118761551708308)) (lf 3408169)) (node (node (lf 3288473613) (lf 1080990361923141656) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 9150666053121420951658) (lf 1499191) (lf 1499191)) (node (lf 12913288357382309134366) (lf 7010510430214329516058) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3539291)) (node (node (lf 48929945329673) (lf 963869282075672628) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 747672311913824264) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 7969849215037097885734) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 819754097288069172)) (node (node (lf 55528894341157) (lf 131948912050234) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 6272568601973985820684) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130775) (lf 972885277557784644) (lf 16712130775) (lf 16712130775)) (lf 1117002667811340360))) (node (node (node (lf 109960827576454) (lf 954863182198259736) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 1026930674659786824) (lf 4228243499) (lf 4228243499)) (node (lf 999917878962176150) (lf 7969849205141493235732) (lf 999917878962176150) (lf 999917878962176150)) (lf 3506485)) (node (node (lf 12013707411) (lf 1116978477548437532) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 630578721601978376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772442787) (lf 6494001601647080685604) (lf 15772442787) (lf 15772442787)) (lf 3539303)) (node (node (lf 981870491076804746) (lf 981883683269722164) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289221) (lf 7231952413996934955016) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876141) (lf 855777394668585002) (lf 1876141) (lf 1876141)) (lf 1035927979182309430)) (node (node (lf 127005875364007) (lf 1026930672914726976) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980237) (lf 6272631652368769122316) (lf 13758980237) (lf 13758980237)) (lf 1040449) (lf 1026938369496236043)))) (node (node (node (node (lf 1204357) (lf 1053968765970890854) (lf 1204357) (lf 1204357)) (node (lf 7046897701) (lf 981902372551442496) (lf 7046897701) (lf 7046897701)) (node (lf 12396716465226540187664) (lf 7969759128750899150860) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326221)) (node (node (lf 95118293049477) (lf 954873077803057176) (lf 95118293049477) (lf 95118293049477)) (node (lf 131953275027628) (lf 8486529211176512684116) (lf 131953275027628) (lf 131953275027628)) (node (lf 119311441764553) (lf 7969741119849947774998) (lf 119311441764553) (lf 119311441764553)) (lf 3293511)) (node (node (lf 117110136348821) (lf 94562295431212) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416630964) (lf 6051225685288554807304) (lf 12416630964) (lf 12416630964)) (node (lf 135255904018658) (lf 882795693897973796) (lf 135255904018658) (lf 135255904018658)) (lf 136348770959367)) (node (node (lf 1564831) (lf 1035927976698970166) (lf 1564831) (lf 1564831)) (node (lf 44535120453641) (lf 972852292208869384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974385) (lf 882806689014251576) (lf 1974385) (lf 1974385)) (lf 119856096297024))) (node (node (node (lf 1409392645) (lf 918820090991050776) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1117018059967332416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734814781461) (lf 76972793839628) (lf 46734814781461) (lf 46734814781461)) (lf 3326231)) (node (node (lf 1695889) (lf 1080980466318344216) (lf 1695889) (lf 1695889)) (node (lf 1387139475112869908) (lf 1053962168028708954) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245066955) (lf 882787995705966614) (lf 122610245066955) (lf 122610245066955)) (lf 3391829)) (node (node (lf 118209782145171) (lf 981879285223211052) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284126) (lf 738665111048454152) (lf 12819284126) (lf 12819284126)) (node (lf 66527500738633) (lf 792724800862027814) (lf 66527500738633) (lf 66527500738633)) (lf 85766202163211)) (node (node (lf 12013838499) (lf 8855473083357955145782) (lf 12013838499) (lf 12013838499)) (node (lf 14497161412) (lf 6493920523659648335884) (lf 14497161412) (lf 14497161412)) (node (lf 1859763) (lf 104460584534078) (lf 1859763) (lf 1859763)) (lf 954873077803057163))) (node (node (node (lf 188423) (lf 1080958476085461016) (lf 188423) (lf 188423)) (node (lf 11879686315) (lf 9150503904843137646664) (lf 11879686315) (lf 11879686315)) (node (lf 1761367) (lf 7010501419716539875348) (lf 1761367) (lf 1761367)) (lf 3195179)) (node (node (lf 9731940489) (lf 1117021358502264856) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 5534653800828964536328) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070879) (lf 7231889373497756303386) (lf 14967070879) (lf 14967070879)) (lf 3318163)) (node (node (lf 1269787) (lf 1053941275965259828) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 7231889363602151653384) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772246187) (lf 909818389160575014) (lf 15772246187) (lf 15772246187)) (lf 1053941275965161483)) (node (node (lf 125906229502117) (lf 109959619084346) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634004080183119200394) (lf 7453160222693544607756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577650871) (lf 118753162035270) (lf 16577650871) (lf 16577650871)) (lf 963882479503720524))) (node (node (node (lf 221195) (lf 1080963973643681816) (lf 221195) (lf 221195)) (node (lf 11879702699) (lf 1035937873914544200) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 882786897804951572) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3473719)) (node (node (lf 14161207443) (lf 8855337961075482624028) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 666607516339306504) (lf 35737953558581) (lf 35737953558581)) (node (lf 1603338648727339076) (lf 747687705076613156) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 156132597514252) (lf 1080962875072053300) (lf 156132597514252) (lf 156132597514252)) (node (lf 8412634141899923931268) (lf 7231979435594699227144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 828759095439196208) (lf 62129856929895) (lf 62129856929895)) (lf 109960491499578)) (node (node (lf 1035927981531652230) (lf 1117002666804314176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 7453223273088327909388) (lf 5436465227) (lf 5436465227)) (lf 3162371) (lf 1080981565829988363))))) (node (node (node (node (node (lf 155653) (lf 1080983764853276683) (lf 155653) (lf 155653)) (node (lf 7046750245) (lf 1053954470104891456) (lf 7046750245) (lf 7046750245)) (node (lf 6375989323) (lf 7231871351402665394188) (lf 6375989323) (lf 6375989323)) (lf 3547567)) (node (node (lf 1400971) (lf 109955995140120) (lf 1400971) (lf 1400971)) (node (lf 12819226795) (lf 1117002667207360584) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 972858890352525332) (lf 66526426882121) (lf 66526426882121)) (lf 3473723)) (node (node (lf 46731190542357) (lf 8486484144393913319452) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 666607518621007880) (lf 8120639543) (lf 8120639543)) (node (lf 125909316706469) (lf 765702103586127908) (lf 125909316706469) (lf 125909316706469)) (lf 3482023)) (node (node (lf 86322065875085) (lf 963870381587251254) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 8191210127429340741640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332299202606) (lf 8781505959779352690736) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 131948912001035))) (node (node (node (lf 1597575) (lf 126453166358630) (lf 1597575) (lf 1597575)) (node (lf 7046897673) (lf 1117010363385823296) (lf 7046897673) (lf 7046897673)) (node (lf 14698586323) (lf 792710507210866700) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 7527046286980976582794) (lf 954875276826345496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 8855491114249139077204) (lf 3691421747) (lf 3691421747)) (node (lf 14564368585) (lf 792716004769005590) (lf 14564368585) (lf 14564368585)) (lf 3162443)) (node (node (lf 954862087049461892) (lf 963864884029161516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629402) (lf 693629114103578632) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108016365720846502) (lf 6789167522324991524902) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 109955994812427)) (node (node (lf 12819095703) (lf 7527172402059630149686) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 8191264170624869285896) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175186096) (lf 909828286778523704) (lf 16175186096) (lf 16175186096)) (lf 126453166161984))) (node (node (node (lf 10000343173) (lf 1035913683047514136) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 1080992560946430016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1531270608053633044) (lf 8781559983183671934988) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277083)) (node (node (lf 1433735) (lf 1080981565829988376) (lf 1433735) (lf 1433735)) (node (lf 101716973740181) (lf 1035953267077333092) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244826) (lf 82470352060438) (lf 122060489244826) (lf 122060489244826)) (lf 3359063)) (node (node (lf 963870386419851398) (lf 1116987274044571692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5033730115) (lf 6272640657369000624136) (lf 5033730115) (lf 5033730115)) (node (lf 7584161865) (lf 828753596270444582) (lf 7584161865) (lf 7584161865)) (lf 900814492534374444)) (node (node (lf 12013887651) (lf 112155286831162) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 666609716033650700) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 972881980096708670) (lf 8121147479) (lf 8121147479)) (lf 1026930675532202056))) (node (node (node (lf 1368199) (lf 1026919677798285336) (lf 1368199) (lf 1368199)) (node (lf 11879686285) (lf 954873080621727816) (lf 11879686285) (lf 11879686285)) (node (lf 48934106488855) (lf 747678908983590932) (lf 48934106488855) (lf 48934106488855)) (lf 3457325)) (node (node (lf 1450129) (lf 819740897981153308) (lf 1450129) (lf 1450129)) (node (lf 101717107957911) (lf 6493884492663606050824) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 8781415875692177211418) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 85232590957989897410068490) (lf 8043735278220454035508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112713432342723) (lf 6789194527430081380360) (lf 112713432342723) (lf 112713432342723)) (node (lf 1925349) (lf 8781559997477323096102) (lf 1925349) (lf 1925349)) (lf 100064618348598)) (node (node (lf 1026919682161262724) (lf 126452293746746) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 6272586616372495335436) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712122552) (lf 118754235842640) (lf 16712122552) (lf 16712122552)) (lf 1117004867103031372)))) (node (node (node (node (lf 548871) (lf 1053967664244621323) (lf 548871) (lf 548871)) (node (lf 3825524745) (lf 981901273039798336) (lf 3825524745) (lf 3825524745)) (node (lf 7449862223) (lf 8191102043237306908684) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 42333143932933) (lf 119852807749656) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 8486529206778466173004) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 8191048005539336503318) (lf 48933972287513) (lf 48933972287513)) (lf 3178821)) (node (node (lf 83418980732527781374738436) (lf 810742495222071340) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023605) (lf 6789077433839769534472) (lf 66524816023605) (lf 66524816023605)) (node (lf 61029942616135) (lf 7453277329477995986980) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 4228112411) (lf 1116992771199549494) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 7453367386077380771848) (lf 1646665) (lf 1646665)) (node (lf 131407411994831) (lf 8781623053369664536624) (lf 131407411994831) (lf 131407411994831)) (lf 109960223064128))) (node (node (node (lf 1335443) (lf 1117024658043895920) (lf 1335443) (lf 1335443)) (node (lf 58826892337187) (lf 1053962166686400576) (lf 58826892337187) (lf 58826892337187)) (node (lf 14430134467) (lf 7231979437793722482700) (lf 14430134467) (lf 14430134467)) (lf 3227925)) (node (node (lf 253963) (lf 1080976068271767576) (lf 253963) (lf 253963)) (node (lf 12282405043) (lf 9150566962934502342742) (lf 12282405043) (lf 12282405043)) (node (lf 1117012018962530504) (lf 828744801788035094) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3342667)) (node (node (lf 30238650343447) (lf 1116987273641459756) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 6125057697579801018376) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047274597) (lf 8191120071929467584550) (lf 7047274597) (lf 7047274597)) (lf 126452897726488)) (node (node (lf 1286289) (lf 954863185017077814) (lf 1286289) (lf 1286289)) (node (lf 57730333810761) (lf 74773770665992) (lf 57730333810761) (lf 57730333810761)) (node (lf 811059) (lf 882809985267433534) (lf 811059) (lf 811059)) (lf 136347495432203))) (node (node (node (lf 11074117765) (lf 85770362912792) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 131949851967552) (lf 26941055131661) (lf 26941055131661)) (node (lf 117112149942421) (lf 7010438369321756573716) (lf 117112149942421) (lf 117112149942421)) (lf 3490077)) (node (node (lf 1695919) (lf 1080989262411497496) (lf 1695919) (lf 1695919)) (node (lf 828761849185206420) (lf 9150639029324633423974) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364451415) (lf 7453223280784909303834) (lf 69825364451415) (lf 69825364451415)) (lf 3359067)) (node (node (lf 31337759301641) (lf 1116991671687921716) (lf 31337759301641) (lf 31337759301641)) (node (lf 13624713411) (lf 747672309632122888) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 8781478932684030279718) (lf 61030076604459) (lf 61030076604459)) (lf 1080958476085461003)) (node (node (lf 3557138469) (lf 125351036977210) (lf 3557138469) (lf 3557138469)) (node (lf 99740291233317385855918090) (lf 5682272791614206427148) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986798679) (lf 972885277557702724) (lf 7986798679) (lf 7986798679)) (lf 1080973870792310856))) (node (node (node (lf 79174032212100) (lf 100059853537304) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 8486529204579442917448) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 792714905257377812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391797)) (node (node (lf 1812127763) (lf 85770363158556) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 7453115184498247565320) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772475619) (lf 909811792090808346) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 711654513434574986) (lf 8412697181293080428596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747322053) (lf 7969786148149640167432) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974477) (lf 792726999885283370) (lf 1974477) (lf 1974477)) (lf 1026920779659116598)) (node (node (lf 6912663591) (lf 954873077803057216) (lf 6912663591) (lf 6912663591)) (node (lf 1495237412451287052) (lf 7453178237092054122508) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 69826438225983) (lf 1080980466318344203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018061242564708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288637449) (lf 1080980466318344256) (lf 3288637449) (lf 3288637449)) (node (lf 62127843418185) (lf 765688907164893196) (lf 62127843418185) (lf 62127843418185)) (lf 3195149)) (node (node (lf 81000834017446539126980612) (lf 136347495432216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 8855419056655101018196) (lf 7583703085) (lf 7583703085)) (node (lf 12691900403601495359512) (lf 6789149499130388987926) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3211591)) (node (node (lf 117110136283283) (lf 819749694074175532) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 675614716265152520) (lf 8120705081) (lf 8120705081)) (node (lf 108203214782563847118798918) (lf 7231979450987862016036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 6375858207) (lf 963870381587300406) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 882780300735184904) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913600174) (lf 855785091249979448) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 117656804573248))) (node (node (node (lf 872488965) (lf 136347898544139) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1035953265466703936) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043744303020015894674) (lf 7453367388276404027404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211543)) (node (node (lf 1187975) (lf 981901273039798296) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1117010363788755030) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224209946) (lf 855766399552307222) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244369)) (node (node (lf 84023517438318590189256710) (lf 900814491930394668) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705591) (lf 7010501413119470108680) (lf 69823216705591) (lf 69823216705591)) (node (lf 7047274569) (lf 7010555472807673069606) (lf 7047274569) (lf 7047274569)) (lf 136348502523928)) (node (node (lf 2886000675) (lf 8855464076158700388406) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527523827993837576) (lf 1071931485487693832) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023635) (lf 8781532989073698357310) (lf 2023635) (lf 2023635)) (lf 9329164352))) (node (node (node (lf 13221798021) (lf 963864884028997656) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 8412634141893413404744) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972894631594852500) (lf 7453178241490100633620) (lf 972894631594852500) (lf 972894631594852500)) (lf 3457321)) (node (node (lf 5435957261) (lf 1117019159478976536) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 1117021358905032810) (lf 34638441930791) (lf 34638441930791)) (node (lf 105785658223678075989245982) (lf 747682205236772890) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162463)) (node (node (lf 48932092846089) (lf 981883680853590068) (lf 48932092846089) (lf 48932092846089)) (node (lf 15235375299) (lf 8781397851398063046664) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 8191210143922015158310) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 98965375156276)) (node (node (lf 99517413499043) (lf 136347495432250) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410416439491) (lf 6493929530858903093260) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130743) (lf 999906875724660804) (lf 16712130743) (lf 16712130743)) (lf 1117002668079775816))) (node (node (node (lf 109960827576452) (lf 963870381587218456) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 8634112164368642523208) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061571222) (lf 855765300040679444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522869)) (node (node (lf 14161191059) (lf 85770363207708) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 6124985639985762959368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8634112179769926238370) (lf 6789149506826970382372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3309929)) (node (node (lf 981871590588432522) (lf 8855464075059188760628) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 828737102924939272) (lf 125908377182341) (lf 125908377182341)) (node (lf 1679533) (lf 1071950177185087530) (lf 1679533) (lf 1679533)) (lf 1116992772475125814)) (node (node (lf 819750800901554310) (lf 1035937872303685696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758931085) (lf 6493992581253686394892) (lf 13758931085) (lf 13758931085)) (lf 991345) (lf 1035945571368353878)))) (node (node (node (node (lf 1335429) (lf 1080990363466727526) (lf 1335429) (lf 1335429)) (node (lf 7046733833) (lf 1026938369496236096) (lf 7046733833) (lf 7046733833)) (node (lf 5839167571) (lf 8191120057635816423436) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 112710479093893) (lf 963880277192015896) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080961229026328720) (lf 1026937271729553492) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762043093) (lf 747680008495218710) (lf 136903762043093) (lf 136903762043093)) (lf 3342663)) (node (node (lf 117110136283269) (lf 94566456180780) (lf 117110136283269) (lf 117110136283269)) (node (lf 16644513974) (lf 6125012661583527231496) (lf 16644513974) (lf 16644513974)) (node (lf 1108016365720846502) (lf 90165322760228) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064618266648)) (node (node (lf 1826975) (lf 1053942375476887606) (lf 1826975) (lf 1826975)) (node (lf 57730333745223) (lf 999873890375745544) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856913489) (lf 101160439038008) (lf 62129856913489) (lf 62129856913489)) (lf 125351036977163))) (node (node (node (lf 4630618117) (lf 954848888546885656) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 125352782102592) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 1071933684510670860) (lf 48933972254741) (lf 48933972254741)) (lf 3408153)) (node (node (lf 1302667) (lf 1117009263874179096) (lf 1302667) (lf 1302667)) (node (lf 11363446580124630417428) (lf 1080983765792981082) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610245066907) (lf 882787997316579350) (lf 122610245066907) (lf 122610245066907)) (lf 3424597)) (node (node (lf 118209782210711) (lf 8855464070661142249516) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819218590) (lf 7969732104954111623176) (lf 12819218590) (lf 12819218590)) (node (lf 8121032805) (lf 7010591501604692099110) (lf 8121032805) (lf 8121032805)) (lf 1116978478823964700)) (node (node (lf 15235063971) (lf 1035927978309894198) (lf 15235063971) (lf 15235063971)) (node (lf 118760746287240) (lf 6789068428839538032652) (lf 118760746287240) (lf 118760746287240)) (node (lf 1728691) (lf 909831585313407038) (lf 1728691) (lf 1728691)) (lf 963880280480464968))) (node (node (node (lf 319495) (lf 1116987273641295896) (lf 319495) (lf 319495)) (node (lf 11611234469) (lf 918844283602698312) (lf 11611234469) (lf 11611234469)) (node (lf 48934106587207) (lf 6494001592850987663380) (lf 48934106587207) (lf 48934106587207)) (lf 3244331)) (node (node (lf 1187981) (lf 131949851967512) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 5682227753418909384712) (lf 34638307581975) (lf 34638307581975)) (node (lf 1004422578034032798) (lf 765696603746287642) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342687)) (node (node (lf 50031738724379) (lf 1080962874132135988) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 765686708141637640) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962059) (lf 91264834388006) (lf 131407411962059) (lf 131407411962059)) (lf 1080962874132037643)) (node (node (lf 125906229436549) (lf 112158642372666) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478226456714) (lf 675616915288408076) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2039929) (lf 122052099571782) (lf 2039929) (lf 2039929)) (lf 963882476215304203))) (node (node (node (lf 352267) (lf 1116992771199516696) (lf 352267) (lf 352267)) (node (lf 11879702695) (lf 8855491107652069310536) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 81369229738004) (lf 1777753) (lf 1777753)) (lf 3522871)) (node (node (lf 14161240211) (lf 8043735265026314502172) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 7453151213295266594824) (lf 31339772813337) (lf 31339772813337)) (node (lf 1603338648727339044) (lf 8781397866791225835556) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539)) (node (node (lf 1279038238836817932) (lf 1116991672091082804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 855758700689211400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574827) (lf 7231979457584931782704) (lf 69826572574827) (lf 69826572574827)) (lf 119856096297018)) (node (node (lf 8486322024707295297670) (lf 109959619084352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 738667311682322444) (lf 5436465223) (lf 5436465223)) (lf 3195139) (lf 1117010364392734806))))) (node (node (node (node (node (lf 286725) (lf 1117012563684425818) (lf 286725) (lf 286725)) (node (lf 3825606695) (lf 1117004865827602496) (lf 3825606695) (lf 3825606695)) (node (lf 7449731147) (lf 747674508655378444) (lf 7449731147) (lf 7449731147)) (lf 3383707)) (node (node (lf 1663115) (lf 112155286831128) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 8486457149184428113996) (lf 16040452267) (lf 16040452267)) (node (lf 48934106505241) (lf 6125012669280108625942) (lf 48934106505241) (lf 48934106505241)) (lf 3522875)) (node (node (lf 46732801155093) (lf 8855419025868775440412) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136281) (lf 6124994647185017716744) (lf 66524279136281) (lf 66524279136281)) (node (lf 15369543845) (lf 6789194542823244169252) (lf 15369543845) (lf 15369543845)) (lf 3359091)) (node (node (lf 10537312397) (lf 1026920777309962294) (lf 10537312397) (lf 10537312397)) (node (lf 98531217785703672605851654) (lf 855758702970912776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090855) (lf 96764003139632) (lf 132507192090855) (lf 132507192090855)) (lf 136348770959418))) (node (node (node (lf 1204363) (lf 1080992560946429963) (lf 1204363) (lf 1204363)) (node (lf 10920940896786848202788) (lf 117656200593472) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14295916739) (lf 7231952416195958210572) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 7527046286980775231620) (lf 963882476215304216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 1053958869493825620) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 8781442895090918227990) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 954862087519248516) (lf 981879282807078956) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814563866) (lf 7453178234893030866952) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 62129454243941) (lf 7010528451209908797478) (lf 62129454243941) (lf 62129454243941)) (lf 109960491499544)) (node (node (lf 14966579351) (lf 900819989488533558) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 909801898499457032) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 101162049732664) (lf 974947) (lf 974947)) (lf 128649974513675))) (node (node (node (lf 11074084997) (lf 1053928081825431576) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 1117021358502264896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1531272257522401300) (lf 8781623033578455236620) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326235)) (node (node (lf 1695879) (lf 1117010363385823256) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 9150666049822886068324) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 972859989864153110) (lf 122060489179290) (lf 122060489179290)) (lf 3178841)) (node (node (lf 13745439023113) (lf 819754092523339828) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 6494001586253917896712) (lf 5033746499) (lf 5033746499)) (node (lf 8121032777) (lf 7969822193439333613606) (lf 8121032777) (lf 8121032777)) (lf 918828887084204043)) (node (node (lf 15235113123) (lf 116553870213178) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 7969660049559096819724) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 8781623061066245931070) (lf 8121147447) (lf 8121147447)) (lf 1035937874518523976))) (node (node (node (lf 1122313) (lf 1116991671687872536) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 9150548940839411433544) (lf 11611185293) (lf 11611185293)) (node (lf 47834326425623) (lf 6494019607249497178132) (lf 47834326425623) (lf 47834326425623)) (lf 3506477)) (node (node (lf 1204243) (lf 819740898383806492) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 7010393326728413020168) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 855768596293861402) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 87421711769747) (lf 8412670159695316156468) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 7010555456314998652936) (lf 117111478853827) (lf 117111478853827)) (node (lf 1925325) (lf 1071947978162110502) (lf 1925325) (lf 1925325)) (lf 900819990092513334)) (node (node (lf 8412526040113556504708) (lf 131949851967546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921869) (lf 6493947545257412608012) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708208312) (lf 122052770775120) (lf 136905708208312) (lf 136905708208312)) (lf 112158642372619)))) (node (node (node (node (lf 155659) (lf 1080989263955099748) (lf 155659) (lf 155659)) (node (lf 7046897703) (lf 1026937269984591936) (lf 7046897703) (lf 7046897703)) (node (lf 14966972619) (lf 747674510937079820) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 42334217805837) (lf 125351036977176) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1117004866230616140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865689) (lf 6272631657866327261206) (lf 66526426865689) (lf 66526426865689)) (lf 3227973)) (node (node (lf 83418980840616371656237060) (lf 7379508371979579588652) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 7010438362724686807048) (lf 3825639449) (lf 3825639449)) (node (lf 61029942616103) (lf 7969786163542802956324) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 6375596059) (lf 900819985864589366) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 882780299124572168) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317913796814) (lf 1071953475720249392) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 109955995140107))) (node (node (node (lf 1597587) (lf 1117024658312331376) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1080983764853276736) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 855760899712466956) (lf 14430134419) (lf 14430134419)) (lf 3277077)) (node (node (lf 647179) (lf 1117004865827602456) (lf 647179) (lf 647179)) (node (lf 12148170915) (lf 981902374967394390) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 855766397270605846) (lf 1794139) (lf 1794139)) (lf 3490125)) (node (node (lf 47830836387863) (lf 94566456229932) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956091) (lf 6272631650169745866760) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129454243913) (lf 765703203097755686) (lf 62129454243913) (lf 62129454243913)) (lf 126453166161944)) (node (node (lf 10604478608) (lf 963870384271835190) (lf 10604478608) (lf 10604478608)) (node (lf 48933703852041) (lf 972852293282758664) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 882809985938522174) (lf 679987) (lf 679987)) (lf 136348770959424))) (node (node (node (lf 13221601413) (lf 94562295316504) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 136347898544192) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 675621312663830548) (lf 119311307415701) (lf 119311307415701)) (lf 3522845)) (node (node (lf 7600842271574581133446) (lf 1117018059967332376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517749035156) (lf 9150666050922397696102) (lf 99517749035156) (lf 99517749035156)) (node (lf 12913288357382577635406) (lf 6272640667264605274138) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3473755)) (node (node (lf 48929945346057) (lf 900818886352961588) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 7453232278088559411208) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098570) (lf 855775193363628070) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116987274916986924)) (node (node (lf 6778363941) (lf 126450682822714) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 6051207673089068548108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798647) (lf 999906875724578884) (lf 7986798647) (lf 7986798647)) (lf 1080973869248479243))) (node (node (node (lf 900799099506311300) (lf 900819985864507416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8855464086054305038408) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 7010591491709087449108) (lf 122610110881943) (lf 122610110881943)) (lf 3424565)) (node (node (lf 10134659219) (lf 900805692213428252) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 630578719991365640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15504007363) (lf 84667764621338) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 8043492070650799079562) (lf 8486484157588052852788) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 792708308187611144) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974445) (lf 828755796904312874) (lf 1974445) (lf 1974445)) (lf 1026920779927552054)) (node (node (lf 88859811120685952352403462) (lf 963880277192015936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980293) (lf 7969687071156861091852) (lf 13758980293) (lf 13758980293)) (lf 1040505) (lf 116556688949259)))) (node (node (node (node (lf 1106053) (lf 125352782102539) (lf 1106053) (lf 1106053)) (node (lf 7046832165) (lf 1117009263874179136) (lf 7046832165) (lf 7046832165)) (node (lf 12396576851988690042896) (lf 7453250294686092181516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244301)) (node (node (lf 81000834017453136398098442) (lf 8456241176) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7583834161) (lf 9150566961834990714964) (lf 7583834161) (lf 7583834161)) (node (lf 12691900403601361141784) (lf 7010510428015306260502) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227975)) (node (node (lf 99516339626117) (lf 819749694476828716) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639513) (lf 8191029983444245594120) (lf 8120639513) (lf 8120639513)) (node (lf 108203214782563847118798886) (lf 7969849213937586257956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 1302683) (lf 981884780365217846) (lf 1302683) (lf 1302683)) (node (lf 48933703852103) (lf 909801896486158344) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317645164718) (lf 7453367412465659838520) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 117653516058635))) (node (node (node (lf 1409359877) (lf 136348771008632) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1053967664244621376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 972854491232124940) (lf 1744981) (lf 1744981)) (lf 3227927)) (node (node (lf 1302673) (lf 1026937269984591896) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 1026940570264436826) (lf 1482805) (lf 1482805)) (node (lf 1558295504352788506) (lf 882787995034877974) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342673)) (node (node (lf 84023517546404981246148614) (lf 8855392013067104190508) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015575691422) (lf 738665110377365512) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129454227529) (lf 792724798580326438) (lf 62129454227529) (lf 62129454227529)) (lf 9060728856)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485861384) (lf 6051198665889813790732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023603) (lf 104458973921342) (lf 2023603) (lf 2023603)) (lf 918844280247222283))) (node (node (node (lf 1105927) (lf 1026915279751708696) (lf 1105927) (lf 1105927)) (node (lf 1351104630041640972) (lf 8486421118188385828936) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 117112082825364) (lf 6272631656766815633428) (lf 117112082825364) (lf 117112082825364)) (lf 3522857)) (node (node (lf 5435957257) (lf 126452293746712) (lf 5435957257) (lf 5435957257)) (node (lf 34638441930775) (lf 1117024657439916144) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967070935) (lf 7453232287984164061210) (lf 14967070935) (lf 14967070935)) (lf 3211615)) (node (node (lf 10330573028832560988180) (lf 1026919677798383668) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 855775195645329446) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 918833285130780683)) (node (node (lf 125906229436579) (lf 8456241210) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314800843) (lf 7231799293808627335180) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781975) (lf 107759119499332) (lf 16577781975) (lf 16577781975)) (lf 109960223506504))) (node (node (node (lf 1138699) (lf 1026920777309929496) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 8855473093253559795784) (lf 7449468967) (lf 7449468967)) (node (lf 1108004270019068054) (lf 7453367392674450538516) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3359031)) (node (node (lf 10403111059) (lf 7527172387765978988572) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 6493920521460625080328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 7010510435711887654948) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 1286173) (lf 1026919679543509044) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 828737103596027912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992568731861164) (lf 909820590197129258) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 100064014286859)) (node (node (lf 1035923583015338118) (lf 1053952271081603136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112713499443340) (lf 7010501415318493364236) (lf 112713499443340) (lf 112713499443340)) (lf 991297) (lf 1053959967663112203)))) (node (node (node (node (lf 1597573) (lf 1080990363735162982) (lf 1597573) (lf 1597573)) (node (lf 3825606665) (lf 1035945568885194816) (lf 3825606665) (lf 3825606665)) (node (lf 6107603027) (lf 765688909446594572) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 6346382602072256233604) (lf 1080973869248479256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080961229026328720) (lf 8634112170965712289876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384969) (lf 6494019608349008805910) (lf 14564384969) (lf 14564384969)) (lf 3408201)) (node (node (lf 810733704834072708) (lf 900814488306450476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644513972) (lf 6272586614173472079880) (lf 16644513972) (lf 16644513972)) (node (lf 130857387704486) (lf 972867685371658276) (lf 130857387704486) (lf 130857387704486)) (lf 100059182202891)) (node (node (lf 10671579287) (lf 1080963973643763766) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 74773770584072) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856716849) (lf 101162049650744) (lf 62129856716849) (lf 62129856716849)) (lf 125353654517824))) (node (node (node (lf 2483200005) (lf 963856087935844376) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 1080990361923141696) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531272257522516036) (lf 909804095912099852) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3522841)) (node (node (lf 1433739) (lf 116556688949272) (lf 1433739) (lf 1433739)) (node (lf 1387137825643986964) (lf 1117012562812010586) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 82468741365782) (lf 122610245001371) (lf 122610245001371)) (lf 3473749)) (node (node (lf 819742003734659206) (lf 1026915281496997932) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 8191093033839028895752) (lf 105015575691422) (lf 105015575691422)) (node (lf 7047258185) (lf 7231952430489609371686) (lf 7047258185) (lf 7047258185)) (lf 85770362912779)) (node (node (lf 11476983971) (lf 1080963974583681078) (lf 11476983971) (lf 11476983971)) (node (lf 13490487432) (lf 7231790286609372577804) (lf 13490487432) (lf 13490487432)) (node (lf 135255098540210) (lf 972881979022901310) (lf 135255098540210) (lf 135255098540210)) (lf 981894679258415176))) (node (node (node (lf 581639) (lf 94566456066072) (lf 581639) (lf 581639)) (node (lf 11611234445) (lf 7896161336625625464904) (lf 11611234445) (lf 11611234445)) (node (lf 48934106587159) (lf 6789149498030877360148) (lf 48934106587159) (lf 48934106587159)) (lf 3309867)) (node (node (lf 11879456909) (lf 136347898544152) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 6051162634893771505672) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827033) (lf 7453250302382673575962) (lf 1827033) (lf 1827033)) (lf 3514795)) (node (node (lf 50031738740763) (lf 1116991671687970868) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 7453250292487068925960) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411765419) (lf 91266445000742) (lf 131407411765419) (lf 131407411765419)) (lf 98964502642699)) (node (node (lf 810742502000967812) (lf 116556688949306) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8634058123378647646346) (lf 8781325796003048243212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872496543862660726840) (lf 6979977286) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1026932871938015243))) (node (node (node (lf 614411) (lf 100064014286872) (lf 614411) (lf 614411)) (node (lf 12819243183) (lf 1053952272424058952) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 81370840350740) (lf 48934106603593) (lf 48934106603593)) (lf 3359035)) (node (node (lf 7748434236364146507923) (lf 8412670146501176623132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543159) (lf 666607517010395144) (lf 4362543159) (lf 4362543159)) (node (lf 13134550210374361710628) (lf 6494019616045590200356) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539307)) (node (node (lf 156132597465100) (lf 900819985864540214) (lf 156132597465100) (lf 156132597465100)) (node (lf 8412670172895966150788) (lf 7453340364479616499720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826572574823) (lf 855780691592855600) (lf 69826572574823) (lf 69826572574823)) (lf 125353654517818)) (node (node (lf 3288653861) (lf 954875276826345536) (lf 3288653861) (lf 3288653861)) (node (lf 6376005711) (lf 8781388846397831544844) (lf 6376005711) (lf 6376005711)) (lf 3227907) (lf 117656200593419))))))
set_option maxRecDepth 524288 in
private def p19875 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0c1c242ed8e220df2175c2ed05d616fa6ffc28d1bfd39f632081629ce70a9c1914e5f87d6024a00ac1350c720052723c03106f538260dd81e28e3300b40f34715887a0432389c343070d1c461a8834f0b7d1c2e026826707ea028a383c0451bf51c1617b81408e07011c6fd42f78bb60bc2177c2ef0b6e0bda380c0d71d011bee2028e468def01e473946e580a2382236fc3fd1cf90f2e0288e5e80df0ebc037406b80b201aa0b0c07b02c1025603c8094813301e404c423780fa08da0b1c07b02c5059603d8164870f017c1c3409180f202421c5c07f07950e1602f83848713017c1c541ef80be0e2202ec05d03dd04e602d8138826b016c09a413780b604da1e4c07f07910f3603f83cc812701e4049409780f2025a11dc07d04750f3e03f83ce847301f411c406d80c601b2364c7110dc917fe38585fe8d4b1c2c364462d8e1618b230ec7130c3917ee38985fa8d171c4c35246878d161a1a33ac68b0ce919a634586688caf1a2c32b464f8d16193a31fc68b0c7d1b4636f86d08d831b7c36046af8dbe1aba351c6df0d45193636f864c8deb1c1437d46f18e0a1bc2350c7050d411b9e38286e68b631c642d846ed8e321bda36ec7190dd91a2634486dc8d971a2436546b78d121ada348c6890d211b6e36d87028db31b6c37a46018e021b622fec7150bf916c638385b0802b180400a45ff8bfe00522fec5fd002917ee2fd8014826703b402d81329cd701947354e258ba63892709c0851c250f6604383d8814f020405340a38102028a0fac06503e90f6e04383da87bf021c1ef41fd80ca07f20fcc06503f107de03281f683f701940fd4247810a091a11fc085047d09060428240848702141214245810a091209fc063027d0516031814480e7018403940a18102028204fc081013d029604080a48287018c0a1414180c60502038c06100e105be041816e82db020c0b64173810605ca74dc5d10bc537e60248df89d2f061c74b4afd95fa05e45764e3380c638ca74cc6710ccb1c143324e9781ba06ba733c0631ccd3a562518e938ba6178a71ac04300c638d2356c6890d59190638986409d2300bc1bf4e8f8332033a724c1b703c5382e1cc8e488cb7196c11d4ded810a37b2311c061008e01c2058c623016123ae02180611c6923960238e0a8ef3239419888ea8ec70c843b1878b06621de272ec0631cba050203ac04900e918be380862e9d1b167c20c4e8b89be11da744c6430d291bbe38486ee9d0f1a54353c7150d4d3a16042827b019d0f7604383dc9d0701a446543e1810e0f82740c3a7082d39fe16e87629cf70fec02c83471cf539f602c8e7b87360e1a73cc0dd019d189e31380b09cef02dc06482989ceb183435a461d8c3a02c238bc1ab11cd1c2638b87090b6138060288e009c7300540588e390bf9197e36d865e8d1f1c2c347469d8d121a72726ce4d0161187e30f80b09c770c840588e3b02c139ce02c80d1012201ac715c60d0c2d25e60328e2a846b01f411a495b92f217cc4ad46818e2e1a02731c0611cc539c635b86890c3539be06f8261053139b60238dfc9cd709f40fa46558e0a1952713c0611c4d39a603180ef1ccf066409f4e2b84fa38aa312c6250161389e0228e268d771c5c35d4e65854e0aea731c0e300d90d0615382b8834306841a04e618bee2b52716c0dd1c5918ae31587150c15397e16381de9cbb006c713465b816238e432d46598e26196272dc5f7125d194638586508c1b1c2c3064e4380b602c472181388cff1c6433f4e5981960d0272bca471cab17bc52446158e2a1852729c4fd1c0716c470186e09ca31c5432d4e4f8162024c726c61d0e26184a725c043008a0622301c69d0162180c31346218c4202c2724c0b1070e188434bc70b0d2d391e1a384690715236646988dd0b062362036c04500d9391602280048c6f1c2c31b4e438c6e1c2c3104e2d8102061c71646338e2618ca322c7010c8939060cd80ce9c7f0a1419e4133831604ca71ec28905e9190e38a86428d271c4c3494e3b8c8638e638a861e9c6f066c13f833c82e3020c0b84e3581b601b2719c0ef027d38c60cd833c9c5f1c543154e038e321c1a0f4c0871c0507860f0801d03d105d604180f702e938b6025809e9c5706dc0fa4e2980ca0a240db81f69c4f0384036433b810605d219cc33b01920ce233ec36d08a11816302867c9c37386c33f4e25893a179a0e1c1c1038616fa711c4a90bc519b638b866c9c430ab41654e1f8846127470ec11b08a519de38c86769c371c6433546bd8e221af2366c6cd0e321922303c6070d9a12ca70cc7190d99385e07282989c2b11ac35c86c58e321b12337c7110cdd384e14182409c2311fc707c41d087d383600d802f06f1382e03080e300d9047e077811e873b0e745d4839917350e760378bad073a2e62704c11f005a0792037c3ad072e2e7a002c06101c201ba000c009000a00041fe839708ca0e1409a8e078d3218e638086389c0b03040638032837706ec0de85be9c07103c1f04e01858e047a6ffc413019d10d607a84349bfb03846fdc06100d937e60708061077201ba36ac7130da937de07781209beb12ac2f44df381ca0a82358c4170d261c4c358447988f216d42394df1885a10bc2de82c91bdf07740eb80329bdb0a1c12146e38e2e1b8a6f5c5b90b6a148428d828b03e937a621384290065) (ReplayFast.packedGroup 6 0xe645824c7d80c23e941a5c34b18f93e9616f838d1f453e7e361867505811a261c68e4289a718ec34484d29f1f0e6c1d08da685bf0b7c6e7c4cb09c11fe60308de51b9d150623487f90a821ff216fcf8f1f3e0b7c6f24fa183a60b04281c6db0a0537961cf83a1073637927cfc2df07663e3e16f8061073a2e7c0308dcf873a2ebc030839d072e2eb216fc2df1b9e3e7c7c7838d1f420e3c0308b951f47113c7214fa185be373c7cf8f8f174701845d64aef97460fa45774f8f871a0184012801707320e4c7c78b8e9f3f373c16f838d00c2009400b8b991f3e0e947c78b8a9f3f373c0308b9e9b9f373c1ca83a709be37726e7c2df09be373a6eac3b11ba1373e1c68025002e373c1cd8f8f1ba9373e01280171b9e3e3e227870c9c87009400b870d86fa15c41bc43b387660ebc1d88de08767376c1d98dde85bf0b7c63e806106972bec1d88c7e85bf0b7c1cd83498742320a16fc0611f1e2bfa16dc51304ee188434b838900220d2c1a48e4305be0b6c2ef85b10e193e761c98b8e9f033e045a947378e6a17bc39b45238a4616cc28f4f9b804a005c2b6856b06f53e6674383c89f2f0d1c1e44f9583a20d027c9c56d0ac60f6a7c8c06116ea0e645bc4f8f80c22c141cc8afa9f1b018c0308b1907322c427c5c0610a6a3e261c18b9e9f0f138c27d412d82922c42094c12d025238e275fcebf01252ece1cd839917653e162e88f709f0707fc1018b6c9dbf3b7c7754af79616052c57b4e03854a07442718eeb0b9e380a2f3c5d50bcd3e060ff8b6e9eff0e846624f7d80ca0e841088d5c9ef7082c5984f79820e399433986c11e413dde6368af7042231727bac72d0e460e0c3954f738412080c6834f7180ca3dbe27485209edb37ec00e81f48c1f183c34c839b070a00240354f6b86860e441c248e38086238a2c6c58d09da146a7b4c0bb017216627b3c3f11ecb0d341ec4f6381d605e40b144bd897a0cea7b0c1c303e9059625881648273062c07681389ebf03740c1809e92cf0d542df48ff889e0f0a471c0db00e11576208855d06aa0f6a367c6f50d9d22de376866a90cb219445b8843020e23fa45bc103021222da432c86511c604144b34f5d80c6050401380ce9eb701940fb8029019d1b36366817a9eb3108c7abc5db0b7d3d56213837a9ea717542f142bd86ba111c35f86c30dce19d428085ad05793d461ae8f4f89ca13ea29dc35b0a7613ea7a6c6af0dd13d2e2ed84709e930ac408a82ce9d23006c7484f479a4a350c2a68d4c9e8b14c44104f4389ca13f476fcedf0dd5158606080bf010e02142d985d10ac13d060828f209e7f1b243414f3d839e140a251c4a31e213cee0438083098d2f7679d8bdd07ca2f5a79dc3e707d232ea79cc5d10bc93cde01481f49e6b12847884f338d8210fa2b0c5610ac6165a798c4a508a13cbe27e86db8dce19c2312c4991da516162c286db0c4930c6618824f1a313cb6127824b18412fde5fb824d1a113cae0e78f2989ca13f2793c53909f93c96272822f0aa13c8e24e8e929e37021c0418f1a9e43107424184409e3f139411783c70aa93c7615d86750d853c6e21284c89d5702f47554f198dce13ea78bc1cf1dd53c5634086789e2717bc3da4f118ba6179a787c283037e07da786c04f014507160e281c70b7d3c2e0db81f6879f100c1a383891d0e0f3a784c223043e352a783c0df04b2028a782c0e51c813c0e0728f01833a033a77fc02f1de637a4090421f843e2dbc1068d3a843f0884103821f16a53bf677d8efd0be217cc5254efd95ae17e45274efb8bea17bc2fb8a4c9c3b12642118e1c9df313942804e7980aa0bb25ecc3e707ca2efa11dc5d30942178a0b0c51317b1057e02881248027062c0768160801b101c2a6827501aa0f9c04986130cb21a2c1c583cd001a004c73c815f04751c5602087148c570ea421e806b0c56043277bc05500653bd60d9824f04693bce27785d90b7d3bc6205850d070d3bbe2ea83190bcd3bb624c849f06f1099613282a381be028a14dc2a301720a6a775c4e309f91b7636e86e09ca7138c7294ee98baa1792773c42b0989049e078816c8247049c00d81229dcb01ec03c817a9dc713641ed4ee1884a11421c0c4a71db90dde1bb801f07013b7e33a82b89dbb10942294edb8d761b8c27d85ab087d12e626684b89db3109422b4327865e0c9a76bc5db08f53b562ed82f29da7108c2294ed18dda19822a9c57d0aa53b3e35e868287a70f4c2614ecd86de1142765c1ad0356033a764c11b059d3b1e33482569d8b0a9c1944ec380fe01f4411c4e50aa91e8e3d185f310453b0620f84b683430a140d04e7980fe101c30e4ce9810239e2377c6ef0a2d32ce02780a0991b0b1c02881e49917322c0c58cb299173234645819319d132360c8818d032a3232659c18f031a32ca75fc6150d29381e02d84690df6381c09c4ebd81ee399a75dc19f01ee05b275cc0f1032e06040b64eb783c2078c15782ca9d6b035401e83eb012913d627a85be9d67168c14f465b80fa09cc32d862700261a741c24e3b80fa09cc71d465b80fa09cc190865a9d631c441bc4eaf883e12ca756c2ad05913aae013813e9d5300d41d383eb00d638ae71580929d4f069c09f4ea5803237f2751c28105313a3e0318e8e9d4303240d74e9f89c6140274ec2750c4137fe0d48dfe8cfb126c211867c9d03)) (q (ReplayFast.packedGroup 6 0x20446818ec30dfa1abc1f684f91aed0ca63a0875b014e037437683e300f601f439880a50146007400f804d07b6033412087490e9a1e143e182a70d0a0ca23a4c07b00fa15ac3a3818319911d1e0e881cd0e911cc633786ed00fe01e42b9856f10223b0c37e86af07da0d7c1ad87ed0dfe1f3a337c6ed00fe01e403e88270e9615ac40681d304ae199c35783ed06be0d6c3f586ff0f95198e03d807d1d89194605c80bb048200c41ed40a78eb61d04376807b00fe01e403e84cb014e209c3a5856b101a074c12b86630cc2199c3378e190d5e12d41f6880306ae0d7c1ad87eb0f961094228845709521cc408087471051029e3a0875b09961bb43c887bb0ad61f8405381e100fe01f403c8c170dda0f8c681865104ca35dc021821d16bd194603e807f1a0601e460b86ed09961e441f18d6b0ca2036c10a8b5e8ca301e403e807f182e01ec66f81830149029e3f087410eb61bb4265879100fe01e41d587e70172090400e81b9014e037c6218651040a2fea053c07f00f220c437683e300f601fc06d87e3014d1f9e3a086ed0eb6132c3c883ab0fc21eec2b587e71bca07845b54de580f201fc1d586510b4609ec6218c450482143c0e3851f8a3e1e8a5b5c07900fe20c65fd865103fe308a3f3c3ab0dda0f8c03d807f014a028c00e8043009a090413d87e38306335c3f18b39041234323f1c1ff04062daa3f0c7410eb61bb4265879107c601ec03c807d081e0f6c1ee8031003e12fc1228be50fbf037405147c380f201f433281cd04ad1eee41885f30f511e4603d807f00f215cc2b788111d861bf435786d107da12d41ab835f06b620143f687cf084a3cc23a5c8270ade1d2a3adc5f10bf21eca3acc1d304ad1d1e18882c08dff129427046f98956129c3e1835f0f751bb603f807d0dda15942b9856b0ae21f843f187470df2154c3f346f980f201f437f86690eb11bb637c807900fa1f7c2ba856d0ace1d24408880d0dda1d6614a82548ddb01fc03e86610dda154c40b46f980f201f437c87590eb615b42b388270e9a3b0c0e98ec70dfd1d6e3ac807900fa1f8c3a3856303a61f8412b8ed11d851d662b785750fc51be63ac875b0ad215d437c87e08eb301f403c81d304ae19843768ec30bf21d623adc7470ace1d2c37ccec309ca1be4364875a8ebb041c790475b83a23c9a3acc7a70ace1e423a0c7411bca1d723abcf4b1cd11d062b1875b0ad61d6476186fd0d5e01fc03c856d0eae0fb42b7874100fa1bfc3348e4309f2095a721c56f0e8215ac3ac85630eb63b0c37c86c91e55384e2da85e29bcb17c43af4dab8a5a3c5a6d2c27d03f535be29681cf1abf08a47758c7d8dc6194a5d1c2e303f12e5e0db81f894eb16ec2904a718b7a0bd23fecda51b5615346b747f986be3be23edc39b04ed1cde3998a7b0af629fa399c57f0afa29d21d9c5d909d2146a1cec3b3073901be1d98bad00de2eba1d9cde5076512f62a2854314e103f607e84bc8e5706e40f14689884a13122c8c1a3024d163e27880328a830d141f283c8875706fc709434981fa130419d42e581ca0b7e14c856f05410b6e07782e5027d01762c780cd0b21015e031806100ae01747c68b1480bb017402b806307363dfa02bc05d05b60e541cd83a100ae375a16dc0571f3909c60c180a0836b107c21f405780ae0eac02e82df036a051c1c68e43094e2e8c08080611f36189426f8541175506d61d58737094e0d241d587370bc20e3402e8025002e0df47b884a11ee9015e02b805d07320e6c03081b507ea2bca0dac38d00ba0e641cd8061004a005c1bd8af3016a005c2b980a280af01741d582df01d2040401d868905b6189426f805707320e6c0308ba717660f9c23487da80af137c06a807907320ff41cd80c500ca018402b80230aea159c1208b53174e2d8c5d9834704e206d40c9861e85b70b7c02e83ab0d12035403c839907fa0e6c23e8101018e01940308057004a18942538b5309be2ecc0c984690ffa0b6c5da83ef07b20f6c257855f09a22d8c300827101611ca625f816e8ca301e403f8c088beb0e546eb43ab8ff201721a4c06106923e445bb43499f1e0172136c19308d204d202ec05d04da01941a48d5f0412361a1a4c3b11ef909b61c6826d04ef31f41d383ab1bbd09b606280b5004a005c7cd829f0aea15cc1bd405d85be017413641b580fa06d42fe426d80c209b45cd873304ee1ff42a38b9e84ef01841368b9b071a12641a4426d871a09b421b8061087a390c5c5426d80c2018c588814b08fa04043948ed30e5501760308b9900ba01bc5cd412f807605e4086405d80c22e640318b11071a009400b85f5026204bc26f8b9d00ba15d42b9837b1f3901761ff806500c22d3406280b51f160174136827716d23acc5d0405d972e01940308b4d018a015c01186210ca2017411f8b5c972f0314030802300fa01fc5ae8b970ab609027c5c0c5016a018400b80d501b22bac5b480a30ada0a7a02ec1b504e23e2c02e45f58bea1cce2538fa28beb1cd41c680611f4a2e2c2fa8f9b0e653e961ab8f9c9f470e341a4ce431f390b7e1a482df1f3b01847ce8b8b17320e945cf4f9d80c23e746ea8b949f3b0e4c1c78ba29bab0e647ce43499baa0eac1d383491bbd37561a482df18fb37546e5434987420e6c1ca8dd705bf0b7c1c68fa318fa3e941a4806115fd3e9663e80610736) (q (ReplayFast.packedGroup 6 0x406e80d8cb0a03b0cb4441501b828e2e0a80ccd330e622d92433c05306f204941568710861f219c184830f11292a4e54982ff062621f2549c9a1060622524dfc9c7066a264a4c6c331065e263210fc21f044a08841078b4681e703cc07a85be88ff11fc699821116c922fe4df832d13cd11fe105822316910f0645f83c1091a11fc46448bf952622fc2438a649417282c80c848d08fe222a505ca0b13da121c44448b39166285a531ca630902298c247888aa033221424189ee878329a424188a2804b005c012806106fe0f02533c27b0539237653385f90be62372533c8930be2225a531ca0b09122222450ca63114212342418a669167289424188948917122c24888b2a02f405c2f985f11255405e4a185f9125d2a4644f85f11145298e54888bd090e298a450c8a108fe231a281c50305713a9e23b8ea708e140564f7898f0262221229dc4e50a751d1602b8744a027389c1de486792be0c4c4334ee39dc61322808cfdf1c35403e38785dea01b09fc19f4d6f854a35ba805c49f0775402618d85e4a00f16dc2f150058be624d215ec1070579400e54185f313f12a1649685f3128927ee54285f313f53f767ee81b4a003175479346b38d4e1aca7ffcab91ffb17447934ffb817613727fcc5f31fef17e455e4ff594663fce2f88a2e952b0d7429f8f3c941b28342fc8a949fe3107c2108a909fdf015c3c64fdf9fbe0ae2763c1d31d8e3be27f6c5d70b7e163e277858e9fd713c40194fe980aa0dec7f3c03103c53f961848a4e9fc7126c769442d885a3bca280ce71082d0bf615282fd0a013f8668187f89fbf1b6c77c4fdd9a063be2303c6070dc13cce1af841d1e661fe27b8c1071ee13f6e29f80691f9a3cf238cc0510e313f660e8891295130d745444fd78baa3f5618c85e49fa7051c6514fd18cd21baa6b7c1d31e851b3e0f68d6e8a2f07b428b454f8d9e153a7e7c4451a063d3a775c52b1dd53f3637486a3076d128e18d84a29f97073c4934fc9863a0b2a649c131052607b46494fc785163d827e2c42d1bdd3f0e07d81429f830a5c48f4fbf881e0f727dece2f0d293eee3ef804f031114060838500836f06dc2904fb9881e0f6a7dbc3591c213ed627485088fbf1f7c0c44fb3803a00c41bc44739cd211ca7d8c0570e453ebe18a89609f5b020c0408188848309ec1204fab869a0f6a7d4c34d07bd027e025809e9f4f1b6c77544f18bb213c42df45258b7216d40f885249f3b032c7ce4fa59412023c4974fa38bae16fa7a6cf4d1df13e7605d81ae9f37109402a805108ad089e63e82269f231b9c6d54f8f9e9e3cce79986e8955b10745564f8d8b6e17927c5c10711953db67b68a8e9cb7396c4a24f7f820e11027becacb0be628ea76dc35f1db53dd605d80cd05313dce06e809e8e53038c3944f71891a0af278ecf1d088d3db62fb8a089d673acc37445b1854a173c2d8451589ce160c28a4f4d8db60b027a5c5d905e93cb60728ea10531140678e875c82af1b0c31f815687db0fb47a685009e4f12ac2f14f2185f2179278bc5dd0fc1259e1ed835312cd3c262ee8e1a9e0b17bc72d4ed792ae17cc4bb4ed1811e0fb2763c6db057d3aa67548bf98bee2fe2762c5af08893ace36084469d53242c2f988f2951f281c2f98a8e9cc307447754757877601241e144798eae11e272fc5d10a49395e2eb85249c8738ec2f985ef146138ee51985f7157d1f8655585f30fc12aae50c85f71555386e72b85f31cc137966f28e078bee1eea6f2c97d0be6257a6eac02d005e091c06683e099bf03240658cde9aef00bc00f81249ad712842e984709a071b043744cdf848e00c41f04ccd88221652552c4e919912a7e54f8aa49993174428d4a9f8afe2a7a53bc57d0b0629da5ffc57d0b062a821cec42f0b7d01be1ce806e97f317bc47a4bf7885e04ec76b4bf38be617dc4f44bf19d8a386c1a04a1597e228642f88a1497e317cc2fc8aa8974715ec5514515870614525b5c5f91565155e27385830aad29f61ae8e108e671ccc53e483189561382414c7e7101b17c42fc89608fcf25ec2f9895c8fc7065c06747e18bde285a3e7c5ef14791f2e0df8283048d1f0e14385948f7717bc4b0474d80ce3c223a5c18d1c75183e06b860e8e93038403947479e5a2fda3a0c1931c0d04be075812e8e6308347b9472984fa3db237dc3a11ba905960c781648def035472f46ed84fe3c1225cc421097119be06a8ea88cc3017c37d4651806a1bda0e0c1c1174515061fd85408a3f068c39443298332050207ec1a301f9071e2ad83f304be194428f80a2814f1d0403c807d0eb6029c2b185690aca1d3440881d304ae198433f87ba814f1d6c3a080a70cde0ca40e387310f8601e403e807f182e1bb42b9825d10222fec76186fd0d5e0fb427c8c428e630ca40e3807900fe15bc2b587410e6207845fd47318ad615bc3a341c78e821d6c05387310f86071c194807900fa1d043ad80a70e6215ac0f0874717e5147e00e801f048203341ed41c78e821d6c05387310652071c143827b0b49071e1d5856b0dda0f8c03c8241006206e40e383db08221d1c5fc8bff17e2144c28f43298e821d6c053832901ba19bc3a4874b0f871d343e186850f77198c3c2474b8dda15ac3a547918306337a3a5c3e301460134052874700f601fc0c18ccc8e931bb403f807900fa15cc2b7826704be) (ReplayFast.packedGroup 6 0x22c31080d516510f3e0438b7f01022b9c2e8802b00323ff4563837d0df62dec1fb812987d21ee2045c18b01da0d1c201846909621d0433083cf0d2a1a6432186a70c7205940b183c9026a08c4119808b011a04a23aac5d10bca0c6440a87610eaa1dfc29f8ffd0ef51d5600c802903ca0214041832f0f3e202c3aa4761803200a40f28085010620643c58761101707444054815803200a40f28b35017e085c1728b6690172c6c1908b2e8fab20545ab853f10161f5273fc08501062c7c5848b610cc23a240b24b578a7220ba3b7cae3165e09445ab472f86422df22b0c5610e5e02fc05e833d0edd2c4605f80bd06791dbe0418b25010a2d745be83210f0d1cbe2e885e5010202fc00c808500521cbc18c81e5166e1dbc17282688edf412c10b8b688e5f02fc01481f5169a020c592808516ba02f4013813f066e2c445be83211cfd158639790a30a5a158405f8019005207dc5a6820503da2cdc3b7831903c9428e2968814901700ac00c856d0786426c1df45618bca030405f80290ac217542cc81fd0feb2e842878b4c8e5f2084397880b0a7e0f0c3e4472f901602fc05e8027003200a429f81f70f922d3474a820f040a05043fa872f16ea2cdc58881310bc207947ea8772a1430d7c7a748df8be6237a84fc0e10c4541c624f84d709c13e062f78a268de705dc6b0413781d204da2d6c5ad0571181630286f29e071a4c3464e478d6241ca6b0c0d520e60f9c75f4d1d83223f1201cc0d700712ad62f98ab4995b010483845178b9e145a16ecd4b195a0b746ca4b3b96760e7c68e4d5d803a391a69dc4131e0534de0f682ab05c1301e6038f811681301e603820904063442603ccfb042a34ea003cd5d1ac234dc0038c06a13b408c18f509b86fe12941bd509980b2426249bc297126d426602d805f1621036e02180da8c0f107c272835f09f60f1c30350978c4a126402984509c2b383c20e8e1486470cd41558322a12b36442888d3ca0db17bc44b4dd99486273c19a899a9acb0a1c12342138b9e07b48364207842635941038d7b03fe352a6b2cd65042e08146994d659a0e082c67a42138426088410d820f19e5084e1038201042634ea398c21f0e61081e6888cfb040e344a6adc35b09f52b1e25385e295872b0c6ad850d1ac92b0e288850f1bb114ce56185330a7a150c5604ac3a12a2b1c2988ac2a12b14b429c8acea12714fc5634f379e6e033a607c209181d1b9616386e4a12300ac1bd508f81da04d2846c0ed02c5422e20784bf1ec94226641839b18fd421e2078f64a10b00d40354c4f8736313a840c01b21010c961558324a10701f403d8be4a10300bc1bd46918d22350416e8d908d230b6416b8d4e85071a4430d41bf837e0a0c0fa504181ee410283fc34d1f7141f60778142a0f70a2c0fd507989b213820f3c05503cd1b5e7c682c8888f041422346ab8236388232fc5b9098a13241aa8fb88cb3103c1ec44d189a2058c32186d68c4f13b428e461f9bd211421e6c42f08ed08e602a8ffa846b17cc4f54097832e05b204ac3470806017c03f818b0c4e187c3568e510c2a0f2411a815d012d00362b685750535001e2a6826f080e0f9c006824d0012001c1c582370cbe1aaa006c3e7049a153413780d9080e003404a86130cb21a2c11c815d079941de0e181f8a0b7058c82d806a9ed710247b5507587fa11947b5507388060d1c1c2451f81ee147a315c0370c5541c61a18391087a0d823e1c55f0f8541be20e846aa0db0aac19682e0a0d716fc22582ce8c1f0ff4307506981de0ca277fc0311dfd04a602d81288cb7063432d4039874e00e4035506780a638340905065808a01c2831c05306f13c0e1408f02a0c304ec23b505f82760bd206dc0db014527d64fa858313ed41762f987ae8f6b17bc2fb87b4a0b7190c305486b865e21aa0d4c1a90679409e1ba9026a0b3065c19d505780a604924e0c9c1149d40ee0ee903aa0ab0c5c182886ca0a70c5c44b4ef3855a3bca129c22f04a53b9e26b8ee6a0a308bc81b904f916e1542826c36b084e115a7fdc0871ff52456198832f1229412e05980bf0531412605a80c5053105ae088816b0311411e13d8242a08b08bc191504380920012820c19f028140fe149822a9d473da475146f7807a1bda81ec1b904893fee1a680329f8b03a409a4285850a091a1a9c35307b1069617a82f1034a05021cecf57073a3f127f8c0b71ff5379e14481f682cf059c0cc80fe928b379c4a249c193d20cb44e04f57855a3d5a382c70505dd2ab6219816b1dc6130c26283db02d6381254bcff1155a2a5a80dd01b18e540ee6f7902f207540962ec90190b7d26364c69024a0770444165497f865e25fa81cc03700d53f964eb822f14911cc67f28b330e6233d281bc1cd068140d617a80fb0b7d379e56a822f13d1378e6f18bb31bcd40ce1cc83b116e90e762ed839ca0630444019502f855e0ac4019502786d6409a80cc2b3205d0c3e18685ef061d3f967f29018a05f0ad4019502d8b321692815cd83170e08246ab5029963211a45cf502782364082812c9d5066a2682811c2d1059e0ab418e50219e920b3c1578032a03f26742c1899a9fcb08540ff8b4894c7046c16848b394c622ca7d7cb791af608246a543119bd200cc0898452861b0c441868fe512f90c4644b8a4f06222582186c30d1f5d261619783311309)))) (q (q (ReplayFast.packedGroup 6 0x105a40fc6b7082d206e1c78e809033167420d434587f60d141c5421b97822f247368bb704362f12405c27d05c91fc603080e3019d1b663888ef68d37069c0a04561833239722a4c01b0009086e10e821715b22eec10d828105c9086e40c8bc71bf22efc1a1880b17961fc42868ef10b3a2eec34d88e50db22edc2b085490436177484e8bbc9033038423e8815077601ca40ac0491bf9168606c85a10835202e1cd8397071e2b645e38df9177d0a1e14384110abe0f6c01882468feb2f243f8c223042e2b647368bb688f73a2c23d47d58faa2e441cd8dd28fab0e3c1ca8ba88fa30b2471087c980a204823e2cdd913ca0cb44de47bf937228f419689e28f4b1e944cc833513991e96198832f130d1e7e6ec8331065e26223c5c78b122e246c19a892e8f17245448c832d12391e0e26e901d112d137626e887e8f0326344e0477f816e37ea3bec77d049e092c5ea477d979e0934648477ba0323b523bac5db08e91dce21082e68edf2f6463c476b8ed632041f48bc48ed70fac1f28bc28ec7035c1d7841b1cea01aa3b0ce710831189e2e885870c4d1d5600883848e5f1cbc6898d4b04062de2397c72f04220814599472f99ea08745a44219843233ec1128b2c8433086410d8b528e371c6c3978ae504162b82397c2110446300238dcc25181e2bca301c21f08fe3eba26ec86b10d913561028211168509de7bb8277160a0824632427784ee082c57a408d980e135404684dc87830f042f98a0a8b330cc44bf4593935a277c1968a188a9f27844d7832d144d13566038217043a08145a344b3914617cc442444187360e3c5ca440581c601ca1e7c01d00620df21d9cbab074237721c4c11b1f590e1e20f8105088102160438081010a020c0478c1717ca0f1c0ae878285d3129422940078f6a001a173c3c70a9e12ca13bc21104463172139c24f049a31620fec5b70b76146a058cce70a22334a010c3a104ed001e00380bf0cc200840588fd705ca07f2058c0210baa3f5405980bf0532089410e822300b2021c040807700320214014808303be02c46838d0d1996342c5fa8cff03ee0ba41738403068e0e84068850b192234241c3818b04e6180a0fec08100320214014857303ca09a209cc0bd016606ba058c0bf01660064014829903be0232010c021010e00a404180b1027207f41e78deb099107f629685350a6204e426a8f270f8a15ac3e840b1810e020c2638021017a030405980bf1e6e0844058833f010e021404181fd199e34ac69384b10efa1e6c196876a83fb008405e80c1016602fc79b821101623aac041833f19160164043808100ee07f466b8cd517c6321c66984050742034423482730c0641ca0feceab017e02f419f8211004203040598f37010e1d8c6a88c971a9e12c423483a10f7e3a543f840b1817e02f419f8085010634b46aa876319b102361088223043a33ca045d0371d32094a003c08b0ad607f401480bf03ee08c4046808b0aca03042c980b10baa3a947938007103e15143e44007800e08cc5aa4007810a0e240438ac30102020c287850d000e33521c4c3890a1e143469443899aea144469842338a222e820fec08b011a07f41d94231817e0b920fec56b0aca030405f8594811b02348258573011502c67a2882e811b023405f80bd067d02563b7809515be092c5724095849a093c598408d81161594043808100ee02140418ea503fa1c6c3ba882b0f5e3aac3c3872f065a2c845ac8ae716fe2d9c5878231045e08cc0698403068e062c0768095016238e41e38645011a058a0fec08b1d4a0e243aa81fd0f490e260458ea50aca1d540fe856b0ec107f605f808b0aca03042cc802903fa0e243fa4761817e03042cc881f104a1dcc40d857d06622e223aac565018202fc552856b0b291cbe042808316ba1cbc59243898a220e223a0c5b714e9198682e88368ac32edc27c8bbe89ab021c04185b50991022e75284d5011602fc05e8561104220943c0833d0f4a0cbc2ea80bf003200a47ea81f703ca18065a582051669158604585610a2214b405f80bd005220643bf833d0f3e0cbc0fb8b4a89bb3dec59644d5811615841c48511079f20942f987a4871302fc01481fd017a02140418b45163a0cfc3b18b4a86432d142a68b5481172c440454165868e100c1c983e91f320e1a094c44f06f9022e2858561010e020403b808501061f543aa8eab079e04a4645808b15b62c2458b8b1304e610241a38b1500be03547054129879e04e478d8165064202140438b5f01022b8c01580191ffa0df40948b5a864304e478d8087010200ac00c808306422b745938ffd06fa2c8c094c3f70df604a20b2c1391e3600ac00c8ffd06fa1bec3bd4139818202f411d84dc811717443aa8f391d560f3c2858081004e0214041808b15e22cac5b0832104e604e434a8e510c863bd40098b3f02ee05e47008b028273021c5d28347080600ac00c8387071a0e4c0b28b92811717442858087005600640428083081211a40458b2716be0c841398139071207bc1a1838d171a0596563837c8273020c0438b27010a2d7c0408aed0d2a39443218ef500262ce40bb86e515f9022e28580810106198434a86430272022c56e832101da059209cc6610d32180431c8469081206440428083163e03b425881391cfe0cd426a408b8a16198434b84090322017c03b808304e6) (ReplayFast.packedGroup 6 0x15c19582d50f1a0b5c1d08691195d0b5e032806300c22d2c16c8b0e85ab015c032806300c20b7416b82d5160e0e8464c432b8bea0314061833f0602015c195806500c21db418482010c061d4c0ed904886030cac03287670fae1f041988f8506021e32195c06506561d9c3eb83310f1a17942e883018f8e425418087228657015c2f285d10ba60cac3b883010e590cae02b806300c214ac19582dd0ed20e0c6608b9f029a1c72195c78d1b760e0c3b442dd8656019403182dd05ae0b5464e45f58eca17d23c6c06500c60b745988d568ecb17bc3d845f58bea0314061806500c61eac3ed8fef0f1a3cd43ca8b470ba2175419f87a10eca0e0c3488caf05aa32625a3c5f50bca1eaa3edc7ab1bea17d62fa87b08fab08545a845f585f217d47f7806109561f522fac5ef0f5511062208bad0bea377a2ddcd2f041a2d8a0fec5bb0b6e16f42908fc703f911063ed8441173d2d162f185b30a112a062da84a91d9929be6e48dbd0a9a35ca3f1c0830fc5151e3348252897b2a0429e84bd0a8e29ba540cb4521262a025a2c53909792d0e1f5803d071e0d0c3898f0306c52cfe25f833a897701e403f8bec86a712ec20783529287250c1498a4c8817102c0f743458a9a0d124a0c293052e25024dbc07d00f201fc60b4433866a274a218c433086200ca4cccb3f136e0c544cc4b3f860a0bfc51d4af597ba2bd45ed83eb19852ace2f98ab2853f039414f4b39833a1382599c4a109c12a362278122950f2a1c5b8814915f12a1e0a3814d18dd23b66268ca902a22c3a3bcca57150e0d7454644758ef211d44764b3185b232d2597c1cf1fb109ce139821a898f13642634705809a3dca2bec57d0e092cb603e8079182916465918e8720e513ee1af8eb309f503f607e859108a527560e889d50a5a3e9a595c4111ec92ca629584e31ab527561848f9484271e9478a821292bf068c0b849178b32276a279d019006613cc7ac48f580324242419c5f30bee20ca45acaf9029e31323ddc7bb12bd1f561e18fee8f5f3c4c3d7428991460a243ea477b817e40643bd486393aa17bc4eb47798ef211d623a886311e91dee2ed8e3d0ef5218e19a88e68213245c45a810910c523a621184508f7f3c8c72147a5865a0c9223ac32f065a23a2215c5d308563b9c26b84a11d7611d228ec7a50f7d07162dd85b70b7a07143e58d650a3905ce0b984c888d71084266846a88830e64220421385fe084a450c02d11411d36104874c9647100c7cb434587ca0d1240dc3fd1035246e2eb891a8fe3021c3f84b2181a242123e1c4110f852c762308f6a9383061c4e04b1b80f2420a58bc423212d05d60cf8174955b00ac77f48679c1a219a32dc05f0cb529c615a90349143006c556474d85221d32240c481114113c615984f081bb0374659427181ba09c2435c18b211d07a625f81e88fab16d45384585832a17b42c243a987521f541cf839707222e3a1d4c86b162e0ea41d18b98962f372c1d78b8a90d721ac6e64af3894e138256bc1190226163a56ac28903f5069e24e81a71c492b4e2e78d36959f356c1ad8fcc959b129c22948f991f229f252fc42308e523e678c86be90d721ac6ed489d884a3e6c704489b8a6223e22bec57d159e160c569457d8afa15fc566470595a22b5c2bd8ad489171c1409f4485839a073c4ba4481890212142454481890212242478a5e8903226c240889c8253014c094477d95e61df45e94b15884a189424c84d708f12c4e2748fa296233e9c160465385e60bd414481c28b5b04c46584477894e17a2238c4e309f50b6e802891e834f108c769845100a60dec017835108e211dc0d3813f05b63d621cec2ad073913f6329822886c30ff420c4283807a0d8414180928433074c371866d0b5a13f2100c21904012c264d18303112d140e1538502960714a476f417382da05cc0d184c295fb2e3c1f38b8c95eb2f7465c4af381121df46478251193d2bc606a80351d7e39ea573cae710de0bfc4424ae786260c0c4c74ae5803a00b40904ae181723a8256fc0311f6615c41be4adb822e04442c74ad980a60bb2561c2c702bd29d6196833513f9043e21e810e93cb03ac31549e380a201340c4460586be3f3a28bcd370c0a145a4f0c2ad1de63faa4e0c0dd0097012c05049b99f1a0b2a4d7c3191c4126362f282c30b7d1cbe4c2899484331cbc107821884031cbc10c820d04022d024c4c0310ace091236dc1d10db60b0226ac02d0036078a101c4d51ace348c1018bb489ab13545aa821d19f9261e81782ce92ff14242dd82ce89f70d7c27d491d822e0b3a36dc6db09fd246e277851a923317747214917922e23f40818964922f041408388e0849b021c2078f00849709346128bfd0496307a48ac91518a232ac0a88b14922b245457f814d18e124560a4814716ed228e2da85bd05e507de06481f690d71f541d38b9a906f18b408647f5845e0c8a3c1c1d9023a0b3a356c3ff032a1872323c28d1c81186603083b90621137626e878306620cd444043c987fe03541f384b102c6191c32286ad0c320f240048092849b09346b6824f1a210936128824d1a09086e3fa8bbb04362f22405c27b0541086e10d8ad90422202c5dc41c3838607da417c0491bf51fc620882810fe11c4e1fe838f0e25157e2af8d6487c313141f04525856614942784825880209e4310482187f6)) (q (ReplayFast.packedGroup 6 0x67453187db15c23e743ae8a2711f219f42398fa91c862ba450483c7063a30a2531c5ef0bba37943e78d6f125d27e6182848f1e2d26664fc85f113f91fd62b78efa8b5315bc77e43058bee0c1229dc36b0a750c1672a830516a50ae615c85a90bbd1e5614989388d030a54492436b85ae0e241b58794860b3bec2b583048b8f07b44ac43058bee269c2e385dd060a26642ef870f0d0215bc3fa8a3c8a77298c08d82d700aa3ada182c5f70ade171c4d383050bbe1c3c3718f291742171c18285df0e1e1b8c79485dd063a2e942b6853a974b12946d4453b906614ec0e78920974315b40e78923070e2482486c1d1039e24325cdc5ef14110ac62db82b096b3204c66345cb8286051407c816688d7172c23547718ee22d1e1c48b4696630e245ac48a187122cc214fc27f053d173e01788a0897701ec25d45178b9e145a0d3c5d3034d1f4615687d08c33012430c44d1831e1342087c041021d2bc61f38af095bf007456f49e582a627921e4c18f079118ae0a9862a8f2b1e544bc4b938bde2ba25c7cd9b1b3e0e3c6d3477187121dc24fdc14709b9049e07883db0196049c4fd4b8d80a60dfa5c5c35d06b622925bfc56b1df90ba61748f308f8f108c3128b17022a1f1a5b0c38903be27747644b5f828e331a174c37106ce23a438e82e8968f046c0ef845703ba2d1a151c2610545230601886908f8b050c83e842908a51e7e3cf87c48a5314a44604b5b82363f8a5acc11b05ae0b2c4eec37106ce1e32196ca09065a27725abcfe5125d0ac62de82b11d4d25e616482d1022e1e321dfc3bf0f1a0b2a2c2c5a512f2148a206c40d0b091f2616482cb09aa1f223ebc2af0fad06de0db869096a717dc2f789a28e231c441bf447389ae11ca5a3c1d70e392cc608d904d004a114c21487348df703c476e402180421bec5c583a517312bfe8198b77074236723fac929146e1fd44e64a698be629a2556c5f314711a6e077869a8a0b14145564ad7885e2b5a4d3c9a71df52bf628485b908a12bbe06480b70539269e2b589a695d317dc7d28bf895b70e841cc8afe835306a476a4ad78bb64182556c4490b7d1f3e2fb87ce94eb0d9c1884a718062007c0f149fb8d12103c078c42502e603c426447f98f061fe23b2c01f0ec927861e187571bf5269e2f785f70a7a28f2474c11d134d0dee58b849906f623a24d3c11500650bd607782f4930f29c40d24917906627ea239c42308e523e624c88e888e7189424c84728fb7046c3ed8452906717bc2fb89fc8b3316644c7859914ea270a2ccc917065a16644d346cd80aa1c7225bc6cd096d208e11788228db30b0c36c482d88ae0a64214842703b20754019481da1021b62409c199028916462588590901f2bd416c814d101e204c1f383e5184d204e6cb83eb18510b6616c8aef07ca0fac576480f9856368c1f48d98901741640c447f983aa1c723f1c11b004a116422980551ea91f6e08d85bd1f911f5e57282ce81bf037c0524017802e1f8a218c017086113ce00b84f28ef7005c3bd47d3802e2b5a3e6c017130d093600b824c8b1f005c2c747c7802e3fb23e0c01715b51ef600b89e08db3005c36c4239802e08e2323c0170c8d1ec600b90248c3f005c30f47ab802e34ea3d0c0171ff51e5600b903a873b005c1ce4311802e0c423c6c017205d1dc600b90268edb005c8104769802e40623b3c0171d091d9600b8aac8ddb005c376475d802e33a23a9c0171d951d1600b8dfe8e6b005c6f7472d802e37c2067c017019d00ce00b80328e3b005c6f44691802e37aa185c75d06163e7a02bc6e90d82015a2a3c5470ff10e1e76d900e864b05741c38ecf064917d66d581cf0526151e2a386ea8af30d7c4f64543832e06040d743cb86d211421dfc017022e40c2173c0e510150b76077814085b32bf4574416182c22f4214cc691059d077e08d86911d91009608d80251d91031e247810509f503160828c4a81870d7427188f8816b174456340658af20b9a031c52d1c0501862968f8680af120c70740258b7a114a011cfd318d5005e02b802500ca018405a80c505320234011801703c6141c1df405780c6018405a80c5004a0a640328023018602341e58277002e078c16c82f900ae17d43e9874505261c742a1856b0f99018e0118017004a019403080b5018a0a6404681df03c60b6406182f900ae17d4031823b06323e1406384ab0ece1f1c3a28c930f79031e05a80c5004a0a6401180c300ca0184046801703c63e1411d82f900ae17d416e87c70e8a1ef43eb856b0526031c3e64723958e129c180c5b508a500962b7802485430c7c800831a804b019403080c5016a0a8404682d901860be402b85f5004615cc2ba8c8d04ee0c043e0880f004a0a5c40985430e390c0601180c300ca018406280b50542023464682f900ae17d439182970f9a0c04012cf270b6a178422980248e47018406280b50542019413b82d901860be402b871d0a7214b429e87cd103a3ff4416471d80c601845b7814719490b6606182f91f620b7406182f91f6217d425582d88d2316f422b432b820e0caa19fc11b08b10cae76282ba860317dc41642d5815601aa063c0c7018a018c2bf859705a90b7603083c285b317dc39a42d78236115c2de82ca8187030c41985f481873ba406142d5994e36242328d8c818737d406280c3067e17d403280630602) (q (ReplayFast.packedGroup 6 0x198209ec7e11c3611145474111861e0ab427b82f9041e04440d4813d085a0efa09ece210f82045c75685d9055a39247a582f1027a0cf41468e5683530444107830f05f20b2c10f8ead03b2388415689f9044a1dec0d487d085970444107830f055a13dc17c87c9043f0ab43e34111841e176418782dd062a13dc17c890f05961aac7568e210222045c17a81c903aa04042188a9711b615d427a821e8597083c2ec830f055a0be4710886103e60b2c4fc8e3105e50b2e18782cb05f20ab41078e210eca1442165c30f055a13dc17c82cb0f9113d622288ae8597083c18782ad09ee0be47108ead10c20474724421f917a0c4c50b420f85ba0c54165890f11aa0b742d482dd062a0c3c27b82f909ea3ab40288a711c4e3924395856d11b6087c7ba8ea307b6083a27ac4f5053615f2487c2dd101d0b2e18782ad05f20b2a457c8af0626281a46ac52d11a9236e523831311b52356520831311a915f602e857c90c3176453a457d8afa363a187c2dd061d1db62f9886083ef07440e7890e834b0ab40d28e2103ee075475642cd852e0a4c4884273839e1db20d2c2ad05ea09cc16684d5019306947148f0b05e603240a042f5855a3ab47108117022239240d242dd8baa3c82139cae503ef07dc6f382f5034907de17982f103ee0b72128c21b04e609446334b93856a417a531c10714c5261e2dc85bd130d2e3e3718eea888b3f8422246dd8b9a14ac7a886dd0a2913ce09d84f286e70f2c1888373023211625abc56d06ee008255acab514492a2637d8a88905b13dc3bc835f105929d67a580ef03490a1614287cb05e106a609d81a917ed228e19e88a28c3f29d430f4a819b76144c6ab4833818e159c182436d86da16aa0f3cd5d03cd031e18380c70f9d1dce2668772862b17bc18a40c78bde0c54063444586be1112063c0c70bee2e6a063c9a70bba031c41989411c363d3c37586690bba3bf42b785ef0bee2e4c5ab892f13c7073c12b40c78bba269c2fb85ef17f21f84063889690670d5c1ad88330b5712942d549418bba203a416c35b14c10c2e083830a8fb700743ed43cb884e0f2a3f1ca811c45103613c840c8c3322843f1410982ee04221b3c3670c31030600c80c08edb074448846fb86be0d6c53240df81be0294329c5a50ac63da2040c76d0101149609d8652891f17bc50c41278df63b74770834d024d0e1e1228ded0a490c5618a9052818f031c24785a7070d1f7e18a888e8f7b3b241b5889c8ee3135405bc5051016013405b40c1817a02cc05f80c11eb61dc2218c4310f791dc66fd808c89eb25045258941171d06ee0dd84f48a0b278c3ef43718712046c416837106ce1f6c01942a3809a0a8a1b5c77106d622845a382c30a092e8618a9054973b023c1e383ec80c319e43718060971f0a5449645118f060b240ea8510818b07b409880c4969f202c5a78fba96e7163c8354ac98bf22b225afc27318ad2d562f785f7112e123c50c4b4f809e02da59cc56306092bd647c87e093174224582476b894a2a9a198c32f0662262a16cc76b05b2051c57a4aa9889e2aa23bec77d028e0252568cc311ae52aa61128b4e954f2ce40d74a9f8bf227f24c0c981066a0cc44e2498193020cbc4c84a879e7610c426240b7816e202a541c5370a56234a476ca8711d9093e6b88d15049e30b205bc0a3016e0cea4c2caa717fe2a7a4bcc5990882371a397c72f12f236b41d28db68e5f36ec5418dc08a9f153c3978335130a2722553caa917462a9a1d9c3b307622ecc5ce4aad948217cc56849bf970e37041cd8dba930717c455645938b2626fc197833113051e1e3a7822f0f0d2d366e28d810416354a541c38f1b6525e61cc83931b5d237e2fc85f3150522566df8b83073636e2407c5631df91ee646f88948e4f32f41c78cc08103021c0408727101e1ee21dfc97903aa07641df447b9cd211ea59ec35d16e523ee6428b5f175d226e44d88fa917723341ae88ba8f1b113c8334395967a1e341ca83a71b6d2cf66d78b7b073636b23b7c40907fe2e623b5c76b0ede31da3fac3a70fe923d6017837c8d9b0ddc47a8d5d02360094366845291d3046c1bb478d96fa0e3c5c04733967a2d22220c4410e6514463c688e882ab05546a3814f192905560aa814d1935143e5a6850f0a2236825a6cd410a1a3532119c233169a14345aa4b3d9a820e6c6a247d58faa3e0c59e82091a1d1f5669c87d519f12d8e59e8d210736347a5a7c05306f9008e5a7820900452d3e63181471935083e10787fc8467143c11945bb99ea300c1278d248a9b3f9c1be432186fa15d47f34225805e007c090420f844a2d8c1078320844b089410685bb1ace15346b14a09806e00d410d44418e6e2822190c321169d0086010844082a305440a68c4e96c72e9c5b1854d176906de2dc85b5036d2d4e722909f05a12bfe57f8b791b4e0e6c6cf48e991d20b2a574c5f111a12b3e20a8ace94ef0414531c35d1d663d42504ca77150527fe0668e5893f30b2416580511bed1fd61ca8cee8edb2bfc5c747338e6629fa27dc52709c613ea2d5d01308b111ce2128473069a13222bcc5ab08890dd61ad8578836b27fc0da8a008533413414c83750ed91f6e0ea87cc88e710947718688860b3c245a985f720da27e42fb906d060a0c1e2b58efa860b17dc182849109120c1c3fa847d134e17742f788330dfe) (ReplayFast.packedGroup 6 0xb1c0608e45022e046c2e8808d017e16fc460870d1f6a1744722808d023a046c56c80bf0b7e230421a8cc903520a2c2b68567199a16540c283f68353046c46084350ba202fc0df8cc90d220a2c01481a90ea616342c485768377085c1118b34835315bc2b48269199a16540c2c185098d02fe2dc87c1017e3d8208ec27d035a0b7a046c521011a1f02060ce45058e030401480bf03ea0236118808c81830b1c162831d0046174404b81a901823d2408e8b7281832aa40608e45004106a6163830f1f69030604a87d71c8a03042d2858b03ea0232060c7d71cd6168c2914097863a3a6c011409591be2662011c023012a3eb416382310181025609c8023863a06a404b8095058e15b4011856f1fd20702011c097012a0c74101856d03520ddc16382c3213e008c2f0856f0ac6141426a8a71016e00840ad8ebd037605a41a484b303060b644d28a5713d6084c4ec4023812e02542b681a906ee427c1d48203012a0b1c04b81a90ada0ddc84f8b970ade158c28284d514e202dc75e907909660f6c01182a30765080e04b8f9d15c215bc2b18f2d2059077e2b6856f1fd1038e1d8839916f90256071831d012a391482181c1894e116204ac31d01c6129c037809481c7025c0718095012e06a45ab40c5931e22144e189ed11de0c944f840b9818a406a04ac0950ade025a04ac0950352025c05c856d06ed02e605c8320818b22d40a9814b161d02e604a8097035202e42b688e8817302540d480970ada35740fc9043046902560d48097012a02e42b682cf03820b3c1578563048a077c3a483390b3202347ba85a30406031449889330a5a2a02062c203011a0314132801f07b608cc2f989f4846729cc53f8a7b0a5a29ba062c24f15a20bcc119882d14d902e604b809501c60b3c0e08234812b0c7406285e1012e391416d82770ada045c17a81bf1b4a07ec56a80b90146166412580950e8e088c6b442f58ac6023413285990672411c568860105e7084410e8cf685bb29cc37d8a5c84ef2b1c57281f91c8a08d6796808c818b03140ef833c81c701cc0718652818b03141ce831c818b0c7472283170fae07e45708e1707821f5204bc1a9063a025c11a827700aa0b1c147854d03c606f406283010bc50a3e16181d5051e17842ba881c851f15d43664277812e06a411a9043063a09dc16781c1085a15d4391837684ef410c08d82dd06ed08d604b82f3213e008404b82f304ee15d45cb909f0ad2099c131844100ba1c6c2cc8339046a36d41f58dc284ef06a404b82f3058e427c26a8a9102862e5c14d84d50b320ce481582770ace110402e8b890422356213bc5770a0a02dc0c1823505b2156c1eb8559051e1d4a011c27705ea008c0a581531616082c583402380462d441058b6c87670b6411ac23514b90bd647d814b02a62c62179c2f30e920082179c74905e60bd416781c107650bd63a482f3030e0ecc0df8da504d10bce14d82f3059e070404642f385b60a6c0c3859906721d1c04681bf0496025410e8d00818b1784224898c812f06a40628445012e410c179832105e90efe00d88f485eb0ce44c582f5137d0c86391831c85e7410c554806e818b025c0d480c506ee0bcc02a832085e70ddc82182dd95be07e4006808c818b06a418e80c50dca1c8a062c1a9012e410c06285750ad2357402e844103f2080a062c09720860a6c57082dc812f06a417983bf0862025c058d09f0041025e16186e5063a17844098097152215d484f8b971f3a15a413389670189025e84f8b970536135454887050b320ce404b871b205609dc44d8179020a02c453044318e9210c2222c5450a6a14fc5604431804210c457081fa886310b41d9c569076510b614d808c877f0c7425382f385e60c741df909f075210b45cb859906722b846f98b4d11be282a216ce1308a90efe22c833d8e920ea41e0842c85e70b1c179833d1c8a0ea41df442d867216646e28d17043a2e0a1dfcae503f20efa1d9c05d07650efe7228ae11f3a165c2b483b38882080a19ec31706390bce163831d05e60c5e22885b5158d0bce14d8e4515ca0c5a0d4c56b0352410c18e82f3067a17842b9857106d60a6c7d98e0d03f21b64046433d867a06a418e8507073b401c167433d85e622840d482c70ae60cf2179c57303520bcc18e85e1094e0cf40ee82c30ae23ac219ec29b20862b7c18bc1f901190c3e2b8878c85e7159417942f588ea1374082859285e70bcc0d49043063a1c8c1e0806f067201744bc42f38ae606a4163829b20862a9c05c82dd83f602320d4c2dd035215ac0108565088201742b9829b12fe2e5c19c85991b9235641058d8485e31c7422a42dd858e391418e82dd0bc214242b585730b720a6c83b808c85bb0b1c5a2831c85970a5c3ca41a99c8a427c821897e818b0b644d288f714a2295c0628a52834b016402f8b74822316d44c340c99a8210246a44033835200ca028c787105500ce01980c9061e0be408884e9073a3ab2019c2f9061e04440648ead1c4201440eb803307390326088856b01910446088830f1fae0692064c2f9019217642f28efc8193032416e8b7e81930c3c08882f9019206960d288cf062628ea0d2c3170fbd032615685d5034a388408a80c91d5900ce2dc84eb0bb61da4292803285130a24451428d8bb62e4a10fc36f1e61083e1d98de2822304440d4c31505ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5540a58b4918be39146a5838d000e403469e40079a82119400382a300b6035403c8191027e35243d58d4d0a1e209434b840a827f350406a807901221fc46a183e71c8d02466a6850f0b3a1032039c0191a7e011c0168c9500b6300c06a80e51bf22d240a38c5f1c6e34f40d7854302ee137c6688d4901da0ffc1e4874b1a8634942ad827b04b6090a024ce3705dd00b6023802d01222d2403987331a8241a462f8c03208233440bc81990282009c151803b028a03946a589a70092350c109850f0a463ba453c40918332050400d828280e70e346a0802d20d2317c601904119a205e402381990282009c151803b01ca352c4d380491a86084c28785231bea2ab2024c3e715e214c401e402d980606640248e3318be00ec75e8cd102f2011c09f80270546006c22d80d501ca350402f802d1a8635841c680710e6500b60cc8e3318be00ec75e8cd102f204fc073802d00e634f40c6874b1a4a09ec0484073833204fc01389ff0dd901260238e371806006469f8073040e05dc62f803b051a116c0cc848b0566352c6a083991ac2350c3d0823900920802109c28108223a3a103c19901ca06ba08fcb49006a014c22d834f06a20d347ab8d431a821ccc379811e80e7006469f8053051a011c6018d4b000e269c1038031069e0d441a68f571a863504039811f20ae0f9c1cc8f110c3e0da452d420780a638dc12740f78762352a039c0ef0425011e6a580e5003234fc417847e807b03543b080928033039400c838d074e01cc5a440199806006401e823105462d241f5804704923ad430d86b70e01011e71b8d3d05462d2402c83eb01aa01e40728f2d02ee1bdc309861b0d161adc20c859b053a2bbc135827b050218743568d251a9a06440c68d49068a32546688d4301ee2cfa01ec2850033300c14180190036011c67a8d4b09f2081c6a083eb007a0d0c5a183630a1e1a343d586931a92206c234845b058b0ca464a42bb8c7a0562151c40107fe35343d58d48850703946fd423f87d60a0a048c079047e157c1248d4d012209e4726428f87d6140437b428b8d26206c6a0428989be351a142cb490e9a34ca13ecdf91a8d09de22d881a84d3116c83940e581ca34cc070874d1691098e2ce8d4a84a30eb46a54227844e36aa07fc5d10bae12b200bcf9d15c2005c74780fe849f1da417b424b8d8215e20abc1571e8108d601982c08467108c2798774843b00cc43a82ff111507ce3a4821c818322540f980c0843b0e341bb83a8842b12fc32c4213889e415a108c21104261c9c662421387260e6465d4211998232fc1d28cb6840712ac1e141fd8efa09445af41f580fa3a720f9c3af073e36da0f8c5f9129d07960198ae6838319b435d81c083c7175456341d98632008a0e4c33515a5071653489ee83830aec2d78f7e837f08bc8278e6481170a4c04541bd8ba23f5c0de408b839a022a0dec0230bc906ee1cd8118836f17cc53941a996c62cec1d78397166d06161fe841a82db0c6c2ea831e823328240354113a056044c11182111a69044e5b3820b169502de02f807f08061882058c03317422a4a015c9a70ac60c142ec802a81033b74229845908522d3a015c02b0ada13dc2ee8081204615bc26a889d016d02062b780810bba158c182803309ee078418f8d12810317dc486402b8226046408d8563060a1774015844d063e020427887a1060a02c40e2828481630c1401985dd0ffa386a040c11b0bba13dc2b183050056113418f8119006613c42d181e50102344c6bd821516f1020608c8dfb000a02cc1b3402b8ac60c142ee802b08a2109c21181130232046c18f811103e207cc1888e05016602f47ae82888057046c2b68563060a13dc2ee831f016200ac04040b181621f4c28d40b18ac60c142b685dd02360c7c27b8081005602c2040c44b023200cc0b680b31bf612941bd9069010105b608c87d30f6105ae1b78b4682cf074c74f414382861acc2a0414387f60f94380411d871e0d8205fc6330d2611a4204875504d9025e1338504812b050c0a2801b0efd023646485f11189008e18e80230ba2023404a80bf06d613a404b811c817f023418e8095004602fc0b38fad0ba205ac02a828f03c639240de852082d7115c2dc809682cf07f476440bf86720c7401185d1030a0b0c73c909f011a02547d680970b72059c05f816d0729059e0a18167028902fe2cc85d10bc606a40b98339213e06dc2cc81730b720ce484f81770ba205ac2ba8e09013a137c05f8223037630846bf866f1af902fe5b38b0f16fa02fc5c241bb844631a40a38ca082d713b4277909f0aee0764133858f02d60f7c0dd82d911b906ee52a853914b106de65a8b8718ea360c80a8147052e227a0d4c5b90ba2178c2b6856f09aa02dc26f84c30aba161205fc469017d05ce131829a82db137428e859300d214fc1ae8b94818b031468c8d83042a2e1a062c1bb16ce087468440b18b12162c3a94095863a02340118185012e13a43918094812f17440db898c812b0614161831d0046174473c8023063a174404b8185058603140588094818b06dc2df84ed09de15b42df81c90162031432f856f09aa05cc0b680cb1f25031623e8599018a17cc5398a7f14ca0b747ee8a6a830b008c0fe808d059d04762e8897f1ede2b7c0fa828b154903065be8397170102fe16586811445023618e8023058a) (ReplayFast.packedGroup 6 0x35141d7801918be001c01b806b0c121b541ff87631a8211842f884ce802334fc58e8d40801701b4301806d0e6601b402d82491692004403980550032317c01e80eb19a2020c0748c950016039c0258d4501aa00ec00380e5017a2c841f183e70c1a350c1a687a1042a06e46a48d2507fe084c14f8d4d1a7a06540fa407380222054025807300b72d2400387330ca100f6008804b1a8a006462f803b000e00f46a3805b069a09440368b49017a2c8432883e30c1638bc086843700e601541e1837880e7092404480e50e62299c2dd406d902a004202dc03d1a8e00446a2801918be00ec00380e51a860f9c02d8b4900da0e3403a406d8032317c01d8d451a860f9c06a80930c361adc410405b875e02f201ecd450032317c01d8007007a2d2402d8d4307ce03dc05e405b807a2d240088d4501aa006462f803b0112001c0048d410e6606ec05e86090c160f8c3198e2f021a10dc26f8d4904da325419490411d2203ec26285651f5100f66fc80119a8a34fc008838f1a8100466a28d3f0dee185c3168697000e006462f803b002210ec02d810b1a821bdc30b868f0d2e184c1f5807900be00f41a1881b0e260d8c2fd85cd0396149c1548e5280b7006462f80e901d63254668904104ee3502008c6f70c2e18b406a803b047e0044086404b9a8a035400c8c5f0076001c0258d4700b634fc1d1843d0dee08fc30b8011106d016e025801918be00ec6a28d4107fa351c2cd800701ca1d8c4178b48807b0ff401e404b9a82166c6a2801918be00ec1fe804b1a7e00f61f5838f0079012e02580e5077201d2025c59b1a8a03540038b490e662c8430886b7030a3502024c04900323b4c02783f1069a0dfc07283f10ae63c32024c3f1009e0d347764009869a116c043800701ca01e4024838d077235045a481a51a8a352c06b8b2107fa002430486b50d260e140f780110a1e016c2088c9508de35240398e8e80933514024804b1691012606a80491a820ff400c8c5f00760d3422d80070c1e01ac31786450c12182c30886930c2a1adc1c2801100b632542378d4900da33440c78179025e3d8c0498437095e0f8c7d4856506ed01b622d834d1a82012406a80070032317c01d806b0c221adc1fe86090d260e14008805b192a067c2378d4900be01e404380e500da104406780738c8e09ac3568d3c80db35041fe845b000e006462f803b01aa01ac304869303de143c6a5405b800e183c31c83fd010e006462f80e510d634741368cd11a7a352412682150e8a09fc1f18d4d1d1a34ca025c0e500e901266a0839704fa1cca022c0e908d2134c1364035963a3ef438a402d89be352200ccd41006a03940168019180615d404f402d81ca00d40258c03003335140768d47003234fc1c8803501ca0ff402d80d501a2105c5a486b500da1a5c83a8c94803335146a080ed1a8e00d400380e5072e006435a860d0092350c0228c03164200b2022c3f1009500666a0801900e603b46a3839707fa01145a480d7082e0f8c1e1906280e700d4112404981da351c1cb869700e641ca00ccd4101da351c1cb83fd006a0394024834d0796350c6598c0301aa0f9c20b86b500321a5c134404981ea006621b8d4101da351c1cb83fd000e01240e284931bea0dbc3638d4b0d2600640f740f5889a10dc6a080ed1a8e0e5c1fe800708b6124c36386a50d261ad48398d4308f2135c20786591ece0f8c60180d5082d03be1318d4c81db03943838b491a8203b46a2873307fa035c0688d3f089e03bc1f1841700121ad2077c0d11a7e035c01a800701ca32cc8318c03069a2c846a1861107ce207a076cd411a8a129401a8225071a03943838b4907fa035c0688d3f00a6352c00486b5082e106c2d083e30b361674699837f1a9a0a042b9829c81a300d4003805b007239d43804035806a061c60140359c4e2d2401a80ed1a7e014c0bb8007030233440688c9501de39a48348ee71a8a047c39980bd07c60f9c7768d43010e0f7c843823308f204943968b8c81a32d246a280d11a95004e0c580070c66190430e8133002609ac19982d3066e34f2068c18b006a034400383b1017a2c841f183e70c1218446a186410d6e42342578f6516560fe440c8d4c81db03b40688e27169103b60bb80e501da41946a28d41071a0ff414740ed82ee001c5a4866f1a8902f659080d11c55025e50f852d143902463498633070a004409a407388b60122022c045050500266a58b49000e1a5c3068b2100d6300c004860304021b7c28782811cdd016e07283e307d6012c601404988c211946a4869b192900b63838b48803314a446340079a8a006407281af000e23ac0cc8c95000e2d240a38c5f138215d47164019800e00b407280191a7e013c38583f504ca1cc200cc007030633440c38c5f005a2d240a98d4709be352402480191a850126003802d1692035c0c38c5f0306334407581771a820ff402f83f3038e025c69287310e9638dc69e404780860a0a016c8eb000d00662588142800f300c003819719a206746a48d4100e61ccc0168c9508d201246a180191a7e2d240aa814718be113c02980ed033634f402380bd0546032c02d80d500f2352c04880f502ee1d2c2d182e71a4903d669e8cd102422b9411280f507c2157c2a5865b1a4901ce00c8d3f01ca20ba024c3e70b21001e0168c95008e300c02480731a8e)) (q (ReplayFast.packedGroup 6 0x37d42f285d1043a224457388dd070614d406f8c3a802f0bfc0198b08802b005411d80b0802b004c17c80b11bea17a423b85e50ba211f42da85c1060600cc0f28069062626544c988e71346266c00a8f4107061afc35c86a10de21b141da851520de11ac1ac899d0996265c1e98990802b14d44cd40138026005c0584013802a02c417c85e50ba216cc00c80cb006608ec0a285e91bea02ec06681e5003e37e4009401f80660be40fd8602802b033417240138066008400a862320ca14240094019806627fa00bc03306720be400b8df5047600cc409801909ba007c573401985f2005c2f285e91bea11dc07f823b0066006448a88ed0a9e1e7c2cc838302a204b457d401985f208ec6fa84770bd211f42f280ff002e06ac0d684df02ee170408081871d720794019820f003e00643cf401f937e038c6db83a1170100660108357213200cc2a78593083a0e0c22186b90d8a11b40a6812b20522bac3b78b99164a0354110874b16d21d9c5ae401785f237d43a440138066084439781490f3e14742958012802b0ce426e872e8027320c63f838f1bf231ea005c5f312f500260f68000800f1db443440059eea39dc3b34001800200540bb800b1806060c1c687331c960012000c01502ee002c6018d450002001c06b8016800f00246a180131a8241cc34e8611002a05dc0058c030002006462f80072072005e71a8b48802b081c00040138026116c000801901ca0ca401380fb01f2005a009c45b000200246a1801918be001c0bb8013169200dc00a80432082334426f8d491a8a1ccc0c784b101ae416a00acd4708b600040cc8019002a051408885e708a6120200ac3c30027116c2b080019a82325400a80130002006462f8c9501d200246a18d41068e100c02f807f005a41cc00f86350d4e1854591838b095e152c01a8d490962334401c81770306300c01d809301a602642fe8d33049206c411682411a4900e60cb838d0a9205ba01acd410012350c64a8001005a41cc26f8d45072e351a00fc0091a86350464a8001005a41cc1c683470806004c00c8c5f01d2017c03f800701ca04dc136886b1a3a0b4c6a48cd11a7a188c67a803f003e0e2c35485ff03660684692401f81ca020c3a28009003d00b600c8c5f01d200246a183470806001c07286950d321a9c31c838b026e09b44358d1d05a635246688d3d01061d1400fc1a11e8d004e64a8d410012350c00c8c5f000e2d2401b801f0e66004c839401f992a350400ac4691a9211941444001992a00046a240138d321a7431c861105aa3f12008c39f08ca01ac048860880030f8c00c8c5f01d200246a18d41068e017c03f800701ca0f9c1f28c031a7e013c06e8f0d04e205dc668818b0022035c06c8b491a6637e412c82611a8e349467a8465000206cc00a40118316006462f80e91a8200246a180110c6a18dc32180b702c609ac2588d49033a1d742098d4d04de09d469982591a4900460c5801918be03a40048d431a82100c02f807f000e3f1413684651a92351c0ce8df916921ccc01b806b00261822004cd451a82001c0048d3f006a2d2401c86110d6e1824349860d01ae016401e801f180600443898045192a0ca482081990036334403d8047031e00b2023c3fd001234fc04380e50c4209ac06784111a9a07d42c0826f1a4a047469983e31e0d0116008803d0086001c0048d3f006a2d2401c86090c6609b401640438032317c07380e9058900f60048d3f000e00f43048039006a2d2201ec45b00120a2c69f4035803e011c601401f801234fc00f845b1a82351406a83eb10360ff41c786b0803f006462f80450022410464a84df1a92006462f80e9001234fc0038d451a820e3c1fe826d08d218ec34e8e808013004400c8c5f000e007c60180091a82351400580d502f233446fc8b490e6604643049041192a02fc016401f8022013c07283f11e1a0d342b9909a802300f460180110086007c6a48d470032317c0728d4108c200d405083e307e2351469f881b1e0632b201ac01f1a92351c6a084610192006462f804b19a203ac01e8c03000e05dc01a8d3f00920fc426884af1a962cac28785231185004600f8d49078a00446a2401f807a300c1f9840f0032317c0258cd101d600f46018d47000e039402a8d3f00b6029405180db02ee007c5a4871513ca0f6431480ab095e39f202dc01918be015469f804100963344075807b007a300c072824900b6007c021804d1f722d2467a854b00b20934135823d1a4a06cc11b865d0bfe0d0c6a0405b80aa34fc1a9840f0032317c0258cd101d600f46018d47000e039405081770e2a18a4320856907ba173c32f84af02c6062c0c68c951a7a0bac7334055807a300c0728f0d0ad241fa025cdcf1a9212fc0d1804b02ee05c2025cd451a8e00f46018dcf1a92103c25f8f671a7e006462f80070096325407487150c521a4c83a8d408097373c6a484bf02e900465a480d7002101166688179001500f66a38d411a8a0e5c6a08d470032317c6a2800b02ee05e4668803d192a006462f8007008a352425f895e808b11941fe8193017e011436385ef092900f628f84e08023351c6a1801918be2d2401b80071a8a0ebc1ff806b0ec61824349804b007a0042025cd43082203ba01ecd471a8a2d241d783ff000e006462f803700d6184435b841707c63d942578b491a8e) (q (ReplayFast.packedGroup 6 0x15a4008804d8be61e9a008c75b002215bc017c07b00fa1e1419387a880231d6c34286f51d8615cc2b78810801f2b1c3f44003800600163d685f31069000e03d807f00fa000c002825f0f2215a412f85750ae601ec03e800f1f7e3ea41ee83df01962ccc270802f030605042558cdd19b60044644400f8ad215d412f856f0ae601ec03e85cf001e0d4c25f907f09b6135c0a08c8919ba01f403d8cdb00223ff42558f310f4601746718ce508ca261428687f30fba1fdc21e84390c09004603d807d19c2238c1c78b1f0e4a1edc0a786f919c5003e133809b00ee06ac74b8183150e00c43e680a6800b15a42ba856f0ae601e403e8005163626dc596800f098212fc6b58c1d20822f4c2348010801f26dc596807900fa3efc7d48c13183213841c784ab0df21eda002c07900fe001412e8bfb04b6308c03f8079042e310a002c56904ba096c03d8079000a2f9c5f087cb03fe2f8a002c569000a05a426084bf1c7e35ac8208eb90ad215d46b5856f0f861f2c2b98acd001e03341ea82470052029a007c0791f560f6c1aa8e5f0f46003c008804d02c22f7a026c07908c611a461b8c33187a30bc2558985088217b41ae881680231e5c2fc87fa801f303462485131871001666f8dd50675000e0bb80a70006001400885710ace0134039800f07e6238c1fa809d1ebe0292007c17700f2086c3a4800e80e740f412282af059d003e4db83ef001d01364d7833900f201f4250874903b200541688eb7207a01345718bd3182227ec10d40118006029c00884a103b226e2008c0a70c3202b40088749075100460578376800b000c7fe801100e63eec048818300fe01e403e81ad105e305c5768f0f000a30241048c22812312ac84584e080e7029c7fe801100e61e8c255838d000626bc15b817700f201f4068818904363af404880a91836156c1d582871816311c2898c36815301e403e80a918262f5c2ad83ab029630140f6871e815310f43c985f30fdd024603f8079186a31045ed814b0121003e054800f00f201f45718c1b0c56304a068c4ab02ee02a4007807b00fa036c0c180a5038e314c6718cdb0c562c7a052c0a9001e01ec03f80d0802312ac7fe800302ee02a4007807b00fe20c40068567035a0044052818307e623ac068ccf1164e31543158cea814b06241fb80a503d100462b6856700ba01fc03c83ef07ea20bc6208c3f188a086c5768c230b3e054c46c4003814e00440688003030e0fbc0c084ba81a30044053811b022e01fc03c807d015e0ddc1be83ef07ea262460b40af8a0e08ec0ec86d68023060400840ad8f1e17cc3ec401180221d2403d807900fa02b45f284bb15ba06b42ad83ab000a2f8c1048be6815b27040088749001a15b40c0818700f601e45f48add17ce1fd404640119c4e080a001c4ab1dde389c4e081810152000c05780ad00f601e45f78add1cd22f340a7801117d5033e2f98750819301e403e89e2818739b447d4037823600dc04040bf934e00cc2ef82b90b4e3cba05ec625093202dc52f40bb8aea01642b981a680b316a402c80b7094501665ad813900b2075421182e880b3016405b849b1d260c7202cc49b00b20b2205bc5a9093a176c2f140ab84e624f200dc13b0bb60f3424f802f003604a456b401b803610bc09d82b5005e176c055877b051a2c4c0e140ab8276176c0558a8d079902ae18c8b7e814b0d9401783d1101623ac1de40a38a5a357a050c48d02b1027e17e88d6813317cc50f40939946051c5b64091887a043c24b86cb0c61011e18c8f27008d023680182951f810026181800881170c6479384a10045022644085f31105021e03386ce810714b414981cf044d01d60e882c10db6092c339407382361c8a036c1010e4501ae0248f3880b70c24045402980521f6a02cc2ad0561015629b8ace8097123453b404986323ff4023c23b0045011670f856f004614ea021c1b713e501062f89002807f161c2768cc8807b074c27282a7045e0d045f88fdf0ce219ac02086650dea19fc3ac82530aa2155473980d302f20fa413c8407031a393a01dc2a703a60d04338866b0dea19fc79285eb208900e60e88b8e806f12a418e8b30806b05b46fa402d94fa340c59440279c362a3c1e38e42803f139c8284019965e24fc0e68976802f41f47e18456802b41f47e185ca802700cc17c8015062a004c43e823b1bea17a423b85e50ba221fc43a886f08fa21cc2e088790706005c70885f10d7e21ec35086f10ad621dc29584e3076a083428c401786ba0d6443b857110e1004e18a801500260be400b884b047637d42f484770bca1744426883f107211f441e85b50b8221141c18019003e210c36e835d108e385426584cd07a6210200fc57100330054009801705f20c544258df5107217942e88845047620fc23b883d109a20ec7db86bf0be21b9c4248b290ad6210a00bc01505f2005c058823b1bea11dc2f285d10032226445588b1114e229400f80150be215ac456401f915214ac0614019802a15b446e40178162005c2b780170ae60be42f285d108ee37d411d801507c6079404683770032234c46688bb07062a0c6e8401987c610545748b8b1506375a00bc315002a0be400b885d047637d423b85e50ba2217c42a885110a621647db86bf0be21b9c42d8b290ad6215a00bc08f002e17cc05883e3002a004c01982f90476) (ReplayFast.packedGroup 6 0x28c2025c04b1c85029e00981cf207d012e05b8049011a012405380bb017a010403d88f101360d74246804b088e28b435f86e7152a15a449340bd808202dc024853f011902ee2538042816f15ac04ec04900f63fca046c5f31451016e0098f788087178c2f485d303b1010605b809d11be016c021809d200614e4046829b0082253c04285990672360a04ec05b0086010448b856d0ac602744a7891f13fa27ac4fb89c31fae073c05d822f131e3be479f8322813b40142b1809d0be629fa04ec05b0086010404e80bd0be6276a05ec9170be617d453d823b037902762f9896280b7245c2b590030aca0a6c046805b010a166419c809d00ba1cdc6c2405b83e2010605e89fd00b6010c2b58040817b016c021856b11bd016e05b80bd126a27f405f90030ac629fc02d89da817f2a7c05ec0bd0be627ac2b68040817b0adc05b891703ee004c2f890030ac617cc4fb80bb1df23d3437486eb02021b0433a84b306561c8c04d40bb8ac627dc27283e309ee245c1ab8375034e129c0e28e9b1dc227d43b989f0816f15bc05b88df13f902de2b78040816b262c56d834a815f15ac4ab40ad8e922bfa054c1cf1595029e2f9888c814b29244ce833513a1026604c8ab0813b174411d81bd2011026e50a80878ade021a01ac0351e4d021e009856b141e248c0438951013628446d586eb0cea40dc4e340878ad6248c507809b142228640098dab0dc219dc0438085132607244e34087802615ac78b8a171246283c04d8a11200212ac4c980870785026e04d848f142d026e74d88891e72174404589511e4e27b401f8a1305f215ac507900900d214fc0e88f290dd6195c11481eb0c4e284c7eb8951002615ac5078f290dd619d41a089c6807b427c68f402b8b8e251a00dc9a70066006c2fb85ef0079006e77d85f70bde006c5aa856b147a269c01980b70c4a23e4497810106ae3e844b08085023619f4063401b9df615ac4d380330bde17dc51e87b50bbe170c521809b084602dc0158625162e23e4497801b013a163c7ab8960813717dc2f78efb0ad628f42ee809b0bb615ac04282ad093e402c2b687570e2102760e980be807b289c01e8896813737940e880be807b171424485de8007000c01e409192860a5414b892e810b02147eb8916810b1d24010809b055a0244042844f059d0216048809b010a0ab41678319095a176c1568ad90ae2219a04dc0850632141c0ef8efc8123410c0374085a08600cc57f4083923a06ba03fc433149901f62f8802c80f717cc02440779b0e10145cf4057973e391463f405580260af2016c919157e00b4024804d958e05b423b402d946600b45358a9900ae013455b404992322afc7eb8049127628cc2b78ff6809326c402a8a3312322afc024806b157207b4041856b156d015618188ca80a31e0c38e402d9c7628cc028802d00d6015411d8573155e2a644b988cb127607341854055816a0142016cab7146601442e8802d158e2a62028ce8300a100e60f685350072074427e4051957201dc55b84e300a201ec49d405180a215bc2ba8abd00aa2a2a03dcab900ee2adc29a8051071a36ac37486a300f62af42b68a8b06b60ed41c18aaf034e12840f9407b9b561bac32b81cf052a01e6009822a80ef15ac55c8535157a28cc14b8ab90aca15cc55d805d053615ec6c74073820e0702028c8cb0922121c55f823b155d01362b58ff8805b015c7218051039e013449d8a6b0aea2a2c11d8aaf037a00b455c40579ff201dc02b807280ef390c2968ffe80e73fe47218e95155e107403b843f0d7e1b9c0398f87157101de7218e95155e120c46540739d2a2abc20e8e9b08fa3e3c2b18aba80a3390c7fc843709ee0144535835d0a7e29ac46580690ada0ddc68d909f172901467fc805100af0d7c2b68a8a80a33a5455784ab1d362ae4271852d1196015c27f404d92e6390c026805114d60d7429f8f8b00e901460e88e95155e0c2c465404d80660bec4d840499ff228ca017cac3058e1c62008c57302d6004478d85710e9e1cf42b288070fca0144042401186de004408a821f084e112c39a8afc80230dbc14c81d703ba1294178400f868222dc78f40058a5a3982001c0030bee000c2f787b2800700bc3ad87a9000a00bc0018793094e003c3a1856b1d361e743d180c91fa236aa001c02f002201ec03c8721020a05f4324864b0d7a000c002807f1c323b043cc8f4108561e5a017c00f019e01e403e829304aa0044333864d1dc90046001873b0be61cfa007c011000601ec03f8079001e202439f802f0fde107c25b402f800a003c001873f0022202403d807f00f202ec3ff8421096d003e2b4807300f601fc00786fd0da200bc76084b90be600143c980bb0f2d00be00885f30f31003e002801100f601fc03e802f0092154c2ab800f0f4615ac74d8805094e3b043f6404980f601fc4018ec1097212d43f587f7099602f2007c07b00fe01f4761855710021e8c76085d1001d00be002800300f601fc03c807d0da6193c017804d1d86155c3d185d11e7205f4563804910c900be36986870ad600bc3d385f9104d00be2b5807f00fa154c0174073800617cc39d401180e600443c440738022000c39f8005000601cc25385750ad2049a039c011000a000c3f7842b0ffe01cc34186bd1e821ce2039c00500221ecc03d86630f4a1d7c7eb87768023)))) (q (q (ReplayFast.packedGroup 6 0x34e2a28040802f132400b40d189b2005a03dc01100f5007e009801e8117178404540cb80262b4a008c7e3002102d65ab80408167004c28b406f86b60102010c0210081012e013801a806701bc02040279dfa034c019804109ee02cc2b18e1b1df21ba4357804b002e02d42b680c7004e032c3f088f90b5218940668e451da206a47548e1d03cd032e05980d31df202d43708e191b9e3aba05ac0b301a611f424c8fdd0fc1012e2b68033162a1f8426b80d3008213dc1bb84e108fa034405882bd1bca02143a480c1009502ce019804106ae0d7457a406597e6218a019cefd09ee127c838801700661f8420f856d018e02cc06785630776386c270875706fe13942658065123502ce77e80330fc2127c83880170ada031c6e7852d0c0e01662b18e1a806700cc02c836d11f218945ad80cd018e0404754876b011e02cc0bf89dd0c961f1c3648dab019d00ce77e9071002e034c6f280d50ada032c02c88f9006603341ab80cf02ce1bac33a82c1057e0c342d785f30169032e3f0841f01950356080862501aa1f82019c625020223e41ab84230ac6175c70d847b00663d3205ac4e302ce1b8437585b10cea08d405a40d5820e0342065c5630195034e77e856f039e0332018c3e3078a0f1c00b80f10061006e00d8f7c808b006c02240a9803602a2008c01b0021009e00d802681a3006c3dc40cf80362ab2066c01b1509032e00d813c8193006c55a40c780362a3a060c01b0f0102fe00d8944817b006c52540bb8036281a05bc01b129902d600d89a0815b006c49640a38036293a050c01b13d1027600d897c8133006c47940978036242a046c425002d021e1058d9481030a4c4cf4077802602241a0800680370c1c3e78efb0ade006a016c689002d006e77d80771e0a2ce44d38033003608642b685f7005901f63de8ec902361dc200dc70f00362ce2016c4f70bba381c01685630a7a0c1400d870f0dc601ec04d807d2142386a03ec9211e56281203dc389004901de419801b0e1e1b8c4d389410bee17bc4978f2b1491018e169898106590096252802480a30d64020403188e63b62014c0310051009608d833f004a114c04086cd13ba1fe2025c339072901262fc803f802601dc0288a1d007e254c7eb806b144e265404c8049124a012c33c81c913910126024856f144500fe0248a2300a228740318077007e174474d8ffd14422b1c23e804100da026c531888a80971b8c0e78dab00960262016c085005901de7c08a2480db14fc020404b80da1b8c7948a210096289c01f85ef144901b603689530a7a01ac512406d802619b40e883411391018e50e81d1002602640318a2516060a944ca801b0e1e1b8c0024063812e28740e8801300c6005c03b81010702026c083888a80c72874031809b00da287404b81d1002601de588809880c702640e88013083e018c4ca85d511163dc4793804080e33ff404c40518ad6012e51180498be2289a022c97d054e27a201cc2e30e81000e00181be806b2a24020402d8082177418e80b1015900762de8050802f023400b856b1fe9005e721808d145200b4025899700ee0104446801701360d74246807d145e15b41bb89cb06720cd46d8856f0942249c03d807700821234046804912a9005e00b8e43011a28a4016804b132e1e6c03b8041006a00e4517841514021efc2538af306e63fc44e58339003a01c419a80c08073012c03b8e43006a0114046888d00ee010403480130096265c7218955063600e479c8a2a802f0234514804b132e01dc03e8a2f111a02743df8a1b026202841ab807b002e021a050c08d111a01dc020809d0f7e286c2438fdb0ade249a04ec077008201a429f808d01360d7424683b70d3e1b8c35d8edb1e9e06d42b38a2c810f004c020806906361d24586407b811a223403b80411c8600d400981d916a60b5c0348b3d0135012e72181e31c86023403b8041111a01a403d8a2b010a255404d848d009628a42b58a2f005a15fc04384a10e922ec42b2805c810f0234515807700822234034853514361d247c4407b9c860234043809b00f628a42b58a2f00ee01042a284e9010a25542ea888d00d2041c3a48b0501e6057c82b8fb4810f078c721407b80ee021404689550082390c74d847d111a012c026809a80ef390c01a84ab035a2782033c5d100d6402202ac35706b616ac0204023810a008a024c1d300a900d601a808d111900f61ae8040806b00f40208e43009200d201ece430476021c04e890511e20e344808383007a240c2b589070a5e01a414b8076807b019c0438901090e0e3404e8905070601ec295806903a200f45cf409d80ce3a6a043c08700920132043c049024601ec0818067071a01a4050809d091a023404340a18092048c03d810300ce0e34034809d091a283204ec749160102362f9802c80cf0124253812300f6019c05a838d0e9101ee02488e1047625ac04684a712ca3d04361863f00d201ea046cf53009208ec4b5848711c22524098809d094e1f14046856b1d3625b44b7852b198d027600989650212055a046c04912e2012411d896b129204c424385e316b21744297896e80f7004c4b281090141019e081810711f9012e0e880548093012c05d8ffd016e012404680bd013a02ec025801300f6265c5158fcb03da028c0338202817b3f5c05d409d8ade027205dc91900f6) (q (ReplayFast.packedGroup 6 0x1b40204021804a0154010803e80ab004450a85f916d6016c4f3402193ae004402d809a8023004402a802108a100462da801080d7028c4c18a3c80af01fc4cf4031811e025c018819d0b6e0162018c04f0785006e00d804680470b344ae401380a2035c0838012802f17cc00b809b0046036c025857f00622574449810700d2015c06a807a8063005c04d802301b615ac012803f01aa15b41bb806b1ba1005e0118055002d008e03c80230afe142c018404b804615fc28580290063407c2b1899e804715fc2f980230062022c027804a810f355c6d28b970189012e2b580010e920b4c19c804b01360b4c28581ed01321374050806901ae2e440438b508133012c04d8045111e022401e806081171d24169833901b6224c03f804c806317cc2c1857f0062291403f89d3019619e43718565147215a46d5892a806317cc2c1856b0ac628dc27181ed0a5a0b4c4e880a5055600c2011c5f30046160c2bf895b0ac62572043c3cf03f1020e2b5848301ae01cc49c404580d2011203dc025007d014e01f8421083a026c25280e920fa014c6f0845f1981014e233845d198d00c616985c9006219e433d87090de21464039803f08ce108420e845d011a026c663907d01d1008e15b82d30019008601084530b6a0212010ce270041006e011801a805f00bc00d4047808e006a027c08b0035010e0b6801a8027004c78e40398106006a019c2c7003500c600982e0804323fc7228032801b0c6c00d4009803601ec04b8749008e010c004802106ee159c00d800900f6025c3a48021008e010c0578099070e006c03d80970e92002402380530086008404c80391cf20bb40278377015e003404383bf065200c405a80ac815f15d41bb40ad91ba07f480b400980a6006c2b5807b008e010c04b80ad11ba15ac23e8a1500260022056c56b105102ae04d8293126d02a62f88090814717cc56440278542006a004c0690011006e00d808d0e92004c00d808d004d01f624280aa80c7018c4c089aa806335dc018402380fa008c0b640a18b2600f428e406b807a0144501400380d6000a033c0670005011e02380028117022c001409d968a000a04cd0090005025e7938002811f20c4001408d8956000a043c4a1000502162f180028107178400140818baa000a03ec5d3000501ee2e8800280f3400400140759ffa000a039ce95000501c6001823b00e101be0018f2700d90196069895d00da02ba02fc029067101666fe80e11cda020a02ac4a70005014e74d80028003008c000404d80d22e1a022c0d71705010e02680028083004c01e8074807701b479e40378e922d02018c0530e1900b663a822315f1009e0208b750082367c06f8d9c8013041c03982ba8003000c6fa800100521d2400984dd00d2002428e806d16f1002600180010052137403480130e92009c2b581db00ce0a6c3c58b970f3e2d940048295010100060148339004e00a400088e500262dc40168d9301be3652016cdf5000500a67eb80028003009c00180131af2019c5cb80870001009e36b8002804b08ec001401d8a5a147200dc5e90005005e00185e90bc6010c0b64011958e000a007c06900f1000e5bf800f0be6028400880270dfe12942d58017012e02dc7b6800301fa203c70d907f005a00c40ae8cec802f02dc7b680110036009c03d830d013a011477e81d1002d00460088de5004a02c400780b70036031c2f9806f0b52034400e402597e6003a008c0270006012c15b808500fa0ce400980231b21003e77e856f0022218c01380b70162006c05687af001e1eec0e982a701763bf400bc01b004e158c02a9010801f00940074011815a006c05b80bb004e026404781cf00aa004470d8ef90dd619a412b822f10c5004605185f10ac602f2007c04b01d5000e2d48065101e005c013802906da3db4008801b019a074c05883410ce21bd433282a700be386c05f84e51fbe3d0c0018823001e1d64286816480530044153801b019a074c0588efd0ac6386c7ef80d91e85005e00b80cc803b01b42814017802202c400d8efd00760162008cde500220334013801702360e24014801d08a6129403e80850672009c058804b0ade12f40118d948023009c0258de50022033c04680c88023009c00b8de5049214ec0258023004e0db45b0803709aa1764008408d804e005c06a836d00f5005e2d48efd019a3aa405b80c70036009c02a808f016e006c01381cf0182023405483c5002e056c0bd864b0d923be402c40c18036009c02a80ed00b102a6047802700aa02a41f640b78ada3bf203ec0c1010a02743dd832f016d0046013801106da2d841b88b31058601f2013c0271df9018603080ca804f15bc2b680268153139402c4027804e3db40518e5b15560284149856b003602a42b185471c35009e0668027019217cc06387e10ac615ac70d801b1166073c799404181c603740208b7681c7038c5bc4027804e03ba025cf23009503c600982c080972dfc02540d18152396a025cf23009500b6046802d002e11440688faa81df15ac00d40ed89ca03340e780c7173a3aa2075c0230a7503a6046845281cf14cc79385d501ce26ec29c89b281cf14c429689b481cb17cc46b40e381c6369a020c3990081038e1cd804081bf0ec402040dd87420102034c0690081036e29a804081b30e4c02040d7891a010206ac3830081) (ReplayFast.packedGroup 5 0x160058007000a041c44b89d50111002e0058007000a041c0e880770be619c47c8884e801715d40038005020e074429680770be619c444386e708e100160038005000e0744375867501e1001e00a880d000e15ac00540079dae20a42b78011004e006c4b4803d002a244c003806d007631f4053401b8be60052003c069000d005600a8075002a008400d8956802b00544ab80218ad6000200ac065002a243427b81e1000e01a401b401b92b214b42718961002e1724046808500e602044a3802b00a61bbc155894a802b15bc414400191ba016c02f802d0002016c014805500fe041423a8021020200a40128003008e006c3cf80390b6e005429880c3059d00b6010800100fe041402d80290202009402380390b6e00b440980b8805b006c01f8029012a32c4098871700b100862fc805b00520004080802d005e0a440128047102600e42db8021059d00be02d802900aa0ce4004802f018a2e5c089402f8002040402d8e6d059e16dc023402d800201fc08285f3121100860d681730e060404049815315ed006e008809b090600fa000c05b0036016c01480210002000c2b9802d004a00bc0198483009100ce00883390b2615a402e89851b9100be00885390a6201ec2418a9a805b016c0008575004a15cc046800300520ce4010802d18e6371483e80e70b5a01ea016c0110b261e7c28e84fb00c50086010882900520ce402a802d0052015419c802f0e52398c4728c7518c2081462d402f803602341e140238a5a138c05940018042015c000803300450006008805700860a6c0008c6d005e344403e80338052015c19c80550065000602b804300420004014808100de25d2000c02500ae0a6c021800d0002000c04680e701060094025803e80af010c02b805b00520a6c012808d00ea02a403380e700f6020e098807f090631ac83e8ca280ff004450a407b8a6201c2033cc6d1b1641f4652814f1c4e2dba02bc01b00b5010e02d801b00220a6c02b804300e601ec04d803f090601fc0488067011a290c2988d8a80ff17c4021407b8bf2010a02dc0211051015e0108029105100ce14d802d805a389c6348c75042e39b462d402d818a00cc0168c6880ab01ec02b404b804a2aca021c011004a0154046809700ea01e419c804300b6026c526899f007e28fc025807f03da120c6e3907b1aa5016e02a807900b601ee19888be80b7004402a8079012e0a6c021833900b601ec01980ab18d101ee02a808d00f2025c14d80430672016c0198c7318d20a4c041405b811a027440a80c480ab008401280010fcd0086008802100aa026c012803f00b6274a010c5f1004101562f980208083))) (q (ReplayFast.packedGroup 4 0x7c012807f0ad60024014802d0be6004c00a800f006a0182012c01f000200243a480290ad600ac012801d09ba00440348b94804b15ac015800900be036c012803d1b65009606d800900be1d24014802503da021a012c02b0012017c3a4802910ee26a4034805116f5007e00480290f3e017c3a4802f003600942b58069003e00ac0198b7a805f0024014879f00be1d24000856b005600bc5bd806901c900be028802e80130084004800b000a00dc2f98018806f002c00280e5000e041c0208005158a17cc00540118022028201ac011006900ce008882c805f00443bc402d8022164a015c01106ed009e008809a804b004445c401f80222a6a00dc011154100660088aa2802b00444d6401380222a72007c01113bd002e0048005001a28fc2b6800a801b166c000400b8016004404d8005000e01d40398079007e266c17e889080170004008800b013600f400680090022026c00280071122273c1538012801b004404d8007110e27142b18107054e2814763856f1241002e002800914690016010800b000a15bc035400b80220014003800b001a0204000856b127e234454e8a3d0032041c14980f10ce2195404b80db001d002e2f98021000a260c00280071252005c4e6801f0ac628da002c011000a026c2f98007000a004404d89d513bd) (q (ReplayFast.packedGroup 2 0x4400a888f1122022444b801310d900560138003002e00462b580090e9200a43cf801d09ba00440348b950ada00aa007c00f0007000c004400f801e005400f856d0035007e0048029001e00543cf80e5002f002402f8749009e011200ac009005215b406d805511ba002402f87490099004e00b8022801f) (ReplayFast.packedGroup 1 0x3000200840054001800201d400380030009001e2f980010032000c003807900e2027c4de400380620006006800f00020024014856b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19875 : (runProg 6 (evenMask 217) (s19875,get4 s19875 0) p19875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h93 h96 h99 h104 h112 h116 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have good : Claims4 f s19875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4627,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z972 20),(R Z5600 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u7 Z1987 7),Z6960,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3323⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),Z5705,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z7158 u104 104),Z2245,Z2245⟩,Z3591⟩,⟨⟨Z440,Z5021,Z440,Z440⟩,⟨Z1400,Z6744,Z1400,Z1400⟩,⟨(R (R Z2585 u54 54) u58 58),Z7503,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u80 Z679 80),(R Z5420 u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1764,(R Z6851 u104 104),Z1764,Z1764⟩,⟨Z2832,Z7701,Z2832,Z2832⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4704,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z988 20),(R Z5621 u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u57 Z2095 57),Z6983,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨Z295,(R Z4847 u76 76),Z295,Z295⟩,⟨(R (R Z1233 u84 84) u96 96),Z5780,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u112 Z2274 112),Z7239,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3656⟩,⟨⟨(R Z488 u76 76),(R Z5236 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,Z6770,Z1461,Z1461⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7557 u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5441 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,(R Z6868 u99 99),Z1828,Z1828⟩,⟨Z2897,(R Z7753 u99 99),Z2897,Z2897⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4743 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z5645 u96 96),Z1072,Z1072⟩,⟨(R (R Z2159 u46 46) u58 58),Z7023,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u71 Z326 71),(R Z4870 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5854,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2339,(R (R Z7276 u99 99) u116 116),Z2339,Z2339⟩,Z3713⟩,⟨⟨(R Z541 u76 76),Z5310,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6804 u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2683,(R Z7590 u99 99),Z2683,Z2683⟩,Z4191⟩,⟨⟨(R u65 Z851 65),(R Z5508 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6894 u99 99),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z3018,(R (R Z7789 u104 104) u116 116),Z3018,Z3018⟩,Z4490⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4786 u76 76) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5667,Z1114,Z1114⟩,⟨Z2194,Z7098,Z2194,Z2194⟩,Z3527⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4944,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1363,Z6718,Z1363,Z1363⟩,⟨(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R Z7338 u104 104),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u110 110) 112) u128 128)⟩,Z3775⟩,⟨⟨Z620,(R (R Z5351 u96 96) u127 127),Z620,Z620⟩,⟨Z1734,Z6826,Z1734,Z1734⟩,⟨(R Z2771 u125 125),(R Z7617 u99 99),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4312 u127 127)⟩,⟨⟨(R Z912 u84 84),(R (R Z5558 u93 93) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1923,Z6918,Z1923,Z1923⟩,⟨Z3107,(R (R Z7828 u99 99) u116 116),Z3107,Z3107⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4647 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z976 20),(R (R Z5607 u96 96) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨Z247,(R (R Z4828 u76 76) u96 96),Z247,Z247⟩,⟨(R u71 Z1172 71),(R Z5716 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2252,Z7176,Z2252,Z2252⟩,Z3613⟩,⟨⟨Z459,(R Z5055 u127 127),Z459,Z459⟩,⟨(R u20 Z1405 20),Z6752,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7513,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3835⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5426 u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1790,Z6855,Z1790,Z1790⟩,⟨Z2857,(R Z7717 u99 99),Z2857,Z2857⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z994 20),(R Z5626 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u121 Z2119 121),Z6995,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3412⟩,⟨⟨(R u7 Z302 7),(R Z4853 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1244 57),(R Z5787 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2282,Z7248,Z2282,Z2282⟩,Z3665⟩,⟨⟨Z496,(R Z5241 u96 96),Z496,Z496⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6774 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2668,(R Z7571 u99 99),Z2668,Z2668⟩,(R Z4010 u76 76)⟩,⟨⟨(R u71 Z751 71),Z5458,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R Z6874 u104 104),Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R Z7764 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4459 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4748 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5649 u96 96) u127 127),Z1076,Z1076⟩,⟨Z2164,Z7035,Z2164,Z2164⟩,Z3451⟩,⟨⟨(R u71 Z330 71),(R (R Z4875 u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5861 u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7308,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3727⟩,⟨⟨Z549,Z5319,Z549,Z549⟩,⟨(R u1 Z1674 1),Z6808,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2687,Z7594,Z2687,Z2687⟩,Z4231⟩,⟨⟨Z864,(R (R Z5512 u93 93) u96 96),Z864,Z864⟩,⟨Z1893,(R Z6899 u116 116),Z1893,Z1893⟩,⟨(R u57 Z3029 57),(R Z7796 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4496⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4798 u76 76) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1123 u94 94),(R Z5679 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z7119,Z2207,Z2207⟩,Z3534⟩,⟨⟨(R u1 Z389 1),(R Z4965 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z6723,Z1375,Z1375⟩,⟨(R u121 Z2535 121),Z7367,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩,⟨⟨Z629,(R Z5381 u127 127),Z629,Z629⟩,⟨Z1743,(R Z6832 u99 99),Z1743,Z1743⟩,⟨(R u126 (R u118 Z2807 118) 126),Z7634,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,Z4334⟩,⟨⟨(R Z916 u84 84),(R (R Z5586 u93 93) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1931,Z6924,Z1931,Z1931⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),Z4567⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4683,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),(R Z5612 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2019 71),Z6973,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3359⟩,⟨⟨Z268,(R (R Z4833 u76 76) u96 96),Z268,Z268⟩,⟨Z1182,Z5759,Z1182,Z1182⟩,⟨Z2262,Z7204,Z2262,Z2262⟩,Z3641⟩,⟨⟨Z472,Z5205,Z472,Z472⟩,⟨Z1410,(R Z6757 u99 99),Z1410,Z1410⟩,⟨Z2623,(R Z7520 u116 116),Z2623,Z2623⟩,Z3861⟩,⟨⟨(R u7 Z722 7),(R Z5432 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6859,Z1820,Z1820⟩,⟨(R Z2873 u127 127),(R Z7734 u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4727 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R Z5630 u96 96),Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z7007 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3420⟩,⟨⟨(R u7 Z317 7),(R (R Z4858 u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z5810 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,Z7261,Z2310,Z2310⟩,Z3689⟩,⟨⟨Z503,Z5252,Z503,Z503⟩,⟨Z1560,Z6795,Z1560,Z1560⟩,⟨(R u20 Z2673 20),Z7577,(R u20 Z2673 20),(R u20 Z2673 20)⟩,(R Z4035 u76 76)⟩,⟨⟨Z811,(R Z5487 u127 127),Z811,Z811⟩,⟨Z1837,Z6880,Z1837,Z1837⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7772,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4772 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5653,Z1088,Z1088⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7048 u104 104),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3501⟩,⟨⟨(R u7 Z335 7),(R (R Z4893 u76 76) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5868 u127 127),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2423 u48 48),Z7322,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3739⟩,⟨⟨Z560,(R Z5342 u96 96),Z560,Z560⟩,⟨(R u65 Z1695 65),Z6814,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7599,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u20 Z879 20),(R (R Z5517 u93 93) u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1902,Z6904,Z1902,Z1902⟩,⟨(R u121 Z3046 121),(R (R Z7801 u99 99) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4504⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4802 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5696,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2236 u99 99),(R Z7132 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3568⟩,⟨⟨(R u65 Z418 65),(R Z4983 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z6728,Z1389,Z1389⟩,⟨(R u121 Z2548 121),Z7384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨(R Z649 u93 93),Z5394,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1753,Z6839,Z1753,Z1753⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7652,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,Z4350⟩,⟨⟨Z958,(R Z5590 u96 96),Z958,Z958⟩,⟨Z1957,Z6946,Z1957,Z1957⟩,(R u64 (R u62 Z3266 62) 64),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4692 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),(R (R Z5616 u96 96) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2053,(R Z6977 u104 104),Z2053,Z2053⟩,Z3376⟩,⟨⟨Z272,(R Z4838 u76 76),Z272,Z272⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5767 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u112 Z2269 112),(R Z7220 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3647⟩,⟨⟨Z484,(R Z5221 u127 127),Z484,Z484⟩,⟨Z1424,(R Z6762 u116 116),Z1424,Z1424⟩,⟨Z2637,(R Z7537 u116 116),Z2637,Z2637⟩,Z3881⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5437 u96 96),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1824,(R (R Z6864 u99 99) u104 104),Z1824,Z1824⟩,⟨(R Z2877 u127 127),(R Z7743 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4439 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4739 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,(R Z5640 u96 96),Z1047,Z1047⟩,⟨Z2138,(R Z7019 u99 99),Z2138,Z2138⟩,Z3427⟩,⟨⟨(R u71 Z321 71),(R Z4863 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5831 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z7266,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3707⟩,⟨⟨Z519,Z5282,Z519,Z519⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z6800,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u20 Z2679 20),Z7584,(R u20 Z2679 20),(R u20 Z2679 20)⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5498 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1859,Z6888,Z1859,Z1859⟩,⟨(R u121 Z2961 121),(R Z7778 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4779 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5660,Z1105,Z1105⟩,⟨(R (R Z2188 u110 110) u122 122),Z7084,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3517⟩,⟨⟨(R u7 Z344 7),(R Z4898 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1349,Z6713,Z1349,Z1349⟩,⟨(R u112 Z2429 112),Z7329,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3754⟩,⟨⟨(R Z572 u16 16),(R Z5347 u96 96),(R Z572 u16 16),(R Z572 u16 16)⟩,⟨Z1723,Z6820,Z1723,Z1723⟩,⟨(R u118 Z2748 118),Z7604,(R u118 Z2748 118),(R u118 Z2748 118)⟩,Z4291⟩,⟨⟨Z907,(R Z5521 u93 93),Z907,Z907⟩,⟨Z1919,(R Z6910 u99 99),Z1919,Z1919⟩,⟨(R u121 Z3059 121),(R Z7822 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4808 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5700,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2240 u99 99),(R Z7147 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3574⟩,⟨⟨(R u65 Z427 65),Z4997,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z6739,Z1394,Z1394⟩,⟨Z2576,Z7497,Z2576,Z2576⟩,Z3805⟩,⟨⟨Z657,(R Z5414 u127 127),Z657,Z657⟩,⟨Z1760,(R Z6846 u116 116),Z1760,Z1760⟩,⟨Z2825,Z7688,Z2825,Z2825⟩,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R Z967 u84 84),(R Z5595 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z6952 u99 99),Z1977,Z1977⟩,(R u64 (R u62 Z3279 62) 64),Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),(R Z5602 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1990 7),Z6961,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4825 u76 76) u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5706 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2246,(R (R Z7165 u104 104) u116 116),Z2246,Z2246⟩,Z3593⟩,⟨⟨Z452,Z5030,Z452,Z452⟩,⟨(R u20 Z1402 20),Z6745,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7506,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u80 Z680 80),(R Z5421 u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1773,Z6852,Z1773,Z1773⟩,⟨Z2836,(R Z7703 u116 116),Z2836,Z2836⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4707 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z989 20),(R Z5622 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2112 121),Z6986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386⟩,⟨⟨Z296,(R (R Z4848 u76 76) u127 127),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5782 u127 127),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2276,Z7244,Z2276,Z2276⟩,Z3658⟩,⟨⟨(R Z489 u76 76),(R Z5237 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6771,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7566 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z5442 u96 96) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R Z6869 u104 104),Z1829,Z1829⟩,⟨(R u118 Z2908 118),(R Z7754 u104 104),(R u118 Z2908 118),(R u118 Z2908 118)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4745 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u93 93),(R (R Z5646 u96 96) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2160 u58 58),(R Z7025 u116 116),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3443⟩,⟨⟨(R u71 Z327 71),(R Z4871 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1316,Z5855,Z1316,Z1316⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7278 u104 104),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3715⟩,⟨⟨(R Z543 u76 76),(R Z5311 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1663 1),Z6805,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u20 Z2684 20),Z7591,(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z5509 u93 93) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6895,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u57 Z3020 57),(R Z7790 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4791 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u118 Z1115 118),Z5670,(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2196,Z7103,Z2196,Z2196⟩,Z3530⟩,⟨⟨(R u71 Z366 71),Z4946,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,Z6719,Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z7339,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z621,(R Z5362 u127 127),Z621,Z621⟩,⟨Z1735,(R Z6827 u116 116),Z1735,Z1735⟩,⟨(R u126 (R u118 Z2800 118) 126),(R Z7621 u116 116),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,(R Z4316 u93 93)⟩,⟨⟨(R Z913 u84 84),(R (R Z5576 u93 93) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z6919,Z1924,Z1924⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7830 u99 99) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4676,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z977 20),(R Z5608 u96 96),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u7 Z1996 7),Z6967,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨Z262,(R (R Z4829 u76 76) u96 96),Z262,Z262⟩,⟨(R u71 Z1174 71),(R Z5731 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,Z7179,Z2256,Z2256⟩,Z3620⟩,⟨⟨Z461,(R Z5056 u127 127),Z461,Z461⟩,⟨Z1406,Z6753,Z1406,Z1406⟩,⟨Z2613,(R Z7515 u99 99),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R u7 Z716 7),(R Z5428 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,(R Z6856 u99 99),Z1791,Z1791⟩,⟨Z2858,(R Z7728 u116 116),Z2858,Z2858⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z996 20),(R Z5627 u96 96),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u121 Z2121 121),(R Z6996 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3413⟩,⟨⟨(R u7 Z304 7),(R Z4854 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5788 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2285 112),(R Z7252 u104 104),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3668⟩,⟨⟨Z497,(R Z5244 u96 96),Z497,Z497⟩,⟨Z1553,Z6776,Z1553,Z1553⟩,⟨Z2669,Z7572,Z2669,Z2669⟩,(R Z4014 u76 76)⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z5463 u127 127),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1834,(R Z6875 u104 104),Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R Z7768 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5650 u96 96),Z1077,Z1077⟩,⟨Z2166,Z7040,Z2166,Z2166⟩,Z3454⟩,⟨⟨(R u71 Z331 71),(R (R Z4882 u76 76) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5862 u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2401,Z7309,Z2401,Z2401⟩,Z3732⟩,⟨⟨Z550,(R (R Z5327 u93 93) u96 96),Z550,Z550⟩,⟨(R u1 Z1675 1),Z6809,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2719,(R Z7595 u116 116),Z2719,Z2719⟩,Z4239⟩,⟨⟨Z873,(R (R Z5513 u93 93) u96 96),Z873,Z873⟩,⟨Z1894,Z6900,Z1894,Z1894⟩,⟨(R u57 Z3030 57),(R (R Z7798 u99 99) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4499⟩⟩,⟨⟨⟨Z163,(R (R Z4799 u76 76) u93 93),Z163,Z163⟩,⟨Z1129,(R Z5686 u127 127),Z1129,Z1129⟩,⟨Z2210,Z7124,Z2210,Z2210⟩,Z3563⟩,⟨⟨(R u1 Z392 1),(R (R Z4966 u93 93) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R Z6724 u99 99),Z1379,Z1379⟩,⟨(R u121 Z2541 121),Z7371,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨Z632,Z5382,Z632,Z632⟩,⟨Z1746,Z6833,Z1746,Z1746⟩,⟨(R u126 (R u118 Z2809 118) 126),Z7637,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,Z4340⟩,⟨⟨Z917,(R Z5587 u96 96),Z917,Z917⟩,⟨Z1937,(R Z6925 u99 99),Z1937,Z1937⟩,(R u64 Z3220 64),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4686,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z981 20),(R Z5613 u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u71 Z2023 71),Z6974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372⟩,⟨⟨Z269,(R (R Z4835 u76 76) u96 96),Z269,Z269⟩,⟨(R u20 Z1193 20),(R Z5760 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2264 u48 48),Z7216,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3642⟩,⟨⟨Z473,(R Z5207 u127 127),Z473,Z473⟩,⟨(R u20 Z1411 20),Z6758,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2632,(R Z7529 u116 116),Z2632,Z2632⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5433 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6860,Z1821,Z1821⟩,⟨Z2874,(R Z7736 u104 104),Z2874,Z2874⟩,(R Z4431 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4730 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R (R Z5631 u96 96) u127 127),Z1041,Z1041⟩,⟨(R u121 Z2128 121),(R Z7009 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422⟩,⟨⟨(R u71 Z318 71),(R Z4859 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5815 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7262,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3690⟩,⟨⟨Z514,Z5253,Z514,Z514⟩,⟨Z1564,Z6796,Z1564,Z1564⟩,⟨(R u20 Z2675 20),Z7578,(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z6881 u116 116),Z1838,Z1838⟩,⟨(R u121 Z2955 121),(R Z7774 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4467 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4774 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5654,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7056,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3509⟩,⟨⟨(R u7 Z337 7),(R Z4895 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5869,Z1341,Z1341⟩,⟨(R Z2426 u48 48),Z7323,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3741⟩,⟨⟨Z561,(R Z5343 u96 96),Z561,Z561⟩,⟨(R u65 Z1703 65),(R Z6816 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7601,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4254⟩,⟨⟨Z882,(R (R Z5518 u93 93) u96 96),Z882,Z882⟩,⟨Z1905,Z6905,Z1905,Z1905⟩,⟨(R u121 Z3047 121),(R Z7808 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4506⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4803 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z5697 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2237 u99 99),Z7141,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3569⟩,⟨⟨(R u65 Z421 65),(R Z4989 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z6729 u116 116),Z1390,Z1390⟩,⟨(R u121 Z2551 121),Z7490,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3792⟩,⟨⟨(R Z650 u93 93),(R Z5396 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1756,Z6840,Z1756,Z1756⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z7658 u116 116),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,Z4352⟩,⟨⟨Z961,(R Z5592 u96 96),Z961,Z961⟩,⟨(R u118 Z1960 118),Z6947,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u64 (R u62 Z3268 62) 64),Z4599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z985 20),(R Z5617 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2055 u48 48),Z6978,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3380⟩,⟨⟨Z290,(R Z4839 u76 76),Z290,Z290⟩,⟨(R (R Z1230 u84 84) u96 96),Z5774,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2270,Z7223,Z2270,Z2270⟩,Z3649⟩,⟨⟨Z485,(R (R Z5222 u93 93) u96 96),Z485,Z485⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6765,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7544 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3966⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5438 u96 96),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1825,(R Z6865 u99 99),Z1825,Z1825⟩,⟨Z2878,(R Z7746 u116 116),Z2878,Z2878⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4740 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5641 u96 96),Z1049,Z1049⟩,⟨Z2145,(R (R Z7020 u99 99) u116 116),Z2145,Z2145⟩,Z3430⟩,⟨⟨(R u71 Z322 71),(R Z4865 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5834 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2332,(R Z7267 u104 104),Z2332,Z2332⟩,Z3708⟩,⟨⟨Z535,(R Z5291 u127 127),Z535,Z535⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z6801 u104 104),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2680,(R Z7586 u116 116),Z2680,Z2680⟩,(R Z4071 u96 96)⟩,⟨⟨(R u65 Z845 65),Z5500,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6890,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R (R Z7780 u99 99) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4475⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4781 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u118 Z1106 118),Z5661,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2189,Z7086,Z2189,Z2189⟩,Z3519⟩,⟨⟨(R u71 Z361 71),(R Z4899 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z6714,Z1355,Z1355⟩,⟨(R u112 Z2431 112),Z7335,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3756⟩,⟨⟨Z599,(R Z5348 u96 96),Z599,Z599⟩,⟨Z1724,Z6821,Z1724,Z1724⟩,⟨(R u118 Z2755 118),(R Z7612 u99 99),(R u118 Z2755 118),(R u118 Z2755 118)⟩,Z4299⟩,⟨⟨Z908,(R (R Z5531 u93 93) u127 127),Z908,Z908⟩,⟨Z1920,Z6911,Z1920,Z1920⟩,⟨(R u121 Z3060 121),(R (R Z7823 u99 99) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4518⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4810 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5701 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2241 u99 99),(R Z7150 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3577⟩,⟨⟨(R u65 Z428 65),Z4999,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1395,(R Z6741 u99 99),Z1395,Z1395⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7499 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5416 u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1761,Z6848,Z1761,Z1761⟩,⟨Z2826,(R Z7695 u116 116),Z2826,Z2826⟩,(R Z4376 u93 93)⟩,⟨⟨(R Z968 u84 84),(R Z5596 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z6953,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317,Z4611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z974 20),(R Z5604 u96 96),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1992 7),Z6963,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3339⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4826 u76 76) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5707 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R Z7168 u116 116),Z2250,Z2250⟩,Z3594⟩,⟨⟨Z453,Z5031,Z453,Z453⟩,⟨(R u20 Z1403 20),(R Z6746 u116 116),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2596,(R Z7510 u116 116),Z2596,Z2596⟩,Z3830⟩,⟨⟨Z683,(R Z5422 u93 93),Z683,Z683⟩,⟨Z1787,Z6853,Z1787,Z1787⟩,⟨Z2850,Z7704,Z2850,Z2850⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4708 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z990 20),(R Z5623 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u121 Z2115 121),(R Z6990 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨Z297,(R Z4849 u76 76),Z297,Z297⟩,⟨(R u57 Z1239 57),Z5783,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2279 112),(R Z7246 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3661⟩,⟨⟨(R Z490 u76 76),(R Z5238 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6772 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2665 u99 99),Z7568,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4003 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5443,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1830,Z6871,Z1830,Z1830⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7757 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4746 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u93 93),(R Z5647 u96 96),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7026,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3446⟩,⟨⟨(R u71 Z328 71),(R Z4873 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1317,(R Z5856 u127 127),Z1317,Z1317⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7285 u104 104) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3716⟩,⟨⟨(R Z544 u76 76),(R Z5312 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1666 1),Z6806,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2685 20),(R Z7592 u104 104),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z4206⟩,⟨⟨(R u65 Z854 65),(R (R Z5510 u93 93) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6896 u104 104),Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R Z7792 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4492⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4793 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u118 Z1118 118),(R Z5671 u127 127),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨Z2198,(R Z7105 u116 116),Z2198,Z2198⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4952 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1370,Z6720,Z1370,Z1370⟩,⟨(R u57 Z2512 57),Z7342,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨Z625,Z5374,Z625,Z625⟩,⟨Z1739,Z6829,Z1739,Z1739⟩,⟨(R u126 (R u118 Z2803 118) 126),Z7622,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,(R Z4318 u96 96)⟩,⟨⟨(R Z914 u84 84),(R (R Z5580 u93 93) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1925,Z6920,Z1925,Z1925⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7844 u104 104) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4679,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z978 20),(R Z5609 u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u7 Z1997 7),Z6968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨Z265,(R (R Z4830 u76 76) u96 96),Z265,Z265⟩,⟨(R u71 Z1175 71),Z5738,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,Z7185,Z2257,Z2257⟩,Z3632⟩,⟨⟨Z462,(R Z5195 u96 96),Z462,Z462⟩,⟨Z1407,Z6754,Z1407,Z1407⟩,⟨Z2619,Z7516,Z2619,Z2619⟩,Z3858⟩,⟨⟨(R u7 Z719 7),(R Z5429 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,⟨Z2863,Z7729,Z2863,Z2863⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,(R Z5628 u96 96),Z1030,Z1030⟩,⟨(R u121 Z2123 121),Z7001,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3415⟩,⟨⟨(R u7 Z308 7),(R Z4856 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1265 121),Z5794,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2292 u76 76),(R Z7255 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3670⟩,⟨⟨Z499,(R Z5245 u96 96),Z499,Z499⟩,⟨Z1554,Z6793,Z1554,Z1554⟩,⟨(R u20 Z2670 20),Z7575,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z5472 u127 127),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1835,(R (R Z6876 u104 104) u116 116),Z1835,Z1835⟩,⟨(R u57 Z2946 57),(R Z7769 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4463 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5651 u96 96) u127 127),Z1079,Z1079⟩,⟨Z2171,Z7044,Z2171,Z2171⟩,Z3456⟩,⟨⟨(R u71 Z332 71),(R Z4891 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1338 u122 122),Z5864,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2413,Z7314,Z2413,Z2413⟩,Z3733⟩,⟨⟨Z554,(R Z5338 u93 93),Z554,Z554⟩,⟨(R u65 Z1692 65),(R Z6811 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z7596,Z2735,Z2735⟩,Z4243⟩,⟨⟨(R u20 Z875 20),(R (R Z5515 u93 93) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1895,Z6901,Z1895,Z1895⟩,⟨(R u57 Z3032 57),(R Z7799 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4502⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4800 u76 76) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5693,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z7126 u116 116),Z2213,Z2213⟩,Z3564⟩,⟨⟨(R u1 Z398 1),(R (R Z4978 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z6725,Z1386,Z1386⟩,⟨(R u121 Z2544 121),(R Z7377 u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨(R Z646 u93 93),Z5391,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1749,Z6835,Z1749,Z1749⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z7641 u116 116),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,Z4346⟩,⟨⟨(R u20 Z926 20),(R Z5588 u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6926,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3231,Z4579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z982 20),(R Z5614 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2042,(R Z6975 u99 99),Z2042,Z2042⟩,Z3373⟩,⟨⟨Z270,(R (R Z4836 u76 76) u96 96),Z270,Z270⟩,⟨(R u20 Z1195 20),Z5765,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2267 u48 48),Z7217,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3644⟩,⟨⟨Z476,(R Z5208 u93 93),Z476,Z476⟩,⟨(R u20 Z1412 20),(R Z6759 u104 104),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2634,Z7531,Z2634,Z2634⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5434 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R Z6861 u116 116),Z1822,Z1822⟩,⟨(R Z2875 u127 127),(R Z7739 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4434 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4731 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R Z5638 u96 96),Z1044,Z1044⟩,⟨Z2131,Z7010,Z2131,Z2131⟩,Z3424⟩,⟨⟨(R u71 Z319 71),(R Z4860 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5816 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7263 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3691⟩,⟨⟨Z515,(R Z5257 u127 127),Z515,Z515⟩,⟨Z1566,Z6797,Z1566,Z1566⟩,⟨(R u20 Z2676 20),Z7579,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5496,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1842,(R Z6883 u116 116),Z1842,Z1842⟩,⟨(R u121 Z2956 121),Z7775,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4775 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5657,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2186 u122 122),Z7062,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3512⟩,⟨⟨(R u7 Z338 7),(R Z4896 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1346,(R Z5871 u127 127),Z1346,Z1346⟩,⟨Z2427,(R Z7325 u99 99),Z2427,Z2427⟩,Z3750⟩,⟨⟨Z566,(R Z5344 u96 96),Z566,Z566⟩,⟨(R u65 Z1704 65),Z6817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7602,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4264 u96 96)⟩,⟨⟨Z895,(R (R Z5519 u93 93) u96 96),Z895,Z895⟩,⟨Z1908,Z6906,Z1908,Z1908⟩,⟨(R u121 Z3048 121),(R Z7809 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4508⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4804 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5698,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2238,(R Z7143 u116 116),Z2238,Z2238⟩,Z3570⟩,⟨⟨(R u65 Z422 65),(R (R Z4990 u96 96) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z6735,Z1391,Z1391⟩,⟨Z2556,Z7491,Z2556,Z2556⟩,Z3799⟩,⟨⟨(R Z651 u93 93),Z5405,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,(R Z6841 u99 99),Z1758,Z1758⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7672 u99 99),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,Z4364⟩,⟨⟨(R Z964 u84 84),(R Z5593 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u118 Z1969 118),Z6948,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u64 (R u62 Z3275 62) 64),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4698,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z986 20),(R Z5619 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2086 57),Z6979,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z291,(R Z4840 u76 76),Z291,Z291⟩,⟨(R Z1231 u84 84),(R Z5778 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2271,(R Z7225 u116 116),Z2271,Z2271⟩,Z3651⟩,⟨⟨Z486,(R (R Z5234 u93 93) u127 127),Z486,Z486⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6766,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2661 u116 116),(R (R Z7547 u99 99) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5439 u96 96),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1826,(R Z6866 u99 99),Z1826,Z1826⟩,⟨Z2884,(R (R Z7749 u99 99) u104 104),Z2884,Z2884⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4741 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z5642 u96 96) u127 127),Z1053,Z1053⟩,⟨Z2151,(R Z7021 u99 99),Z2151,Z2151⟩,Z3433⟩,⟨⟨(R u71 Z324 71),(R Z4866 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u58 58),(R Z5836 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2334,(R Z7270 u116 116),Z2334,Z2334⟩,Z3710⟩,⟨⟨Z538,Z5300,Z538,Z538⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6802,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u20 Z2681 20),Z7588,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4116⟩,⟨⟨(R u65 Z847 65),(R Z5502 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6891,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2963 121),(R Z7785 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4478⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u118 Z1109 118),(R Z5662 u127 127),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2191,Z7096,Z2191,Z2191⟩,Z3521⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4902 u76 76) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1358,Z6715,Z1358,Z1358⟩,⟨(R Z2453 u127 127),(R Z7336 u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3757⟩,⟨⟨Z609,(R Z5349 u96 96),Z609,Z609⟩,⟨Z1726,(R Z6822 u99 99),Z1726,Z1726⟩,⟨Z2757,(R (R Z7613 u99 99) u104 104),Z2757,Z2757⟩,Z4303⟩,⟨⟨Z910,(R (R Z5541 u93 93) u127 127),Z910,Z910⟩,⟨Z1921,(R Z6912 u104 104),Z1921,Z1921⟩,⟨Z3071,(R (R Z7824 u99 99) u104 104),Z3071,Z3071⟩,Z4519⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4811 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),Z5702,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R (R Z7153 u99 99) u104 104),Z2242,Z2242⟩,Z3579⟩,⟨⟨(R u65 Z431 65),Z5013,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1397,Z6742,Z1397,Z1397⟩,⟨(R (R Z2582 u54 54) u58 58),Z7500,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5417 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1762,(R Z6849 u99 99),Z1762,Z1762⟩,⟨Z2827,Z7697,Z2827,Z2827⟩,(R Z4392 u93 93)⟩,⟨⟨Z969,(R (R Z5597 u96 96) u127 127),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z6957 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3319,Z4614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z975 20),(R Z5606 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1993 7),(R Z6964 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4827 u76 76) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),Z5712,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2251,Z7175,Z2251,Z2251⟩,Z3596⟩,⟨⟨Z456,Z5033,Z456,Z456⟩,⟨Z1404,Z6751,Z1404,Z1404⟩,⟨(R u118 Z2605 118),Z7512,(R u118 Z2605 118),(R u118 Z2605 118)⟩,Z3833⟩,⟨⟨(R u80 Z689 80),(R Z5425 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1788,(R Z6854 u116 116),Z1788,Z1788⟩,⟨Z2852,(R (R Z7716 u99 99) u116 116),Z2852,Z2852⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4711,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z992 20),(R (R Z5624 u96 96) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u121 Z2117 121),Z6993,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z298,(R Z4850 u76 76),Z298,Z298⟩,⟨(R u57 Z1242 57),(R Z5785 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2280 112),Z7247,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3663⟩,⟨⟨(R Z492 u76 76),(R Z5239 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6773,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2667,Z7569,Z2667,Z2667⟩,(R Z4004 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5453 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,(R Z6872 u116 116),Z1831,Z1831⟩,⟨(R u57 Z2939 57),(R (R Z7761 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4455 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4747 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u93 93),(R Z5648 u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7033,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3449⟩,⟨⟨(R u71 Z329 71),(R Z4874 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,Z5860,Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7288 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3725⟩,⟨⟨Z548,(R Z5314 u96 96),Z548,Z548⟩,⟨(R u1 Z1672 1),Z6807,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2686 20),Z7593,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z4211⟩,⟨⟨(R u65 Z856 65),(R (R Z5511 u93 93) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z6897,Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z7793,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4494⟩⟩,⟨⟨⟨Z141,(R Z4797 u76 76),Z141,Z141⟩,⟨(R u118 Z1121 118),Z5678,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2204,Z7107,Z2204,Z2204⟩,Z3533⟩,⟨⟨Z387,(R Z4953 u96 96),Z387,Z387⟩,⟨Z1372,Z6722,Z1372,Z1372⟩,⟨(R u57 Z2518 57),(R Z7363 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨Z626,Z5376,Z626,Z626⟩,⟨Z1740,Z6830,Z1740,Z1740⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z7632 u116 116),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,Z4322⟩,⟨⟨Z915,(R (R Z5585 u93 93) u127 127),Z915,Z915⟩,⟨Z1928,Z6921,Z1928,Z1928⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7846 u104 104) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4551 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z979 20),(R Z5611 u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u71 Z2018 71),(R Z6969 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨Z267,(R (R Z4832 u76 76) u96 96),Z267,Z267⟩,⟨Z1177,(R Z5752 u127 127),Z1177,Z1177⟩,⟨Z2258,Z7203,Z2258,Z2258⟩,Z3635⟩,⟨⟨Z466,Z5196,Z466,Z466⟩,⟨(R u20 Z1408 20),Z6755,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2620,Z7518,Z2620,Z2620⟩,Z3859⟩,⟨⟨(R u7 Z720 7),(R Z5431 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z6858 u104 104),Z1819,Z1819⟩,⟨(R Z2872 u127 127),(R Z7732 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5629 u96 96),Z1032,Z1032⟩,⟨(R u121 Z2125 121),(R Z7002 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3417⟩,⟨⟨(R u7 Z310 7),(R Z4857 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1270 121),(R Z5795 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z7258 u99 99),Z2295,Z2295⟩,Z3677⟩,⟨⟨Z500,(R (R Z5246 u96 96) u127 127),Z500,Z500⟩,⟨Z1557,Z6794,Z1557,Z1557⟩,⟨Z2672,(R Z7576 u116 116),Z2672,Z2672⟩,(R Z4032 u76 76)⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z5480 u127 127),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1836,(R Z6879 u116 116),Z1836,Z1836⟩,⟨(R u57 Z2947 57),(R Z7771 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4771 u76 76) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5652 u96 96) u127 127),Z1082,Z1082⟩,⟨Z2177,(R Z7046 u99 99),Z2177,Z2177⟩,Z3458⟩,⟨⟨(R u71 Z333 71),(R Z4892 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5866,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2422 u48 48),Z7320,(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3738⟩,⟨⟨Z555,(R Z5340 u96 96),Z555,Z555⟩,⟨(R u65 Z1694 65),Z6812,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7598 u99 99),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4248⟩,⟨⟨(R u20 Z877 20),(R (R Z5516 u93 93) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1897,Z6903,Z1897,Z1897⟩,⟨(R u57 Z3033 57),(R Z7800 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4503⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4801 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z5695,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,Z7128,Z2222,Z2222⟩,Z3566⟩,⟨⟨(R u65 Z415 65),(R Z4979 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z6726 u104 104),Z1388,Z1388⟩,⟨(R u121 Z2547 121),(R (R Z7378 u99 99) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨Z647,Z5392,Z647,Z647⟩,⟨Z1752,(R Z6837 u116 116),Z1752,Z1752⟩,⟨(R u126 (R u118 Z2813 118) 126),(R Z7650 u116 116),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,Z4348⟩,⟨⟨Z943,(R Z5589 u96 96),Z943,Z943⟩,⟨(R u118 Z1956 118),Z6928,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u64 (R u62 Z3265 62) 64),(R Z4587 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4691 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z983 20),(R Z5615 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2052 u48 48),Z6976,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3375⟩,⟨⟨Z271,(R (R (R Z4837 u76 76) u96 96) u127 127),Z271,Z271⟩,⟨(R u20 Z1200 20),Z5766,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2268 u48 48),Z7218,(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3645⟩,⟨⟨Z483,(R Z5209 u96 96),Z483,Z483⟩,⟨(R u20 Z1414 20),Z6761,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2635,Z7535,Z2635,Z2635⟩,Z3875⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5435 u96 96),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1823,(R Z6863 u99 99),Z1823,Z1823⟩,⟨(R Z2876 u127 127),Z7742,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4435 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4732 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z5639 u96 96),Z1046,Z1046⟩,⟨Z2136,(R Z7018 u99 99),Z2136,Z2136⟩,Z3425⟩,⟨⟨(R u71 Z320 71),(R Z4862 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,(R Z5827 u127 127),Z1288,Z1288⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7265 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3696⟩,⟨⟨Z517,Z5274,Z517,Z517⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6799 u99 99),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2678,(R Z7581 u99 99),Z2678,Z2678⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1844,Z6887,Z1844,Z1844⟩,⟨(R u121 Z2957 121),(R (R Z7777 u99 99) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4471⟩⟩,⟨⟨⟨Z88,(R Z4778 u76 76),Z88,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),Z5658,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7083,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3515⟩,⟨⟨(R u7 Z341 7),(R (R Z4897 u76 76) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1347,(R Z5872 u127 127),Z1347,Z1347⟩,⟨(R u112 Z2428 112),Z7326,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3752⟩,⟨⟨(R Z569 u16 16),(R Z5346 u96 96),(R Z569 u16 16),(R Z569 u16 16)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R Z2745 u61 61),(R Z7603 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4271⟩,⟨⟨Z899,(R (R (R Z5520 u93 93) u96 96) u127 127),Z899,Z899⟩,⟨Z1911,Z6909,Z1911,Z1911⟩,⟨(R u121 Z3058 121),(R (R Z7810 u104 104) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4807 u76 76),Z194,Z194⟩,⟨(R u7 Z1148 7),Z5699,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2239 u99 99),Z7146,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3572⟩,⟨⟨(R u65 Z424 65),Z4991,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z6737,Z1392,Z1392⟩,⟨Z2560,Z7492,Z2560,Z2560⟩,Z3801⟩,⟨⟨Z652,(R Z5407 u127 127),Z652,Z652⟩,⟨Z1759,(R Z6843 u104 104),Z1759,Z1759⟩,⟨(R u118 Z2821 118),(R Z7676 u116 116),(R u118 Z2821 118),(R u118 Z2821 118)⟩,(R Z4367 u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5594 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6950,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u64 (R u62 Z3277 62) 64),Z4607⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4700,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z987 20),(R Z5620 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u57 Z2089 57),(R Z6980 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z294,(R Z4846 u76 76),Z294,Z294⟩,⟨(R Z1232 u96 96),Z5779,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2273 112),Z7227,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3653⟩,⟨⟨(R Z487 u76 76),(R Z5235 u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z6767,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7548 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z5440 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R (R Z6867 u99 99) u116 116),Z1827,Z1827⟩,⟨Z2888,(R (R Z7752 u99 99) u116 116),Z2888,Z2888⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4742 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R Z5644 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7022 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3439⟩,⟨⟨(R u71 Z325 71),(R (R Z4867 u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5837 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2336,(R (R Z7273 u99 99) u104 104),Z2336,Z2336⟩,Z3712⟩,⟨⟨(R Z540 u76 76),(R Z5302 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6803,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u20 Z2682 20),Z7589,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4119 u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5507 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6893,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7787 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4484⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4783 u76 76) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u118 Z1112 118),Z5663,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2193,Z7097,Z2193,Z2193⟩,Z3524⟩,⟨⟨(R u71 Z363 71),(R (R Z4903 u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,Z6717,Z1361,Z1361⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7337,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,Z3763⟩,⟨⟨Z615,(R Z5350 u96 96),Z615,Z615⟩,⟨Z1729,Z6823,Z1729,Z1729⟩,⟨Z2761,(R (R Z7616 u99 99) u116 116),Z2761,Z2761⟩,(R Z4311 u127 127)⟩,⟨⟨(R Z911 u84 84),(R (R Z5550 u93 93) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1922,Z6916,Z1922,Z1922⟩,⟨(R Z3095 u58 58),(R (R (R Z7825 u99 99) u104 104) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩,Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4812 u76 76) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5704 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R (R Z7156 u99 99) u116 116),Z2244,Z2244⟩,Z3589⟩,⟨⟨Z436,Z5015,Z436,Z436⟩,⟨(R u20 Z1399 20),(R Z6743 u104 104),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2584 u58 58),Z7501,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3809⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5419 u93 93),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1763,Z6850,Z1763,Z1763⟩,⟨Z2830,(R Z7700 u104 104),Z2830,Z2830⟩,(R Z4400 u93 93)⟩,⟨⟨(R u20 Z971 20),(R Z5598 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1986 7),Z6958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321,(R Z4619 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19875 ok19875)
